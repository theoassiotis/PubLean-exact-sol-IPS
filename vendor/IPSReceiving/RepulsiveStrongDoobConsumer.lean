import RepulsiveStrongSolutionConsumer
import RepulsiveWeakLampertiProcessConsumer
import VandermondeAnalyticContourConsumer

/-! Strong existence and the Doob law for the physical equation (25).
The strong version lives on any supplied Brownian basis and is adapted to
its completed natural Brownian filtration. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open MatrixBougerol.RelativeNullAugmentation
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- The factorial measure in (26) only uses the positional path law,
so the checked kernel transfers to the path on the supplied driver. -/
theorem HasDeterminantalCorrelations.of_pathIdentDistrib
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {N M : ℕ} {I : Interval} {times : Fin M → ℝ≥0} {P : Process Ω₁ N} {Q : Process Ω₂ N}
    {K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ}
    (hCorr : HasDeterminantalCorrelations I P times K)
    (hLaw : IdentDistrib (fun ω t => Q.path t ω) (fun ω t => P.path t ω) Q.law P.law) :
    HasDeterminantalCorrelations I Q times K := by
  classical
  intro k hk f hf
  let eval (u : ℝ≥0 → Fin N → ℝ) : ℂ :=
    ∑ a : Fin k → Fin M × Fin N, if Function.Injective a then
      f (fun i => ((a i).1,u (times (a i).1) (a i).2)) else 0
  have hEval : Measurable eval := by
    apply Finset.measurable_sum
    intro a _
    by_cases ha : Function.Injective a
    · simp only [ite_eq_left ha]
      apply hf.1.comp
      exact Measurable.of_eval fun i => measurable_const.prodMk
        ((measurable_pi_apply (a i).2).comp (measurable_pi_apply (times (a i).1)))
    · simp only [ite_eq_right ha]
      exact measurable_const
  have hObs : IdentDistrib (factorialObservable Q times f) (factorialObservable P times f)
      Q.law P.law := hLaw.comp hEval
  obtain ⟨hK,hI,hE⟩ := hCorr k hk f hf
  exact ⟨hK,hObs.integrable_iff.mpr hI,hE.trans hObs.integral_eq.symm⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} {F : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
  (hW : ∀ i, IsBrownianReal (W i) μ) (hWa : ∀ i, StronglyAdapted F (W i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W i t ω-W i s ω) inferInstance) (F s) μ)

/-- The strong solution of (25) on the supplied Brownian basis, with the
same positional law as an actual intrinsic Doob process. -/
def HasStrongCanonicalRepulsiveRealization {Ω' : Type*} [MeasurableSpace Ω']
    (I : Interval) (C : Coefficients) (x : Fin N → ℝ) (P : Process Ω' N) : Prop :=
  ∃ X : Ω → C(ℝ≥0,Fin N → ℝ),
    Measurable X ∧ IdentDistrib (fun ω t => X ω t) (fun ω t => P.path t ω) μ P.law ∧
    (∀ᵐ ω ∂μ, X ω 0 = x ∧ ∀ t > 0, strictChamber I (X ω t)) ∧
    StronglyAdapted (repulsiveBrownianNaturalFiltration (μ := μ) hWa) (fun t ω => X ω t) ∧
    ∃ (hXa : StronglyAdapted (relativeFiltration μ F) (fun t ω => X ω t)),
      HasCanonicalRepulsiveSDE hW (relativeFiltration μ F)
        (fun i => stronglyAdapted_mono μ F _ (hWa i))
        (fun i s t hst => indep_relativeFiltration μ F _ s (hind i s t hst)) C
        (fun t ω => X ω t) hXa (Eventually.of_forall fun ω => (X ω).continuous) ∧
      ∀ {Y : ℝ≥0 → Ω → Fin N → ℝ} (hYa : StronglyAdapted (relativeFiltration μ F) Y)
        (hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)),
        HasCanonicalRepulsiveSDE hW (relativeFiltration μ F)
          (fun i => stronglyAdapted_mono μ F _ (hWa i))
          (fun i s t hst => indep_relativeFiltration μ F _ s (hind i s t hst)) C Y hYa hYc →
        (∀ᵐ ω ∂μ, Y 0 ω = x ∧ ∀ t > 0, strictChamber I (Y t ω)) →
        ∀ᵐ ω ∂μ, ∀ t, X ω t = Y t ω

/-- Every intrinsic noncolliding realization admits a strong version with
the exact same path law, on any supplied independent Brownian basis. -/
theorem exists_strongCanonicalRepulsiveSDE_of_isNoncolliding
    (hWind : iIndepFun (fun i ω t => W i t ω) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (hN : 0 < N)
    {I : Interval} {C : Coefficients} (h : Standing I C N)
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} (hx : Direction.up.chamber I x)
    (P : Process Ω' N) (hP : IsNoncolliding Q x P) :
    HasStrongCanonicalRepulsiveRealization hW hWa hind I C x P := by
  let Pc := P.onCompletedNullAugmentation
  have : IsProbabilityMeasure Pc.law := Pc.probabilityLaw
  obtain ⟨B,hBa,_,_,_,hBrown,hInd,c,hc,hEq⟩ :=
    noncolliding_lampertiRepulsiveEquation_onCompletion hN h p Q x hx P hP
  obtain ⟨Bp,hBp,hBpRead,hBpBrown,hBpInd⟩ := exists_brownianVectorPath_version
    (fun i t ω => B t ω i) (fun i t => ((measurable_pi_apply i).comp
      (((hBa t).mono (Pc.filtration.le t)).measurable))) hBrown hInd
  obtain ⟨Xp,hXp,hXpRead⟩ := exists_measurable_vectorPath_version Pc.path
    (fun t => ((Pc.adapted t).mono (Pc.filtration.le t)).measurable) Pc.continuous
  have hPgeom : ∀ᵐ ω ∂Pc.law, Pc.path 0 ω = x ∧ ∀ t > 0, strictChamber I (Pc.path t ω) := hP.1
  have hGraph : ∀ᵐ ω ∂Pc.law, (Bp ω,Xp ω) ∈ ipsLampertiSolutionGraph I C c x := by
    filter_upwards [hEq,hPgeom,hBpRead,hXpRead] with ω he hg hb hp
    refine mem_ipsLampertiSolutionGraph_of_equation ((hp 0).trans hg.1) ?_ ?_ ?_ ?_
    · intro t i
      rw [hp]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
      · rw [← h,hg.1]
        exact hx.1 i
      · exact (hg.2 t h).1 i
    · intro t ht
      rw [hp]
      exact (hg.2 t ht).2
    · intro i s t
      simpa only [hp] using (he i).1 s t
    · intro t i
      simpa only [hp,hb] using (he i).2 t
  let ρ := Pc.law.map (fun ω => (Bp ω,Xp ω))
  have hρ : ∀ᵐ q ∂ρ, q ∈ ipsLampertiSolutionGraph I C c x :=
    (ae_map_iff (hBp.prodMk hXp).aemeasurable (measurableSet_ipsLampertiSolutionGraph
      (scalarRegularOfPositive I C h.1) hc x)).mpr hGraph
  have hρB : ρ.map Prod.fst = Pc.law.map Bp := Measure.map_map measurable_fst (hBp.prodMk hXp)
  have hρX : ρ.map Prod.snd = Pc.law.map Xp := Measure.map_map measurable_snd (hBp.prodMk hXp)
  obtain ⟨D,hD,hDRead,hDBrown,hDInd⟩ := exists_brownianVectorPath_version W
    (fun i t => ((hWa i t).mono (F.le t)).measurable) hW hWind
  have hDriver : μ.map D = ρ.map Prod.fst := by
    rw [hρB]
    exact brownianVector_map_eq_of_coordinate_paths μ Pc.law D Bp hD hBp hDBrown hBpBrown hDInd hBpInd
  obtain ⟨X,hX,hXLaw,hXgeom,hXadapt,hXa,hSDE⟩ := exists_strongCanonicalRepulsiveSDE_of_weakGraphLaw
    hWa (scalarRegularOfPositive I C h.1) hc hW hind ρ hρ hD hDRead hDriver
  refine ⟨X,hX,?_,hXgeom,hXadapt,hXa,hSDE,?_⟩
  · let read (u : C(ℝ≥0,Fin N → ℝ)) (t : ℝ≥0) := u t
    have hRead : Measurable read := Measurable.of_eval ContinuousMap.measurable_eval
    have hA : Measurable (fun (ω : Ω') t => P.path t ω) :=
      Measurable.of_eval fun t => ((P.adapted t).mono (P.filtration.le t)).measurable
    have hForget := measurePreserving_completion_id (μ := P.law)
    refine ⟨(hRead.comp hX).aemeasurable,hA.aemeasurable,?_⟩
    calc
      _ = (μ.map X).map read := (Measure.map_map hRead hX).symm
      _ = (Pc.law.map Xp).map read := by rw [hXLaw,hρX]
      _ = Pc.law.map (fun ω t => Pc.path t ω) := by
        rw [Measure.map_map hRead hXp]
        apply Measure.map_congr
        exact hXpRead.mono fun ω hw => funext hw
      _ = _ := by
        change (P.law.completion).map ((fun ω t => P.path t ω) ∘ completionForget P.law) = _
        rw [← Measure.map_map hA hForget.measurable,hForget.map_eq]
  · intro Y hYa hYc hY hYgeom
    exact HasCanonicalRepulsiveSDE.indistinguishable hW (relativeFiltration μ F)
      (fun i => stronglyAdapted_mono μ F _ (hWa i))
      (fun i s t hst => indep_relativeFiltration μ F _ s (hind i s t hst))
      (scalarRegularOfPositive I C h.1) hc hx.1 hSDE hY hXgeom hYgeom

/-- Proposition 5.2 on the full Standing class. The constructed strong
solution comes from the same Vandermonde Doob law as the checked contour
formula, for every weak chamber start. -/
theorem exists_constructedVandermonde_strongSDE
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C (n+1) p)
      (pC : DensityExtension p), ∀ x, Direction.up.chamber I x →
        ∃ S : Set C(ℝ≥0,Fin (n+1) → ℝ), ∃ P : Process S (n+1),
          IsNoncolliding Q x P ∧
          (∀ {M : ℕ}, 0 < M → ∀ times : Fin M → ℝ≥0, StrictMono times → (∀ i, 0 < times i) →
            ∃ γ : Contour,
              (∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ) ∧
              HasDeterminantalCorrelations I P times (fun u v =>
                contourKernel pC x (newtonNumerator x) γ (times u.1) u.2 (times v.1) v.2)) ∧
          ∀ {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
            {F' : Filtration ℝ≥0 mΩ'} {W' : Fin (n+1) → ℝ≥0 → Ω' → ℝ}
            (hW' : ∀ i, IsBrownianReal (W' i) μ') (hWa' : ∀ i, StronglyAdapted F' (W' i))
            (hind' : ∀ i s t, s ≤ t →
              Indep (MeasurableSpace.comap (fun ω => W' i t ω-W' i s ω) inferInstance) (F' s) μ'),
            iIndepFun (fun i ω t => W' i t ω) μ' →
            HasStrongCanonicalRepulsiveRealization hW' hWa' hind' I C x P := by
  obtain ⟨p,Q,pC,hPath⟩ := exists_constructedVandermonde_with_analytic_contour h
  refine ⟨p,Q,pC,fun x hx => ?_⟩
  obtain ⟨S,P,hP,hCorr⟩ := hPath x hx
  refine ⟨S,P,hP,hCorr,?_⟩
  intro Ω' mΩ' μ' hμ' F' W' hW' hWa' hind' hWind'
  exact exists_strongCanonicalRepulsiveSDE_of_isNoncolliding hW' hWa' hind' hWind'
    (Nat.succ_pos n) h hx P hP

#print axioms exists_strongCanonicalRepulsiveSDE_of_isNoncolliding
#print axioms exists_constructedVandermonde_strongSDE
#print axioms HasDeterminantalCorrelations.of_pathIdentDistrib

end ExactSolIPS
