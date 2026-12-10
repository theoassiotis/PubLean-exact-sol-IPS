import ExactSolIPS.CompactStoppedDynkinBridge
import ActualPolynomialDensityConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology ProbabilityTheory

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- All nonnegative-time polynomial moments of the actual scalar kernel,
including the Dirac slice at time zero. -/
theorem actualLifetimeKernel_polynomialMoment (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b I.carrier)
    (x : I.carrier) (t : ℝ≥0) (f : Polynomial ℂ) :
    let g := fun y : ℝ => f.eval (y : ℂ)
    Integrable g (H.realStartKernel R (x.val,t)) ∧
      (∫ y, g y ∂(H.realStartKernel R (x.val,t))) =
        (polynomialFlow (C.atLevel N (i.val + 1)) (t : ℂ) f).eval (x.val : ℂ) := by
  let S := H.interior x
  have hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤ := levelLifetime_eq_top_of_standing h i S
  have hCompact := gluedCompactStoppedDynkin S hInfinite (fun y hy => (h.1 y hy).le)
  have hFlow := integral_pathPolynomial_eq_polynomialFlow_of_compact_stops
    (fun n ω => (S.clock n ω : WithTop ℝ≥0)) hCompact.1 hCompact.2 f (t := (t : ℝ)) t.coe_nonneg
  simp only [Real.toNNReal_coe] at hFlow
  have hSurvives : ∀ᵐ ω ∂μ, ω ∈ {ω | (t : WithTop ℝ≥0) < S.lifetime ω} :=
    hInfinite.mono fun ω hω => by simp only [mem_ofPred_eq, hω, WithTop.coe_lt_top]
  have hLaw : H.realStartKernel R (x.val,t) = Measure.map (S.path t) μ := by
    rw [H.realStartKernel_apply_of_mem R (x.val,t) x.property]
    change S.killedLaw t = _
    rw [ScalarInteriorFamily.killedLaw, Measure.restrict_eq_self_of_ae_mem hSurvives]
  let g : ℝ → ℂ := fun y => f.eval (y : ℂ)
  have hG : Continuous g := f.continuous.comp Complex.continuous_ofReal
  have hm : Measurable (S.path t) := ((S.path_adapted t).mono (F.le t)).measurable
  dsimp only
  rw [hLaw, integral_map hm.aemeasurable hG.aestronglyMeasurable,
    integrable_map_measure hG.aestronglyMeasurable hm.aemeasurable]
  exact hFlow

/-- Proposition 3.5 on the actual glued Brownian-basis scalar path, through
its restart law and the two polynomial semigroup identities. -/
theorem actualBackwardFlowMartingale (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b I.carrier)
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A)
    (x : I.carrier) (f : Polynomial ℂ) :
    let S := H.interior x
    let P := nonarrivingFamilyProcess S (levelLifetime_eq_top_of_standing h i S)
    Martingale (fun (t : ℝ≥0) ω => pathPolynomial P (polynomialFlow (C.atLevel N (i.val + 1)) (-(t : ℝ) : ℂ) f) t ω)
      P.naturalFiltration μ := by
  let D := C.atLevel N (i.val + 1)
  let S := H.interior x
  have hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤ := levelLifetime_eq_top_of_standing h i S
  let P := nonarrivingFamilyProcess S hInfinite
  let q (t : ℝ≥0) := polynomialFlow D (-(t : ℝ) : ℂ) f
  let X (t : ℝ≥0) (ω : Ω) := pathPolynomial P (q t) t ω
  have hCompact := gluedCompactStoppedDynkin S hInfinite (fun y hy => (h.1 y hy).le)
  have hInt (t : ℝ≥0) : Integrable (X t) μ :=
    (integral_pathPolynomial_dynkin_of_compact_stops
      (fun n ω => (S.clock n ω : WithTop ℝ≥0)) hCompact.1 hCompact.2 (q t)).1 t
  have hAdapt : StronglyAdapted P.naturalFiltration X := fun t =>
    (polynomial_test_continuous (q t)).comp_stronglyMeasurable (P.naturalFiltration_stronglyAdapted t)
  change Martingale X P.naturalFiltration μ
  refine ⟨hAdapt, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq
    (P.naturalFiltration.le s) (hInt t) (fun _ _ _ => (hInt s).integrableOn) ?_
    (hAdapt s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hAF : MeasurableSet[F s] A := P.naturalFiltration_le s _ hA
  have hAM : MeasurableSet A := F.le s _ hAF
  let η : Measure Ω := μ.restrict A
  let ps : Measure ℝ := Measure.map (S.path s) η
  let pt : Measure ℝ := Measure.map (S.path t) η
  have hSurvives (u : ℝ≥0) : ∀ᵐ ω ∂μ, ω ∈ {ω | (u : WithTop ℝ≥0) < S.lifetime ω} :=
    hInfinite.mono fun ω hω => by simp only [mem_ofPred_eq, hω, WithTop.coe_lt_top]
  have hFree (u : ℝ≥0) : μ.restrict (A ∩ {ω | (u : WithTop ℝ≥0) < S.lifetime ω}) = η := by
    rw [inter_comm, ← Measure.restrict_restrict (F.le u _ (S.survival_measurableSet u))]
    exact Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae (hSurvives u))
  have hRestart := H.restart_of_regular R hNull x s (t - s) hAF
  dsimp only at hRestart
  change Measure.map (S.path (s + (t - s)))
      (μ.restrict (A ∩ {ω | ((s + (t - s) : ℝ≥0) : WithTop ℝ≥0) < S.lifetime ω})) =
    (Measure.map (S.path s) (μ.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < S.lifetime ω}))).bind
      (fun y => H.realStartKernel R (y,t - s)) at hRestart
  rw [add_tsub_cancel_of_le hst, hFree, hFree] at hRestart
  let K : Kernel ℝ ℝ := (H.realStartKernel R).comap (fun y => (y,t - s))
    (measurable_id.prodMk measurable_const)
  have hK (y : ℝ) : K y = H.realStartKernel R (y,t - s) := rfl
  let : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun y => H.realStartKernel_mass_le_one R (y,t - s)⟩⟩
  have hLaw : pt = K ∘ₘ ps := by
    exact hRestart
  let g (u : ℝ≥0) : ℝ → ℂ := fun y => (q u).eval (y : ℂ)
  have hCont (u : ℝ≥0) : Continuous (g u) := (q u).continuous.comp Complex.continuous_ofReal
  have hMeas (u : ℝ≥0) : Measurable (S.path u) := ((S.path_adapted u).mono (F.le u)).measurable
  have hfInt : Integrable (g t) pt :=
    (integrable_map_measure (hCont t).aestronglyMeasurable (hMeas t).aemeasurable).2 (hInt t).integrableOn
  have hComposed :
      (∫ z, g t z ∂pt) = ∫ y, (∫ z, g t z ∂K y) ∂ps := by
    rw [hLaw, Measure.comp_eq_comp_const_apply] at hfInt ⊢
    simpa only [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hfInt
  have hInterior : ∀ᵐ y ∂ps, y ∈ I.carrier := by
    apply (ae_map_iff (p := fun y => y ∈ I.carrier) (hMeas s).aemeasurable I.measurableSet_carrier).2
    apply ae_restrict_of_ae
    filter_upwards [S.path_mem_before_lifetime, hSurvives s] with ω hω hs
    exact hω s hs
  have hMom : (fun y => ∫ z, g t z ∂K y) =ᵐ[ps] g s := by
    filter_upwards [hInterior] with y hy
    rw [hK]
    have hm := (actualLifetimeKernel_polynomialMoment h i H R ⟨y, hy⟩ (t - s) (q t)).2
    change (∫ z, g t z ∂(H.realStartKernel R (y,t - s))) = _ at hm
    rw [hm]
    change (polynomialFlow D ((t - s : ℝ≥0) : ℂ) (polynomialFlow D (-(t : ℝ) : ℂ) f)).eval (y : ℂ) =
      (polynomialFlow D (-(s : ℝ) : ℂ) f).eval (y : ℂ)
    rw [polynomialFlow_composition]
    congr 3
    push_cast [NNReal.coe_sub hst]
    ring
  have hmapped (u : ℝ≥0) :
      (∫ ω, X u ω ∂η) = ∫ y, g u y ∂(Measure.map (S.path u) η) := by
    rw [integral_map (hMeas u).aemeasurable (hCont u).aestronglyMeasurable]
    rfl
  exact ((hmapped t).trans (hComposed.trans ((integral_congr_ae hMom).trans (hmapped s).symm))).symm

#print axioms actualLifetimeKernel_polynomialMoment
#print axioms actualBackwardFlowMartingale
