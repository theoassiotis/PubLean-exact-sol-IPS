module

public import InterlacingDiffusions.Stochastic.TerminalDensityTimeIntegral
public import InterlacingDiffusions.Stochastic.TerminalDensityStoppedStieltjes
public import InterlacingDiffusions.Stochastic.StieltjesMeasurability
public import InterlacingDiffusions.Reflection.IntervalPushContactIntegrals

/-! Bayes identities for the stopped time and individual regulator integrals
that enter the weighted moving-interval estimate. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

theorem measurable_uncurry_of_stronglyProgressive
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressive ℱ f) :
    Measurable (Function.uncurry f) := by
  let g (n : ℕ) (p : ℝ≥0 × Ω) := f (min p.1 (n : ℝ≥0)) p.2
  apply measurable_of_tendsto_metrizable (f := g)
  · intro n
    have ht : Measurable (fun p : ℝ≥0 × Ω =>
        (⟨min p.1 (n : ℝ≥0), min_le_right _ _⟩ : Iic (n : ℝ≥0))) :=
      (measurable_fst.min measurable_const).subtype_mk
    have hs : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × Ω)), ℱ (n : ℝ≥0)]
        (Prod.snd : ℝ≥0 × Ω → Ω) := measurable_snd.mono le_rfl (ℱ.le _)
    exact (hf (n : ℝ≥0)).measurable.comp (ht.prodMk hs)
  · apply tendsto_pi_nhds.mpr
    intro p
    apply tendsto_const_nhds.congr'
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (congrArg (fun t => f t p.2) (min_eq_left (hn.trans (Nat.cast_le.mpr hk)))).symm

/-- Terminal-density Bayes for a capped, progressive time test up to a
bounded stopping time. The integrability claims are part of the transfer. -/
theorem integral_time_terminalDensity_eq_integral_stopped_weighted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (D f : ℝ≥0 → Ω → ℝ) (hD : Martingale D ℱ P)
    (hDp : IsStronglyProgressive ℱ D) (hf : IsStronglyProgressive ℱ f)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hDT : 0 ≤ᵐ[P] D T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖f t ω‖ ≤ (C : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), f r.toNNReal ω) Q ∧
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω*f r.toNNReal ω) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), f r.toNNReal ω) ∂Q) =
        ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω*f r.toNNReal ω) ∂P := by
  let g (t : ℝ≥0) (ω : Ω) := (Ioc 0 (ρ ω)).indicator (fun u => f u ω) t
  have hga : StronglyAdapted ℱ g := by
    intro t
    have hset : MeasurableSet[ℱ t] {ω | t ∈ Ioc 0 (ρ ω)} := by
      by_cases ht : 0 < t
      · simpa only [mem_Ioc,ht,true_and,WithTop.coe_le_coe] using hρ.measurableSet_ge t
      · have he : {ω | t ∈ Ioc 0 (ρ ω)} = ∅ := by
          ext ω
          simp [ht]
        rw [he]
        exact @MeasurableSet.empty Ω (ℱ t)
    exact (hf.stronglyAdapted t).indicator hset
  have hρm : Measurable ρ := by
    have hs := hρ.measurable_of_le (i := T) (fun ω => WithTop.coe_le_coe.mpr (hρT ω))
    exact hs.untopA.mono (ℱ.le T) le_rfl
  have hgm : Measurable (Function.uncurry g) := by
    have htime : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := measurable_fst
    have hstop : Measurable (fun p : ℝ≥0 × Ω => ρ p.2) := hρm.comp measurable_snd
    have hpos : MeasurableSet {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} :=
      measurableSet_lt (f := fun _ => (0 : ℝ≥0)) (g := Prod.fst) measurable_const htime
    have hle : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ ρ p.2} :=
      measurableSet_le (f := Prod.fst) (g := fun p : ℝ≥0 × Ω => ρ p.2) htime hstop
    have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ioc (0 : ℝ≥0) (ρ p.2)} :=
      hpos.inter hle
    exact (measurable_uncurry_of_stronglyProgressive hf).indicator hset
  have hgC (t : ℝ≥0) (_ : t ≤ T) : ∀ᵐ ω ∂P, ‖g t ω‖ ≤ (C : ℝ) := by
    filter_upwards [hC] with ω hω
    by_cases ht : t ∈ Ioc 0 (ρ ω)
    · simpa only [g,indicator_of_mem ht] using hω t ht.2
    · simp [g,indicator_of_notMem ht]
  have hg (ω : Ω) (r : ℝ) :
      g r.toNNReal ω = (Ioc (0 : ℝ) (ρ ω : ℝ)).indicator (fun s => f s.toNNReal ω) r := by
    have he : r.toNNReal ∈ Ioc 0 (ρ ω) ↔ r ∈ Ioc (0 : ℝ) (ρ ω : ℝ) :=
      and_congr Real.toNNReal_pos Real.toNNReal_le_iff_le_coe
    simp only [g,indicator_apply,he]
  have hLeft (ω : Ω) :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), g r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), f r.toNNReal ω := by
    simp only [hg,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,max_self,min_eq_left (show (ρ ω : ℝ) ≤ (T : ℝ) from hρT ω)]
  have hRight (ω : Ω) :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω*g r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω*f r.toNNReal ω := by
    have hmul (r : ℝ) : D r.toNNReal ω*g r.toNNReal ω =
        (Ioc (0 : ℝ) (ρ ω : ℝ)).indicator (fun s => D s.toNNReal ω*f s.toNNReal ω) r := by
      simp only [hg,indicator_apply]
      split <;> simp_all
    simp only [hmul,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,max_self,min_eq_left (show (ρ ω : ℝ) ≤ (T : ℝ) from hρT ω)]
  simpa only [hLeft,hRight] using integral_time_terminalDensity_eq_integral_weighted
    D g hD (measurable_uncurry_of_stronglyProgressive hDp) hga hgm T hDT C hgC

/-- Bayes for a single original stopped regulator. The upper bound is assumed
only on the stopped prefix. -/
theorem integral_terminalDensity_stopped_push
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : Martingale D ℱ P)
    (hDp : IsStronglyProgressive ℱ D)
    (k : Ω → StieltjesFunction ℝ≥0) (hk : IsStronglyProgressive ℱ (fun t ω => k ω t))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hDT : 0 ≤ᵐ[P] D T)
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D (min t (ρ ω)) ω))
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω)) (hk0 : ∀ᵐ ω ∂P, k ω 0 = 0)
    (A C : ℝ≥0) (hA : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |D t ω| ≤ (A : ℝ))
    (hC : ∀ᵐ ω ∂P, k ω (ρ ω) ≤ (C : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    Integrable (fun ω => k ω (ρ ω)) Q ∧
      Integrable (fun ω => ∫ t in Icc 0 (ρ ω), D t ω ∂(k ω).measure) P ∧
      (∫ ω, k ω (ρ ω) ∂Q) = ∫ ω, (∫ t in Icc 0 (ρ ω), D t ω ∂(k ω).measure) ∂P := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hD.integrable T) hDT]
    exact ENNReal.ofReal_ne_top)
  have hEval (f : ℝ≥0 → Ω → ℝ) (hf : IsStronglyProgressive ℱ f) (t : ℝ≥0) :
      StronglyMeasurable (fun ω => f (min t (ρ ω)) ω) := by
    have he : stoppedProcess f (fun ω => (ρ ω : WithTop ℝ≥0)) t =
        (fun ω => f (min t (ρ ω)) ω) := by
      funext ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    rw [← he]
    exact hf.stronglyMeasurable_stoppedProcess hρ t
  have hkm : StronglyMeasurable (fun ω => k ω (ρ ω)) := by
    simpa only [min_eq_right (hρT _)] using hEval _ hk T
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ k ω (ρ ω) :=
    hk0.mono fun ω hw => hw ▸ (k ω).mono zero_le
  have hnorm : ∀ᵐ ω ∂P, ‖k ω (ρ ω)‖ ≤ (C : ℝ) := by
    filter_upwards [hC,hnonneg] with ω hCω hn
    rwa [Real.norm_of_nonneg hn]
  have hLeft : Integrable (fun ω => k ω (ρ ω)) Q :=
    Integrable.of_bound hkm.aestronglyMeasurable C (hQabs.ae_le hnorm)
  let L (ω : Ω) := stoppedStieltjes (k ω) (ρ ω)
  let U (ω : Ω) := (0 : StieltjesFunction ℝ≥0)
  let g (t : ℝ≥0) (ω : Ω) := D (min t (ρ ω)) ω
  have hMeas : AEStronglyMeasurable (signedStieltjesIntegral L U g T) P := by
    apply aestronglyMeasurable_signedStieltjesIntegral P
    · exact hkc.mono fun ω hω => continuous_stoppedStieltjes _ hω _
    · exact ae_of_all _ fun _ => continuous_const
    · exact hDc.mono fun _ hω => hω.continuousOn
    · exact hEval _ hDp
    · intro t
      simpa only [L,U,stoppedStieltjes_apply,StieltjesFunction.zero_apply,sub_zero] using
        hEval _ hk t
  have hActual (ω : Ω) :
      signedStieltjesIntegral L U g T ω = ∫ t in Icc 0 (ρ ω), D t ω ∂(k ω).measure := by
    change stieltjesPrimitive (L ω) (fun t => g t ω) T -
      stieltjesPrimitive (U ω) (fun t => g t ω) T = _
    rw [show stieltjesPrimitive (L ω) (fun t => g t ω) T =
      stieltjesPrimitive (k ω) (fun t => D t ω) (ρ ω) from
        (stieltjesPrimitive_stopped_weight (k ω) (fun t => D t ω) (ρ ω) T).trans
          (congrArg _ (min_eq_right (hρT ω)))]
    simp [U,stieltjesPrimitive,StieltjesFunction.measure_zero]
  have hRight : Integrable (fun ω => ∫ t in Icc 0 (ρ ω), D t ω ∂(k ω).measure) P := by
    apply Integrable.of_bound (hMeas.congr (ae_of_all _ hActual)) ((A : ℝ)*(C : ℝ))
    filter_upwards [hA,hC,hkc,hk0] with ω hAω hCω hkcω hk0ω
    have hfin : (k ω).measure (Icc 0 (ρ ω)) < ⊤ := by
      rw [StieltjesFunction.measure_Icc]
      exact ENNReal.ofReal_lt_top
    have hh := norm_setIntegral_le_of_norm_le_const
      (f := fun t => D t ω) (C := (A : ℝ)) hfin
      (fun t ht => by simpa only [Real.norm_eq_abs] using hAω t (mem_Icc.mp ht).2)
    rw [stieltjes_real_Icc_of_zero (k ω) hkcω hk0ω] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hCω A.coe_nonneg)
  have hMass : (fun ω => ∫ t in Icc 0 (ρ ω), (1 : ℝ) ∂(k ω).measure)
      =ᵐ[Q] fun ω => k ω (ρ ω) := by
    apply hQabs.ae_le
    filter_upwards [hkc,hk0] with ω hkcω hk0ω
    rw [setIntegral_const,smul_eq_mul,mul_one,stieltjes_real_Icc_of_zero (k ω) hkcω hk0ω]
  have he := integral_stieltjes_stopped_terminalDensity_eq_integral_weighted
    D (fun _ _ => 1) hD hDp (isStronglyProgressive_const ℱ 1) k hk ρ hρ T hρT hDT
    hDc hDr (ae_of_all _ fun _ => continuous_const) hkc A 1 C hA
    (ae_of_all _ fun _ _ _ => by simp)
    (by filter_upwards [hC,hk0] with ω hc h0; simpa only [h0,sub_zero] using hc)
  rw [integral_congr_ae hMass] at he
  exact ⟨hLeft,hRight,by simpa only [mul_one] using he⟩

end InterlacingDiffusions.Stochastic
