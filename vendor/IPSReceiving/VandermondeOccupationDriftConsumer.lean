import VandermondeOccupationStoppedDynkinConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- Joint drift integrability on a physically stopped interval. The sign
of a reciprocal is reversed when passing from the increasing gap to
its contribution to the drift of the lower-ranked particle. -/
theorem vandermonde_repulsiveDrift_integrable_through_chartClock
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    (C : Coefficients) (I : Set ℝ) (hI : IsOpen I) (hA : ∀ z ∈ I, 0 < C.a z)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hStrict : ∀ᵐ ω ∂μ, ∀ t > 0, StrictMono (X t ω))
    {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I)
    (hInit : ∀ᵐ ω ∂μ, ∀ i, X 0 ω i ∈ Ioo l u)
    (T : ℝ≥0) (hDynkin : HasVandermondeChartDynkin μ C X l u T)
    (i : Fin N) :
    let τ := vandermondeChartClock X l u T
    let ρ := (volume.restrict (Ioc 0 (T : ℝ))).prod μ
    IntegrableOn (fun z : ℝ × Ω => repulsiveDrift C i (X z.1.toNNReal z.2))
      {z | z.1 ≤ (τ z.2 : ℝ)} ρ := by
  intro τ ρ
  let D : Set (ℝ × Ω) := {z | z.1 ≤ (τ z.2 : ℝ)}
  let Z (z : ℝ × Ω) := X z.1.toNNReal z.2
  have hXm : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc (fun t => ((hXa t).mono (F.le t)).measurable)
  have hZm : Measurable Z :=
    hXm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hτ : Measurable τ :=
    vandermonde_finite_stoppingClock_measurable (vandermondeChartClock_isStoppingTime hXa hXc l u T)
  have hD : MeasurableSet D :=
    measurableSet_le measurable_fst (hτ.coe_nnreal_real.comp measurable_snd)
  have hTime : ∀ᵐ z ∂ρ, z.1 ∈ Ioc 0 (T : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hInit' : ∀ᵐ z ∂ρ, ∀ k, X 0 z.2 k ∈ Ioo l u :=
    Measure.quasiMeasurePreserving_snd.ae hInit
  have hState : ∀ᵐ z ∂ρ.restrict D, Z z i ∈ Icc l u := by
    filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hTime,ae_restrict_of_ae hInit'] with z hz ht hInitz
    have hz' : z.1.toNNReal ≤ τ z.2 := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ ht.1.le]
      exact hz)
    exact vandermondeChartClock_mem_Icc_through hlu T (hXc z.2) hInitz _ hz' i
  have hACont : Continuous (fun x : ℝ => 2 * C.a x) := by unfold Coefficients.a; fun_prop
  have hBCont : Continuous C.b := by unfold Coefficients.b; fun_prop
  obtain ⟨A,hBoundA⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hACont.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hBCont.continuousOn
  have hZi : Measurable (fun z => Z z i) := (measurable_pi_apply i).comp hZm
  have hBare : Integrable (fun z => C.b (Z z i)) (ρ.restrict D) :=
    (integrable_const B).mono' (hBCont.measurable.comp hZi).aestronglyMeasurable
      (hState.mono fun _ hz => hB _ hz)
  have hPair (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      Integrable (fun z => 1 / (Z z i - Z z j)) (ρ.restrict D) := by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hji with hji' | hij'
    · simpa only [one_div,IntegrableOn,Z,ρ,D,τ] using vandermonde_inverseGap_occupation_through_chartClock μ C I hI hA X
        hXa hXc hStrict hlu hseg hInit T hDynkin hji'
    · have h := (vandermonde_inverseGap_occupation_through_chartClock μ C I hI hA X
        hXa hXc hStrict hlu hseg hInit T hDynkin hij').neg
      have he (z : ℝ × Ω) : (- (Z z j - Z z i)⁻¹) = 1 / (Z z i - Z z j) := by
        rw [one_div,← inv_neg,neg_sub]
      exact h.congr (Eventually.of_forall he)
  have hSum := integrable_finsetSum (Finset.univ.erase i) hPair
  exact hBare.add (hSum.bdd_mul ((hACont.measurable.comp hZi).aestronglyMeasurable)
    (hState.mono fun _ hz => hBoundA _ hz))

/-- Fubini readout of the chart estimate as samplewise integrability of
the actual SDE drift on the entire stopped interval from time zero. -/
theorem vandermonde_repulsiveDrift_intervalIntegrable_through_chartClock
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    (C : Coefficients) (I : Set ℝ) (hI : IsOpen I) (hA : ∀ z ∈ I, 0 < C.a z)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hStrict : ∀ᵐ ω ∂μ, ∀ t > 0, StrictMono (X t ω))
    {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I)
    (hInit : ∀ᵐ ω ∂μ, ∀ i, X 0 ω i ∈ Ioo l u)
    (T : ℝ≥0) (hDynkin : HasVandermondeChartDynkin μ C X l u T) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin N) (t : ℝ≥0), t ≤ vandermondeChartClock X l u T ω →
      IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal ω)) volume 0 (t : ℝ) := by
  let τ := vandermondeChartClock X l u T
  let D : Set (ℝ × Ω) := {z | z.1 ≤ (τ z.2 : ℝ)}
  have hτ : Measurable τ :=
    vandermonde_finite_stoppingClock_measurable (vandermondeChartClock_isStoppingTime hXa hXc l u T)
  have hD : MeasurableSet D :=
    measurableSet_le measurable_fst (hτ.coe_nnreal_real.comp measurable_snd)
  apply ae_all_iff.mpr
  intro i
  let f (z : ℝ × Ω) := repulsiveDrift C i (X z.1.toNNReal z.2)
  have hf := (vandermonde_repulsiveDrift_integrable_through_chartClock μ C I hI hA X
    hXa hXc hStrict hlu hseg hInit T hDynkin i).integrable_indicator hD
  filter_upwards [hf.prod_left_ae] with ω hω t ht
  have he : (fun r : ℝ => D.indicator f (r,ω)) =
      (Iic (τ ω : ℝ)).indicator (fun r => repulsiveDrift C i (X r.toNNReal ω)) := by
    funext r
    rfl
  rw [he,integrable_indicator_iff measurableSet_Iic,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic] at hω
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)).mpr
  apply hω.mono_measure
  apply Measure.restrict_mono
  · intro r hr
    exact ⟨hr.2.trans (NNReal.coe_le_coe.mpr ht),hr.1,hr.2.trans
      (NNReal.coe_le_coe.mpr (ht.trans (vandermondeChartClock_le X l u T ω)))⟩
  · exact le_rfl

/-- The deterministic starts may be weakly ordered. A countable chart
exhaustion and the continuity of every coordinate on bounded time intervals
yield pathwise drift integrability simultaneously at every finite time. -/
theorem vandermonde_repulsiveDrift_intervalIntegrable_of_chartDynkin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    (C : Coefficients) (I : Set ℝ) (hI : IsOpen I) (hconn : OrdConnected I)
    (hA : ∀ z ∈ I, 0 < C.a z) {c : ℝ} (hc : c ∈ I)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hStrict : ∀ᵐ ω ∂μ, ∀ t > 0, StrictMono (X t ω))
    (hAllI : ∀ᵐ ω ∂μ, ∀ (t : ℝ≥0) (i : Fin N), X t ω i ∈ I)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I) (hInit : ∀ᵐ ω ∂μ, X 0 ω = x)
    (hDynkin : ∀ {l u : ℝ}, l < u → Icc l u ⊆ I → (∀ i, x i ∈ Ioo l u) →
      ∀ T : ℝ≥0, HasVandermondeChartDynkin μ C X l u T) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin N) (t : ℝ≥0),
      IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal ω)) volume 0 (t : ℝ) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion hI hconn hc
  obtain ⟨n₀,hn₀⟩ := E.eventually_contains_compact (Set.finite_range x).isCompact (by rintro _ ⟨i,rfl⟩; exact hx i)
  let l (n : ℕ) := E.lower (n₀+n)
  let u (n : ℕ) := E.upper (n₀+n)
  have hlu (n : ℕ) : l n < u n := (E.lower_initial _).trans (E.upper_initial _)
  have hseg (n : ℕ) : Icc (l n) (u n) ⊆ I := E.inside _
  have hstart (n : ℕ) (i : Fin N) : x i ∈ Ioo (l n) (u n) :=
    hn₀ _ (Nat.le_add_right _ _) (Set.mem_range_self i)
  have hCharts (n k : ℕ) := vandermonde_repulsiveDrift_intervalIntegrable_through_chartClock
    μ C I hI hA X hXa hXc hStrict (hlu n) (hseg n)
      (hInit.mono fun _ h i => by rw [h]; exact hstart n i) (k : ℝ≥0)
      (hDynkin (hlu n) (hseg n) (hstart n) (k : ℝ≥0))
  filter_upwards [hAllI,ae_all_iff.mpr fun n => ae_all_iff.mpr (hCharts n)] with ω hIω hChartsω i t
  let K : Set ℝ := ⋃ j : Fin N, (fun r => X r ω j) '' Icc (0 : ℝ≥0) t
  have hK : IsCompact K := isCompact_iUnion fun j =>
    isCompact_Icc.image ((continuous_apply j).comp (hXc ω))
  have hKI : K ⊆ I := by
    intro y hy
    obtain ⟨j,r,_,rfl⟩ := mem_iUnion.mp hy
    exact hIω r j
  obtain ⟨n₁,hn₁⟩ := E.eventually_contains_compact hK hKI
  have hPrefix (r : ℝ≥0) (hr : r ≤ t) (j : Fin N) : X r ω j ∈ Ioo (l n₁) (u n₁) :=
    hn₁ _ (Nat.le_add_left _ _) (mem_iUnion.mpr ⟨j,r,⟨bot_le,hr⟩,rfl⟩)
  obtain ⟨k,hk⟩ := exists_nat_gt t
  apply hChartsω n₁ k i t
  by_contra! ht
  have hTouch := boundedClosedExitTime_touch (fun r ξ => vandermondeChartSensor (l n₁) (u n₁) (X r ξ))
    (k : ℝ≥0) ω ((vandermondeChartSensor_continuous (l n₁) (u n₁)).comp (hXc ω)) (ht.trans hk)
  exact (not_le_of_gt (vandermondeChartSensor_pos (hlu n₁)
    (hPrefix _ ht.le))) hTouch

#print axioms vandermonde_repulsiveDrift_integrable_through_chartClock
#print axioms vandermonde_repulsiveDrift_intervalIntegrable_of_chartDynkin

end ExactSolIPS
