module

public import InterlacingDiffusions.Stochastic.FellerEndpoint
public import InterlacingDiffusions.Analysis.ScalarOneWallExhaustion
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension

/-! One regular physical wall plus a strict artificial interior endpoint
supplies an exact closed-interval chart. The normalization of every
scale-speed Lyapunov potential agrees on that closed chart. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions

namespace ScalarOneWallExhaustion
variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {a b : ℝ → ℝ} (E : ScalarOneWallExhaustion I isLower wall)
  (R : ScalarDiffusionRegularOn a b I)
include R

theorem exists_twoRegularExtension_of_bcPlus (D : ScalarRegularEndpointLimits a b I wall)
    (n : ℕ) : Nonempty (ScalarTwoRegularExtension a b (E.lower n) (E.upper n)) := by
  let l := E.lower n
  let u := E.upper n
  have hlu : l < u := E.lower_lt_upper n
  have hI : Ioo l u ⊆ I := by
    intro z hz
    apply E.chart_subset n
    refine ⟨Ioo_subset_Icc_self hz, ?_⟩
    cases isLower
    · exact fun hw => hz.2.ne (mem_singleton_iff.mp hw)
    · exact fun hw => hz.1.ne' (mem_singleton_iff.mp hw)
  have R' : ScalarDiffusionRegularOn a b (Ioo l u) :=
    ⟨isOpen_Ioo,ordConnected_Ioo,R.diffusion.mono hI,fun z hz => R.positive z (hI hz), R.drift.mono hI⟩
  have hReal : ScalarRegularEndpointLimits a b (Ioo l u) wall := by
    obtain ⟨d,hd⟩ := D.dual_drift_limit
    exact ⟨fun hw => D.endpoint_outside (hI hw),D.positive,
      D.diffusion_limit.mono_left (nhdsWithin_mono _ hI),D.drift_limit.mono_left (nhdsWithin_mono _ hI),
      d,hd.mono_left (nhdsWithin_mono _ hI)⟩
  have hArt : ScalarRegularEndpointLimits a b (Ioo l u) (E.cutoff n) := by
    have he := E.cutoff_mem n
    refine ⟨?_,R.positive _ he,
      ((R.diffusion.continuousOn.continuousAt (R.isOpen.mem_nhds he)).continuousWithinAt),
      (R.drift.continuousAt (R.isOpen.mem_nhds he)).continuousWithinAt,
      (deriv a (E.cutoff n) - b (E.cutoff n)),
      (R.dual.drift.continuousAt (R.isOpen.mem_nhds he)).continuousWithinAt⟩
    cases isLower
    · exact fun h => (lt_irrefl (E.cutoff n)) h.1
    · exact fun h => (lt_irrefl (E.cutoff n)) h.2
  cases isLower
  · exact exists_scalarTwoRegularExtension_of_bcPlus R' hlu hArt hReal
  · exact exists_scalarTwoRegularExtension_of_bcPlus R' hlu hReal hArt

end ScalarOneWallExhaustion

namespace ScalarTwoRegularExtension

variable {a b : ℝ → ℝ} {l u : ℝ} (D : ScalarTwoRegularExtension a b l u)

theorem fellerSpeedDensity_eq {c x k : ℝ} (hc : c ∈ Icc l u) (hx : x ∈ Icc l u) :
    scalarSpeedDensity D.diffusion D.drift c k x = scalarSpeedDensity a b c k x := by
  rw [scalarSpeedDensity,scalarSpeedDensity,D.diffusion_eq hx,D.scaleDensity_eq hc hx k]

theorem fellerSpeedPrimitive_eq {c x k : ℝ} (hc : c ∈ Icc l u) (hx : x ∈ Icc l u) :
    scalarSpeedPrimitive D.diffusion D.drift c k x = scalarSpeedPrimitive a b c k x := by
  apply intervalIntegral.integral_congr
  intro z hz
  exact D.fellerSpeedDensity_eq hc (uIcc_subset_Icc hc hx hz)

theorem fellerPotential_eq {c k q z : ℝ} (hc : c ∈ Icc l u) (hq : q ∈ Icc l u) (hz : z ∈ Icc l u) :
    scalarFellerPotential D.diffusion D.drift c k q z = scalarFellerPotential a b c k q z := by
  apply intervalIntegral.integral_congr
  intro y hy
  have h := uIcc_subset_Icc hq hz hy
  simp only [scalarFellerIntegrand,D.scaleDensity_eq hc h k,
    D.fellerSpeedPrimitive_eq hc h,D.fellerSpeedPrimitive_eq hc hq]

end ScalarTwoRegularExtension

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- Moving the anchor toward the left enlarges the right potential.
The left potential has the ordered symmetric comparison. -/
theorem fellerPotential_mono_anchor_opposite
    {c k p q z : ℝ} (hc : c ∈ I) (hk : 0 < k) (hp : p ∈ I) (hq : q ∈ I) (hz : z ∈ I)
    (hpq : p ≤ q) :
    (q ≤ z → scalarFellerPotential a b c k q z ≤ scalarFellerPotential a b c k p z) ∧
    (z ≤ p → scalarFellerPotential a b c k p z ≤ scalarFellerPotential a b c k q z) := by
  let fq := scalarFellerIntegrand a b c k q
  let fp := scalarFellerIntegrand a b c k p
  have hqC : ContinuousOn fq I := (R.fellerIntegrand_contDiffOn hc hk).continuousOn
  have hpC : ContinuousOn fp I := (R.fellerIntegrand_contDiffOn hc hk).continuousOn
  have hM := R.speedPrimitive_monotoneOn hc hk hp hq hpq
  have hcmp (y : ℝ) : fq y ≤ fp y :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hM _) (scalarScaleDensity_pos a b c hk y).le
  constructor
  · intro hqz
    have hpqInt : IntervalIntegrable fp volume p q :=
      (hpC.mono (R.ordConnected.uIcc_subset hp hq)).intervalIntegrable
    have hpzInt : IntervalIntegrable fp volume q z :=
      (hpC.mono (R.ordConnected.uIcc_subset hq hz)).intervalIntegrable
    have hqzInt : IntervalIntegrable fq volume q z :=
      (hqC.mono (R.ordConnected.uIcc_subset hq hz)).intervalIntegrable
    have hNon : 0 ≤ ∫ y in p..q, fp y := intervalIntegral.integral_nonneg hpq fun y hy =>
      R.fellerIntegrand_nonneg hc hk hp (R.ordConnected.out hp hq hy) hy.1
    change (∫ y in q..z, fq y) ≤ ∫ y in p..z, fp y
    rw [← intervalIntegral.integral_add_adjacent_intervals hpqInt hpzInt]
    exact (intervalIntegral.integral_mono_on hqz hqzInt hpzInt (fun y _ => hcmp y)).trans
      (le_add_of_nonneg_left hNon)
  · intro hzp
    have hzpInt : IntervalIntegrable (fun y => -fq y) volume z p :=
      (hqC.neg.mono (R.ordConnected.uIcc_subset hz hp)).intervalIntegrable
    have hpqInt : IntervalIntegrable (fun y => -fq y) volume p q :=
      (hqC.neg.mono (R.ordConnected.uIcc_subset hp hq)).intervalIntegrable
    have hppInt : IntervalIntegrable (fun y => -fp y) volume z p :=
      (hpC.neg.mono (R.ordConnected.uIcc_subset hz hp)).intervalIntegrable
    have hNon : 0 ≤ ∫ y in p..q, -fq y := intervalIntegral.integral_nonneg hpq fun y hy =>
      neg_nonneg.mpr (R.fellerIntegrand_nonpos hc hk hq (R.ordConnected.out hp hq hy) hy.2)
    have hcalc : (∫ y in z..p, -fp y) ≤ ∫ y in z..q, -fq y := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hzpInt hpqInt]
      exact (intervalIntegral.integral_mono_on hzp hppInt hzpInt (fun y _ => neg_le_neg (hcmp y))).trans
        (le_add_of_nonneg_right hNon)
    simpa only [scalarFellerPotential,fp,fq,intervalIntegral.integral_neg,← intervalIntegral.integral_symm] using hcalc

end ScalarDiffusionRegularOn
end InterlacingDiffusions
