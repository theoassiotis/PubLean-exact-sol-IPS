module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarCumulative

/-! Finite-interval and physical-endpoint flux forms of the §4
scalar identities. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (K : LifetimeScalarKernelFamily a (fun z => deriv a z + b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "p" => actualLifetimeRegularDensity F R hNull hanchor hscale
local notation "q" => actualLifetimeRegularDensity K R.edgeShift hNull hanchor hscale
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hanchor
  (one_div_pos.mpr (mul_pos (R.positive anchor hanchor) hscale))
local notation "dp" => (fun (t : ℝ≥0) (x z : ℝ) => deriv (fun r => p t r z) x)

variable {v : ℝ} (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I anchor scale v = ⊤)
  (hU : scalarFellerUpperSigma a b I anchor scale v = ⊤)

include G hv hL hU in
/-- The finite-interval flux of the starting-point derivative is the
difference of the reversed actual dual densities. -/
theorem intervalIntegral_edgeDensity_start_deriv
    {t : ℝ≥0} (ht : 0 < t) (x l u : I) :
    (∫ z in l.val..u.val, dp t x.val z) = phat t l.val x.val - phat t u.val x.val := by
  have hD (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (fun w => phat t w x.val) (-dp t x.val z) z :=
    hasDerivAt_reversed_dual_of_cumulative R.isOpen R.ordConnected R.isOpen
      (F.absorbedRealCDF t) (p t) (phat t) (dp t)
      (fun u hu y hy => actual_absorbedCDF_terminal_deriv F R hNull hanchor hscale ht ⟨y,hy⟩ ⟨u,hu⟩)
      (fun u hu y hy => actual_absorbedCDF_start_deriv_of_nonregular
        F G R hNull hanchor hscale hv (Or.inl hL) (Or.inl hU) ht ⟨y,hy⟩ ⟨u,hu⟩)
      (fun u hu y hy => (actualLifetimeRegularDensity_differentiableAt_start
        F R hNull hanchor hscale ht hy ⟨u,hu⟩).hasDerivAt)
      (actualLifetimeRegularDensity_continuousOn_pair F R hNull hanchor hscale ht)
      (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hanchor hscale ht) hz x.prop
  have hSeg := R.ordConnected.uIcc_subset l.prop u.prop
  have hC : ContinuousOn (dp t x.val) (uIcc l.val u.val) :=
    (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hanchor hscale ht).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨x.prop,hSeg hz⟩)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => hD z (hSeg hz)) hC.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hh
  linarith only [hh]

include G hv hL hU in
/-- The scalar derivative integrals at both physical endpoints, taken
along any source interior exhaustion. This uses the zero trace of the
dual at a primal inaccessible endpoint. -/
theorem tendsto_intervalIntegral_edgeDensity_start_deriv
    (hb : ContDiffOn ℝ 1 b I) {c : ℝ} (hc : ∀ z ∈ I, deriv b z = c)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => ∫ z in J.lower n..y.val, dp t x.val z) atTop
      (𝓝 (-Real.exp (c * (t : ℝ)) * q t x.val y.val)) ∧
    Tendsto (fun n => ∫ z in y.val..J.upper n, dp t x.val z) atTop
      (𝓝 (Real.exp (c * (t : ℝ)) * q t x.val y.val)) := by
  have hCon := K.actualLifetimeRegularDensity_edge_conjugacy G R hNull hanchor hb hscale hc x y ht
  have hY : phat t y.val x.val = Real.exp (c * (t : ℝ)) * q t x.val y.val := by
    rw [hCon,← mul_assoc,← Real.exp_add]
    simp [neg_mul]
  have hLo := G.actualDualDensity_lowerExhaustion_tendsto_zero_of_primalSigma R hNull
    hanchor hscale ⟨v,hv⟩ x hL ht J
  have hUp := G.actualDualDensity_upperExhaustion_tendsto_zero_of_primalSigma R hNull
    hanchor hscale ⟨v,hv⟩ x hU ht J
  have hl (n : ℕ) : J.lower n ∈ I := J.inside n ⟨le_rfl,
    ((J.lower_initial n).trans (J.upper_initial n)).le⟩
  have hu (n : ℕ) : J.upper n ∈ I := J.inside n
    ⟨((J.lower_initial n).trans (J.upper_initial n)).le,le_rfl⟩
  constructor
  · rw [neg_mul,← hY,← zero_sub (phat t y.val x.val)]
    exact (hLo.sub_const _).congr fun n =>
      (F.intervalIntegral_edgeDensity_start_deriv G R hNull hanchor hscale hv hL hU
        ht x ⟨J.lower n,hl n⟩ y).symm
  · rw [← hY,← sub_zero (phat t y.val x.val)]
    exact (tendsto_const_nhds.sub hUp).congr fun n =>
      (F.intervalIntegral_edgeDensity_start_deriv G R hNull hanchor hscale hv hL hU
        ht x y ⟨J.upper n,hu n⟩).symm

include G hv hL hU in
/-- When the derivative is Lebesgue integrable on the two tails, the
physical-endpoint flux identities give the signed integrals in (54)
and in the proof of Proposition 4.2. -/
theorem integral_edgeDensity_start_deriv
    (hb : ContDiffOn ℝ 1 b I) {c : ℝ} (hc : ∀ z ∈ I, deriv b z = c)
    {t : ℝ≥0} (ht : 0 < t) (x y : I)
    (hIntL : IntegrableOn (dp t x.val) (I ∩ Iic y.val))
    (hIntU : IntegrableOn (dp t x.val) (I ∩ Ici y.val)) :
    (∫ z in I ∩ Iic y.val, dp t x.val z) = -Real.exp (c * (t : ℝ)) * q t x.val y.val ∧
    (∫ z in I ∩ Ici y.val, dp t x.val z) = Real.exp (c * (t : ℝ)) * q t x.val y.val := by
  let SL (n : ℕ) := I ∩ Ioc (E.lower n) y.val
  let SU (n : ℕ) := I ∩ Ioc y.val (E.upper n)
  have hLmono : Monotone SL := fun n m hn z hz =>
    ⟨hz.1,(E.lower_antitone hn).trans_lt hz.2.1,hz.2.2⟩
  have hUmono : Monotone SU := fun n m hn z hz =>
    ⟨hz.1,hz.2.1,hz.2.2.trans (E.upper_monotone hn)⟩
  have hSL : (⋃ n, SL n) = I ∩ Iic y.val := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨hn.1,hn.2.2⟩
    · intro hz
      obtain ⟨n,hn⟩ := E.covers z hz.1
      exact ⟨n,hz.1,hn.1,hz.2⟩
  have hSU : (⋃ n, SU n) = I ∩ Ioi y.val := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨hn.1,hn.2.1⟩
    · intro hz
      obtain ⟨n,hn⟩ := E.covers z hz.1
      exact ⟨n,hz.1,hz.2,hn.2.le⟩
  have hUpperSet : (I ∩ Ici y.val : Set ℝ) =ᵐ[volume] I ∩ Ioi y.val := by
    have hne : ∀ᵐ z : ℝ ∂volume, z ∉ ({y.val} : Set ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton y.val)
    filter_upwards [hne] with z hz
    apply propext
    have hz' : z ≠ y.val := fun he => hz (mem_singleton_iff.mpr he)
    constructor <;> intro h
    · exact ⟨h.1,lt_of_le_of_ne h.2 (Ne.symm hz')⟩
    · exact ⟨h.1,h.2.le⟩
  have hLimL := tendsto_setIntegral_of_monotone (μ := volume)
    (s := SL) (fun _ => R.isOpen.measurableSet.inter measurableSet_Ioc) hLmono
    (show IntegrableOn (dp t x.val) (⋃ n, SL n) by rwa [hSL])
  have hLimU := tendsto_setIntegral_of_monotone (μ := volume)
    (s := SU) (fun _ => R.isOpen.measurableSet.inter measurableSet_Ioc) hUmono
    (show IntegrableOn (dp t x.val) (⋃ n, SU n) by
      rw [hSU]
      exact hIntU.mono_set (inter_subset_inter_right I Ioi_subset_Ici_self))
  rw [hSL] at hLimL
  rw [hSU,← setIntegral_congr_set hUpperSet] at hLimU
  obtain ⟨N,hN⟩ := E.covers y.val y.prop
  have hEachL : ∀ᶠ n in atTop, (∫ z in SL n, dp t x.val z) = ∫ z in E.lower n..y.val, dp t x.val z :=
    eventually_atTop.mpr ⟨N,fun n hn => by
      have hly := (E.lower_antitone hn).trans hN.1.le
      rw [intervalIntegral.integral_of_le hly]
      have hB : Ioc (E.lower n) y.val ⊆ I := fun z hz =>
        E.inside n ⟨hz.1.le,hz.2.trans (hN.2.le.trans (E.upper_monotone hn))⟩
      change (∫ z in I ∩ Ioc (E.lower n) y.val, dp t x.val z) = _
      rw [inter_eq_right.mpr hB]⟩
  have hEachU : ∀ᶠ n in atTop, (∫ z in SU n, dp t x.val z) = ∫ z in y.val..E.upper n, dp t x.val z :=
    eventually_atTop.mpr ⟨N,fun n hn => by
      have hyu := hN.2.le.trans (E.upper_monotone hn)
      rw [intervalIntegral.integral_of_le hyu]
      have hB : Ioc y.val (E.upper n) ⊆ I := fun z hz =>
        E.inside n ⟨((E.lower_antitone hn).trans hN.1.le).trans hz.1.le,hz.2⟩
      change (∫ z in I ∩ Ioc y.val (E.upper n), dp t x.val z) = _
      rw [inter_eq_right.mpr hB]⟩
  obtain ⟨hE1,hE2⟩ := F.tendsto_intervalIntegral_edgeDensity_start_deriv G K R
    hNull hanchor hscale hv hL hU hb hc ht x y E
  exact ⟨tendsto_nhds_unique (hLimL.congr' hEachL) hE1,
    tendsto_nhds_unique (hLimU.congr' hEachU) hE2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
