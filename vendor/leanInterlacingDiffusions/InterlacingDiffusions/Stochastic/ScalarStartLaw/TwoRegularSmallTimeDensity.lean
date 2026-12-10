module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerTerminalDerivativeEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeDiagonal

/-! The physical two-wall Lebesgue transition has the compact small-time
bounds required for the actual block initial trace. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "speed" => scalarSpeedDensity a b ((l+u)/2) 1
local notation "ν" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "H" => Lp ℂ 2 ν
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "q" => F.reflectedRieszRow hlu hNull L hb R

/-- The physical Riesz rows obey uniform inverse-time value and
increment bounds all the way to either reflecting endpoint. -/
theorem reflectedRieszRow_small_time_norm_and_increment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      (∀ x ∈ Icc l u, ‖q t x‖ ≤ C/(t:ℝ)) ∧
      ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ‖q t x-q t y‖ ≤ (C/(t:ℝ))*‖x-y‖ := by
  obtain ⟨A,D₀,hA,hD,hTest⟩ :=
    F.exists_ambientReflectedTimeKernel_borel_bounds_uniform hlu hNull L hb R
  have hc : (l+u)/2 ∈ I := ⟨by linarith, by linarith⟩
  let W := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc).some
  have hSpeed := scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R
  refine ⟨4*(A+D₀), by positivity, fun t ht ht₁ => ?_⟩
  let M := A + D₀/(t:ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBound : CompactNonnegativeL2Bounds ν (κ t) I (Icc l u) M := by
    constructor
    intro K _ _ f g hg _ B₀ hG _ hfg
    simpa only [Real.norm_eq_abs] using hTest t ht f g hg ⟨B₀,hG⟩ hfg
  have hFin (x : ℝ) (_ : x ∈ Icc l u) : IsFiniteMeasure (κ t x) := inferInstance
  have hAC (x : ℝ) (_ : x ∈ Icc l u) : κ t x ≪ ν :=
    F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull L hb R ht x
  let ev := restrictedKernelL2Evaluation W hSpeed hFin hAC hM hBound
  let dual := InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)
  have hEval (x : Icc l u) : dual (q t x.val) = ev x := by
    ext f
    change (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν) (q t x.val)) f = ev x f
    rw [InnerProductSpace.toDual_apply_apply, restrictedKernelL2Evaluation_apply]
    exact F.reflectedRieszRow_eval hlu hNull L hb R ht x.val f
  have ht' := NNReal.coe_pos.mpr ht
  have hRate : 4*M ≤ 4*(A+D₀)/(t:ℝ) := by
    apply (le_div_iff₀ ht').mpr
    have ht₁' : (t:ℝ) ≤ 1 := by exact_mod_cast ht₁
    have hAt : A * (t:ℝ) ≤ A := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁' hA
    dsimp [M]
    field_simp [ne_of_gt ht']
    nlinarith only [hAt,ht']
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · calc
      ‖q t x‖ = ‖dual (q t x)‖ := (dual.norm_map (q t x)).symm
      _ = ‖ev ⟨x,hx⟩‖ := by rw [hEval ⟨x,hx⟩]
      _ ≤ 4*M := restrictedKernelL2Evaluation_norm_le W hSpeed hFin hAC hM hBound ⟨x,hx⟩
      _ ≤ _ := hRate
  · calc
      ‖q t x-q t y‖ = ‖dual (q t x)-dual (q t y)‖ := by rw [← map_sub,dual.norm_map]
      _ = ‖ev ⟨x,hx⟩-ev ⟨y,hy⟩‖ := by rw [hEval ⟨x,hx⟩,hEval ⟨y,hy⟩]
      _ ≤ (4*M)*‖x-y‖ :=
        restrictedKernelL2Evaluation_sub_norm_le W hSpeed hFin hAC hM hBound ⟨y,hy⟩ ⟨x,hx⟩
      _ ≤ _ := mul_le_mul_of_nonneg_right hRate (norm_nonneg _)

/-- The actual reflected rows, extended by zero on the terminal
complement of the physical interior, are Lebesgue densities. -/
theorem indicator_reflectedLebesgueDensity_properties {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    let d := (Ioo l u).indicator (p t x)
    Measurable d ∧ (∀ y, 0 ≤ d y) ∧ Integrable d volume ∧
      κ t x = volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
  classical
  let d := (Ioo l u).indicator (p t x)
  have hPC := F.reflectedLebesgueDensity_continuousOn_positive hlu hNull L hb R
  have hP : ContinuousOn (p t x) I := by
    let g (y : ℝ) := ((t : ℝ),x,y)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using
      hPC.comp hg.continuousOn (fun y hy => ⟨NNReal.coe_pos.mpr ht,mem_univ x,hy⟩)
  have hdM : Measurable d := by
    have he : d = (Ioo l u).piecewise (p t x) (fun _ => (0 : ℝ)) := by
      funext y
      by_cases hy : y ∈ I <;> simp [d,hy]
    rw [he]
    exact hP.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hd₀ (y : ℝ) : 0 ≤ d y := indicator_nonneg (fun z hz =>
    F.reflectedLebesgueDensity_nonneg hlu hNull L hb R ht x hz) y
  have hEq : κ t x = volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
    rw [F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R ht x,
      ← withDensity_indicator (measurableSet_Ioo : MeasurableSet I)]
    congr 1
    funext y
    by_cases hy : y ∈ I <;> simp [d,hy]
  have hInt : Integrable d volume := by
    refine ⟨hdM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hd₀)).mpr ?_⟩
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hEq]
    exact measure_lt_top _ _
  exact ⟨hdM,hd₀,hInt,hEq⟩

/-- Inverse-time Riesz estimates give inverse-square value and terminal
increment bounds for the physical Lebesgue density. -/
theorem reflectedLebesgueDensity_local_small_time_value_and_increment
    {α β : ℝ} (hJ : Icc α β ⊆ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      let M := C/(t:ℝ)^2
      (∀ x ∈ Icc α β, ∀ y ∈ Icc α β, ‖p t x y‖ ≤ M) ∧
      ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, ∀ z ∈ Icc α β,
        ‖p t x z-p t x y‖ ≤ M*‖z-y‖ := by
  have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  have hk : (0:ℝ) < 1 := by norm_num
  obtain ⟨A,hA,hRow⟩ := F.reflectedRieszRow_small_time_norm_and_increment hlu hNull L hb R
  let s' (z : ℝ) := -((deriv a z-b z)/a z)*speed z
  have ha' := R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hs' : ContinuousOn s' I :=
    (((ha'.sub R.drift).div R.diffusion.continuousOn (fun z hz => (R.positive z hz).ne')).neg).mul
      (R.speedDensity_continuousOn hc hk)
  obtain ⟨D₁,hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn ((R.speedDensity_continuousOn hc hk).mono hJ)
  obtain ⟨D₂,hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs'.mono hJ)
  let C := max D₁ 0
  let D₀ := max D₂ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hSp (z : ℝ) (hz : z ∈ Icc α β) : ‖speed z‖ ≤ C :=
    (hD₁ z hz).trans (le_max_left _ _)
  have hSpI (z w : ℝ) (hz : z ∈ Icc α β) (hw : w ∈ Icc α β) :
      ‖speed z-speed w‖ ≤ D₀*‖z-w‖ :=
    (convex_Icc α β).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (R.hasDerivAt_speedDensity hc (hJ hy) hk).differentiableAt)
      (fun y hy => by
        rw [(R.hasDerivAt_speedDensity hc (hJ hy) hk).deriv]
        exact (hD₂ y hy).trans (le_max_left _ _)) hw hz
  refine ⟨(C+D₀)*(2*A)^2,by positivity,fun t ht ht₁ => ?_⟩
  let s := t/2
  let K := 2*A/(t:ℝ)
  have hs : 0 < s := div_pos ht (by norm_num)
  have hs₁ : s ≤ 1 := (div_le_self t.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) :
    (s : ℝ) ≤ (t : ℝ)).trans (by exact_mod_cast ht₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKs : A/(s:ℝ) = K := by dsimp [K,s]; ring
  have hQ (x : ℝ) (hx : x ∈ Icc α β) : ‖q s x‖ ≤ K :=
    hKs ▸ (hRow s hs hs₁).1 x (Ioo_subset_Icc_self (hJ hx))
  have hQL (x y : ℝ) (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) :
      ‖q s x-q s y‖ ≤ K*‖x-y‖ :=
    hKs ▸ (hRow s hs hs₁).2 x (Ioo_subset_Icc_self (hJ hx)) y (Ioo_subset_Icc_self (hJ hy))
  have hInner (p₁ p₂ : H) : ‖(inner ℂ p₁ p₂).re‖ ≤ ‖p₁‖*‖p₂‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hF (x y : ℝ) :
      p t x y = speed y*(inner ℂ (q s x) (q s y)).re :=
    rfl
  have hM : (C+D₀)*K^2 = (C+D₀)*(2*A)^2/(t:ℝ)^2 := by dsimp [K]; ring
  refine ⟨fun x hx y hy => ?_,fun x hx y hy z hz => ?_⟩
  · rw [hF x y,norm_mul,← hM]
    have hI := (hInner (q s x) (q s y)).trans (mul_le_mul (hQ x hx) (hQ y hy) (norm_nonneg _) hK)
    exact (mul_le_mul ((hSp y hy).trans (le_add_of_nonneg_right hD₀)) hI (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · let f (y : ℝ) := (inner ℂ (q s x) (q s y)).re
    have hV : ‖f z‖ ≤ K*K := (hInner (q s x) (q s z)).trans
      (mul_le_mul (hQ x hx) (hQ z hz) (norm_nonneg _) hK)
    have hI : ‖f z-f y‖ ≤ K*(K*‖z-y‖) := by
      rw [show f z-f y = (inner ℂ (q s x) (q s z-q s y)).re by
        simp only [f,inner_sub_right,Complex.sub_re]]
      exact (hInner (q s x) (q s z-q s y)).trans
        (mul_le_mul (hQ x hx) (hQL z y hz hy) (norm_nonneg _) hK)
    rw [hF x z,hF x y,← hM]
    change ‖speed z*f z-speed y*f y‖ ≤ _
    rw [show speed z*f z-speed y*f y =
      (speed z-speed y)*f z + speed y*(f z-f y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (D₀*‖z-y‖)*(K*K) + C*(K*(K*‖z-y‖)) :=
        add_le_add (mul_le_mul (hSpI z y hz hy) hV (norm_nonneg _) (by positivity))
          (mul_le_mul (hSp y hy) hI (norm_nonneg _) hC)
      _ = _ := by ring

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)

include G in
/-- The actual reflected A row has an inverse-square compact bound and
decays to every polynomial order away from the diagonal. -/
theorem reflectedLebesgueDensity_local_separated_small_time_bounds
    {v α β w ε : ℝ} (hv : v < α) (hαβ : α ≤ β) (hw : β < w)
    (hJ : Icc v w ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc α β → y.val ∈ Icc α β →
        |p t x.val y.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |y.val-x.val| → ∀ n, |p t x.val y.val| ≤ C n*(t:ℝ)^n) := by

  have hKsub : Icc α β ⊆ Icc v w := Icc_subset_Icc hv.le hw.le
  have hK : Icc α β ⊆ I := hKsub.trans hJ
  obtain ⟨M,hM,hLocal⟩ := F.reflectedLebesgueDensity_local_small_time_value_and_increment
    hlu hNull L hb R hJ
  let η := min (ε/2) ((w-β)/2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hw))
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hηr : β+η ≤ w := by
    have h := min_le_right (ε/2) ((w-β)/2)
    change η ≤ _ at h
    linarith
  obtain ⟨A,hA,hTail⟩ := F.ambientReflectedTimeKernel_displacement_tail_le_pow hlu hNull R G
    L hb hαβ hK (half_pos hε)
  let X := {x : I // x.val ∈ Icc α β}
  let coord (x : X) := x.val.val
  let d (t : ℝ≥0) (x : X) := (Ioo l u).indicator (p t (coord x))
  have hProp (t : ℝ≥0) (ht : 0 < t) (x : X) :=
    F.indicator_reflectedLebesgueDensity_properties hlu hNull L hb R ht (coord x)
  have hLip (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (x : X)
      (y : ℝ) (hy : y ∈ Icc v w) (z : ℝ) (hz : z ∈ Icc v w) :
      |d t x z-d t x y| ≤ (M/(t:ℝ)^2)*|z-y| := by
    simpa only [d,indicator_of_mem (hJ hy),indicator_of_mem (hJ hz),Real.norm_eq_abs] using
      (hLocal t ht ht₁).2 (coord x) (hKsub x.property) y hy z hz
  have hD (n : ℕ) (t : ℝ≥0) (ht : 0 < t) (_ : t ≤ 1) (x : X) :
      (∫ y in {y : ℝ | ε/2 ≤ |y-coord x|}, d t x y) ≤ A n*(t:ℝ)^n := by
    let J := {y : ℝ | ε/2 ≤ |y-coord x|}
    have hJm : MeasurableSet J := measurableSet_le measurable_const (by fun_prop)
    have hPr := hProp t ht x
    have hN : ∀ᵐ y ∂volume.restrict J, 0 ≤ d t x y := ae_of_all _ hPr.2.1
    have hI : IntegrableOn (d t x) J volume := hPr.2.2.1.integrableOn
    have hEq : (κ t (coord x)).real J = ∫ y in J, d t x y := by
      rw [measureReal_def,hPr.2.2.2,withDensity_apply _ hJm,
        ← ofReal_integral_eq_lintegral_ofReal hI hN,ENNReal.toReal_ofReal (integral_nonneg_of_ae hN)]
    rw [← hEq]
    exact hTail x.val x.property n t
  obtain ⟨C,hC,hSmall⟩ := separated_density_le_pow_of_mass coord d (ε := ε/2)
    hv.le hηr hη hηε hM 2 A hA (fun t ht x => (hProp t ht x).2.2.1)
    (fun t ht x => (hProp t ht x).2.1) hLip hD
  refine ⟨M,hM,C,hC,fun t ht ht₁ x y hx hy => ⟨?_,?_⟩⟩
  · simpa only [Real.norm_eq_abs] using (hLocal t ht ht₁).1 x.val (hKsub hx) y.val (hKsub hy)
  · intro hSep n
    have h := hSmall n t ht ht₁ ⟨x,hx⟩ y.val hy (by
      change 2*(ε/2) ≤ |y.val-x.val|
      linarith only [hSep])
    rw [show d t ⟨x,hx⟩ y.val = p t x.val y.val from indicator_of_mem y.property _] at h
    rw [abs_of_nonneg (F.reflectedLebesgueDensity_nonneg hlu hNull L hb R ht x.val y.property)]
    exact h

include R G in
/-- The original reflected rows concentrate at their starting point
when time tends to zero and the interior starts move jointly. -/
theorem ambientReflectedTimeKernel_real_ball_tendsto_one_of_tendsto
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hξ : Tendsto ξ S (𝓝 x)) (hτ : Tendsto τ S (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (κ (τ t) (ξ t).val).real (Metric.ball x.val δ)) S (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lifetime_kernel_real_ball_tendsto_one_of_tendsto G R hξ hτ hδ) tendsto_const_nhds
  · exact Eventually.of_forall fun t => (F.ambientReflectedTimeKernel_compare_interior hlu hNull R G L hb
      (τ t) (ξ t) measurableSet_ball).1
  · refine Eventually.of_forall fun t => ?_
    have hMass := (measure_mono (subset_univ (Metric.ball x.val δ))).trans
      (F.ambientReflectedTimeKernel_mass_le_one hlu hNull L hb (τ t) (ξ t).val)
    exact ENNReal.toReal_mono ENNReal.one_ne_top hMass

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
