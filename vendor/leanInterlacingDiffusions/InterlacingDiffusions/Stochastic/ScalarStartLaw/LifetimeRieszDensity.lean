module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RieszKernelIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimePositiveDensity
import Mathlib.Tactic

/-! Fixed-positive-time Riesz densities of the actual scalar diffusion. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include R in
private theorem speed_absolutelyContinuous_restrictVolume :
    scalarSpeedMeasure a b I c k ≪ volume.restrict I := by
  let ν := scalarSpeedMeasure a b I c k
  have hν : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hR : ν.restrict I = ν := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R))
  change ν ≪ volume.restrict I
  rw [← hR]
  exact hν.restrict I

include hc hk in
private theorem actual_realTimeKernel_absolutelyContinuous_speedMeasure {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    F.realTimeKernel R t x ≪ scalarSpeedMeasure a b I c k := by
  by_cases hx : x ∈ I
  · have hrow : F.realTimeKernel R t x = F.kernel R (⟨x,hx⟩,t) :=
      F.realStartKernel_apply_of_mem R (x,t) hx
    rw [hrow]
    exact F.kernel_absolutelyContinuous_speedMeasure R hc hk ⟨x,hx⟩ ht
  · change F.realStartKernel R (x,t) ≪ _
    rw [F.realStartKernel_apply_of_notMem R (x,t) hx]
    exact Measure.AbsolutelyContinuous.zero _

include hNull hc hk in
/-- The actual positive-time killed row, at every interior start, is the
half-time Riesz density against speed measure. The density is strictly
positive at every interior pair. -/
theorem actual_lifetime_halfTimeRieszDensity {t : ℝ≥0} (ht : 0 < t)
    (q : ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : ∀ x ∈ I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
      inner ℂ (q x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        ((F.realTimeKernel R (t/2) x).real A : ℂ)) :
    let ν := scalarSpeedMeasure a b I c k
    let p := halfTimeRieszDensity ν q
    (∀ x : I, Integrable (p x.val) ν ∧
      F.kernel R (x,t) = ν.withDensity (fun y => ENNReal.ofReal (p x.val y))) ∧
    ∀ x y : I, 0 < p x.val y.val := by
  let ν := scalarSpeedMeasure a b I c k
  let s := t/2
  let κ := F.realTimeKernel R s
  have hs : 0 < s := div_pos ht (by norm_num)
  have hκ (z : ℝ) : κ z univ ≤ 1 := F.realStartKernel_mass_le_one R (z,s)
  have hI : ∀ᵐ z ∂ν, z ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  have hnull (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  have hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ :=
    F.speedPairMeasure_swap R hnull hc hk s
  have hAC : ∀ z, κ z ≪ ν :=
    actual_realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk hs
  have hRow (z : I) (r : ℝ≥0) : F.realTimeKernel R r z.val = F.kernel R (z,r) :=
    F.realStartKernel_apply_of_mem R (z.val,r) z.property
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have hm := kernel_comp_eq_withDensity_halfTimeRieszDensity ν κ hκ hrev hI hAC q hq x.val x.property
    have hC : κ ∘ₖ κ = F.realTimeKernel R t := by
      rw [← actual_realTimeKernel_add F R hnull s s, add_halves t]
    rw [hC, hRow] at hm
    exact hm
  · have hRx : ν ≪ κ x.val := by
      rw [show κ x.val = F.kernel R (x,s) from hRow x s]
      exact (speed_absolutelyContinuous_restrictVolume (c := c) (k := k) R).trans
        (F.volume_restrict_absolutelyContinuous_kernel R hNull hc x hs)
    have hY : κ y.val ≠ 0 := by
      rw [show κ y.val = F.kernel R (y,s) from hRow y s]
      have hp := F.kernel_pos_of_isOpen R hnull y hs R.isOpen
        (show (I ∩ I).Nonempty from ⟨y.val,y.property,y.property⟩)
      intro he
      rw [he] at hp
      simp at hp
    exact halfTimeRieszDensity_pos ν κ hAC q hq x.property y.property hRx hY

/-- The weight converting speed-normalized rows to Lebesgue rows is at the
terminal coordinate and vanishes outside the interval. -/
def lifetimeHalfTimeLebesgueDensity
    (q : ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k)) (x y : ℝ) : ℝ :=
  scalarSpeedWeight a b I c k y *
    halfTimeRieszDensity (scalarSpeedMeasure a b I c k) q x y

include hNull hc hk in
/-- Every actual killed row has the weighted half-time Riesz formula as a
Lebesgue density. Positivity and the pointwise speed-symmetry identity use
the precise weights of arXiv:1607.07182v3, equation (5). -/
theorem actual_lifetime_halfTimeLebesgueDensity {t : ℝ≥0} (ht : 0 < t)
    (q : ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : ∀ x ∈ I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
      inner ℂ (q x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        ((F.realTimeKernel R (t/2) x).real A : ℂ)) :
    let d := lifetimeHalfTimeLebesgueDensity q
    (∀ x : I, Integrable (d x.val) volume ∧
      F.kernel R (x,t) = volume.withDensity (fun y => ENNReal.ofReal (d x.val y))) ∧
    (∀ (x : I) (y : ℝ), 0 ≤ d x.val y) ∧
    (∀ x y : I, 0 < d x.val y.val) ∧
    ∀ x y : I, scalarSpeedDensity a b c k x.val * d x.val y.val =
      scalarSpeedDensity a b c k y.val * d y.val x.val := by
  let ν := scalarSpeedMeasure a b I c k
  let p := halfTimeRieszDensity ν q
  let w := scalarSpeedWeight a b I c k
  have hw := scalarSpeedWeight_measurable R hc hk
  have hw₀ := scalarSpeedWeight_nonneg (c := c) R hk
  have hwENN := hw.ennreal_ofReal
  have hwTop {A : Set ℝ} : ∀ᵐ z ∂(volume : Measure ℝ).restrict A, ENNReal.ofReal (w z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  obtain ⟨hLaw,hPos⟩ := actual_lifetime_halfTimeRieszDensity F R hNull hc hk ht q hq
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨hp,he⟩ := hLaw x
    constructor
    · have hi := (integrable_withDensity_iff_integrable_smul' hwENN
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hp
      change Integrable (fun z => w z * p x.val z) volume
      simpa only [w, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ _)] using hi
    · rw [he]
      change (volume.withDensity (fun z => ENNReal.ofReal (w z))).withDensity
        (fun z => ENNReal.ofReal (p x.val z)) = _
      ext1 A hA
      rw [withDensity_apply _ hA,
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hwENN _ hA hwTop,
        withDensity_apply _ hA]
      apply lintegral_congr
      intro z
      exact (ENNReal.ofReal_mul (hw₀ z)).symm
  · by_cases hy : y ∈ I
    · exact mul_nonneg (hw₀ y) (hPos x ⟨y,hy⟩).le
    · simp [lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight, indicator_of_notMem hy]
  · unfold lifetimeHalfTimeLebesgueDensity
    rw [scalarSpeedWeight, indicator_of_mem y.property]
    exact mul_pos (R.speedDensity_pos hk y.property) (hPos x y)
  · unfold lifetimeHalfTimeLebesgueDensity
    simp only [scalarSpeedWeight, indicator_of_mem x.property, indicator_of_mem y.property]
    rw [halfTimeRieszDensity_symm ν q y.val x.val]
    ring

include R hc hk in
/-- Joint continuity of the half-time representatives gives the joint
interior continuity of the actual Lebesgue density formula, including time. -/
theorem lifetimeHalfTimeLebesgueDensity_continuous
    (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : Continuous (fun p : {t : ℝ≥0 // 0 < t} × I => q p.1.val p.2.val)) :
    Continuous (fun p : (I × {t : ℝ≥0 // 0 < t}) × I =>
      lifetimeHalfTimeLebesgueDensity (q (p.1.2.val/2)) p.1.1.val p.2.val) := by
  let T := {t : ℝ≥0 // 0 < t}
  let h (t : T) : T := ⟨t.val/2, div_pos t.property (by norm_num)⟩
  have hh : Continuous h := (continuous_subtype_val.div_const (2 : ℝ≥0)).subtype_mk _
  have hLeft : Continuous (fun p : (I × T) × I => q (p.1.2.val/2) p.1.1.val) :=
    hq.comp ((hh.comp continuous_fst.snd).prodMk continuous_fst.fst)
  have hRight : Continuous (fun p : (I × T) × I => q (p.1.2.val/2) p.2.val) :=
    hq.comp ((hh.comp continuous_fst.snd).prodMk continuous_snd)
  have hw : Continuous (fun y : I => scalarSpeedDensity a b c k y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (R.speedDensity_continuousOn hc hk)
  have he (p : (I × T) × I) :
      lifetimeHalfTimeLebesgueDensity (q (p.1.2.val/2)) p.1.1.val p.2.val =
        scalarSpeedDensity a b c k p.2.val *
          (inner ℂ (q (p.1.2.val/2) p.1.1.val) (q (p.1.2.val/2) p.2.val)).re := by
    simp only [lifetimeHalfTimeLebesgueDensity, halfTimeRieszDensity,
      scalarSpeedWeight, indicator_of_mem p.2.property]
  simp_rw [he]
  exact (hw.comp continuous_snd).mul (Complex.continuous_re.comp (hLeft.inner hRight))

include R hc hk in
/-- The density formula is jointly Borel with the terminal coordinate on
the full real line, with its weighted values zero off the source interval. -/
theorem lifetimeHalfTimeLebesgueDensity_measurable
    (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : Continuous (fun p : {t : ℝ≥0 // 0 < t} × I => q p.1.val p.2.val)) :
    Measurable (fun p : (I × {t : ℝ≥0 // 0 < t}) × ℝ =>
      lifetimeHalfTimeLebesgueDensity (q (p.1.2.val/2)) p.1.1.val p.2) := by
  let T := {t : ℝ≥0 // 0 < t}
  let J : Set ((I × T) × ℝ) := {p | p.2 ∈ I}
  have hJ : MeasurableSet J := measurable_snd R.isOpen.measurableSet
  apply measurable_of_restrict_of_restrict_compl hJ
  · have hLift : Measurable (fun p : J => (p.val.1, (⟨p.val.2,p.property⟩ : I))) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe))
    exact (lifetimeHalfTimeLebesgueDensity_continuous R hc hk q hq).measurable.comp hLift
  · have he : Jᶜ.domRestrict (fun p : (I × T) × ℝ =>
        lifetimeHalfTimeLebesgueDensity (q (p.1.2.val/2)) p.1.1.val p.2) = fun _ => 0 := by
      funext p
      have hp : p.val.2 ∉ I := p.property
      simp [lifetimeHalfTimeLebesgueDensity, Set.domRestrict, scalarSpeedWeight, indicator_of_notMem hp]
    rw [he]
    exact measurable_const

include hnull hc hk in
/-- The Riesz row at a later time is the earlier row acted on by the
self-adjoint operator for the additional time. -/
theorem actual_lifetime_rieszRows_add
    (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : ∀ {r : ℝ≥0}, 0 < r → ∀ x ∈ I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
      inner ℂ (q r x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        ((F.realTimeKernel R r x).real A : ℂ))
    {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) (x : I) :
    q (r+s) x.val = actualLifetimeL2Operator F R hnull hc hk s (q r x.val) := by
  let S := actualLifetimeL2Operator F R hnull hc hk
  have hrs : 0 < r+s := hr.trans_le (le_add_of_nonneg_right (by positivity : 0 ≤ s))
  have hACr : F.realTimeKernel R r x.val ≪ scalarSpeedMeasure a b I c k :=
    actual_realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk hr x.val
  have hACrs : F.realTimeKernel R (r+s) x.val ≪ scalarSpeedMeasure a b I c k :=
    actual_realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk hrs x.val
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualLifetimeL2Operator_selfAdjoint F R hnull hc hk s)
  have hC := actual_realTimeKernel_add F R hnull r s
  apply ext_inner_right (𝕜 := ℂ)
  intro f
  obtain ⟨hf,he⟩ := rieszEvaluation_integral hACrs (q (r+s) x.val) f (hq hrs x.val x.property)
  have hF : (fun y => S s f y) =ᵐ[scalarSpeedMeasure a b I c k]
      fun y => ∫ w, f w ∂F.realTimeKernel R s y :=
    actualLifetimeL2Operator_apply_ae F R hnull hc hk s f
  calc
    inner ℂ (q (r+s) x.val) f = ∫ y, f y ∂F.realTimeKernel R (r+s) x.val := he
    _ = ∫ y, (∫ w, f w ∂F.realTimeKernel R s y) ∂F.realTimeKernel R r x.val := by
      rw [hC] at hf ⊢
      exact Kernel.integral_comp hf
    _ = ∫ y, S s f y ∂F.realTimeKernel R r x.val :=
      integral_congr_ae (hACr.ae_le hF.symm)
    _ = inner ℂ (q r x.val) (S s f) :=
      (rieszEvaluation_integral hACr (q r x.val) (S s f) (hq hr x.val x.property)).2.symm
    _ = inner ℂ (S s (q r x.val)) f := (hSym _ _).symm

include hnull hc hk in
/-- Factor the density at a variable time through two fixed positive-time
Riesz rows. Only the middle operator varies in time. -/
theorem lifetimeHalfTimeLebesgueDensity_eq_anchor
    (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hq : ∀ {r : ℝ≥0}, 0 < r → ∀ x ∈ I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
      inner ℂ (q r x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        ((F.realTimeKernel R r x).real A : ℂ))
    {r : ℝ≥0} (hr : 0 < r) {t : ℝ≥0} (hrt : r ≤ t/2) (x y : I) :
    lifetimeHalfTimeLebesgueDensity (q (t/2)) x.val y.val =
      scalarSpeedDensity a b c k y.val *
        (inner ℂ (q r x.val)
          (actualLifetimeL2Operator F R hnull hc hk (t-2*r) (q r y.val))).re := by
  let s : ℝ≥0 := t/2-r
  let S := actualLifetimeL2Operator F R hnull hc hk
  have hs : r+s = t/2 := add_tsub_cancel_of_le hrt
  have hst : s+s = t-2*r := by
    symm
    apply tsub_eq_of_eq_add
    calc t = (t/2)+(t/2) := (add_halves t).symm
         _ = (s+s)+2*r := by rw [← hs, two_mul]; ac_rfl
  have hRow (z : I) : q (t/2) z.val = S s (q r z.val) := by
    rw [← hs]
    exact actual_lifetime_rieszRows_add F R hnull hc hk q hq hr s z
  have hSym : (S s).toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualLifetimeL2Operator_selfAdjoint F R hnull hc hk s)
  have hS : S (t-2*r) = S s * S s := hst ▸ actualLifetimeL2Operator_add F R hnull hc hk s s
  have hInner : inner ℂ (q (t/2) x.val) (q (t/2) y.val) =
    inner ℂ (q r x.val) (S (t-2*r) (q r y.val)) := by
    rw [hRow x, hRow y, hS]
    exact hSym _ _
  simp only [lifetimeHalfTimeLebesgueDensity, halfTimeRieszDensity,
    scalarSpeedWeight, indicator_of_mem y.property, hInner, S]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
