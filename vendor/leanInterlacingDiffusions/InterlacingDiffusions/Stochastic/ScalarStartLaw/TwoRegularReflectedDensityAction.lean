module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity

/-! An earlier positive-time reflected density is a bounded continuous
semigroup test. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "speed" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "q" => F.reflectedRieszRow hlu hNull Lb hb R
local notation "d" => F.reflectedRelativeDensity hlu hNull Lb hb R

/-- The physical kernel projection preserves the actual positive Riesz row. -/
theorem reflectedRieszRow_projIcc (t : ℝ≥0) (x : ℝ) :
    q t (projIcc l u hlu.le x) = q t x := by
  by_cases ht : 0 < t
  · apply ext_inner_right (𝕜 := ℂ)
    intro f
    rw [F.reflectedRieszRow_eval hlu hNull Lb hb R ht,
      F.reflectedRieszRow_eval hlu hNull Lb hb R ht,
      F.ambientReflectedTimeKernel_projIcc hlu hNull Lb hb t x]
  · simp only [reflectedRieszRow, dite_eq_right ht]

theorem reflectedRelativeDensity_continuous_start {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    Continuous (fun x => d t x y) := by
  have hs : 0 < t/2 := div_pos ht (by norm_num)
  have h : Continuous (fun x => inner ℂ (q (t/2) x) (q (t/2) y)) :=
    (F.reflectedRieszRow_continuous hlu hNull Lb hb R hs).inner continuous_const
  exact Complex.continuous_re.comp h

/-- An earlier density row, continuously extended by projection, is a
bounded continuous terminal test for the actual scalar action. -/
def reflectedRelativeDensityTest {t : ℝ≥0} (ht : 0 < t) (y : ℝ) : ℝ →ᵇ ℝ := by
  have hc := F.reflectedRelativeDensity_continuous_start hlu hNull Lb hb R ht y
  have hBound : ∃ C, ∀ x ∈ Icc l u, ‖d t x y‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  let C := hBound.choose
  have hC := hBound.choose_spec
  have hAll (x : ℝ) : ‖d t x y‖ ≤ C := by
    have he : d t (projIcc l u hlu.le x) y = d t x y := by
      unfold reflectedRelativeDensity halfTimeRieszDensity
      rw [F.reflectedRieszRow_projIcc hlu hNull Lb hb R]
    exact he ▸ hC (projIcc l u hlu.le x) (projIcc l u hlu.le x).property
  exact BoundedContinuousFunction.mkOfBound ⟨_,hc⟩ (C+C) fun x z =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hAll x) (hAll z))

@[simp] theorem reflectedRelativeDensityTest_apply {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    F.reflectedRelativeDensityTest hlu hNull Lb hb R ht y x = d t x y := rfl

theorem reflectedRieszRow_ae_eq_reflectedRelativeDensity {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    (fun x => q t y x) =ᵐ[speed] fun x => (d t x y : ℂ) := by
  have hCont : Continuous (fun x => d t y x) :=
    (F.reflectedRelativeDensity_continuous_start hlu hNull Lb hb R ht y).congr
      (fun x => F.reflectedRelativeDensity_symm hlu hNull Lb hb R t x y)
  have hrn := Measure.rnDeriv_withDensity speed hCont.measurable.ennreal_ofReal
  rw [← F.ambientReflectedTimeKernel_eq_reflectedRelativeDensity hlu hNull Lb hb R ht y] at hrn
  filter_upwards [F.reflectedRieszRow_real_ae hlu hNull Lb hb R ht y, hrn] with x h₁ h₂
  rw [h₁, h₂, ENNReal.toReal_ofReal (F.reflectedRelativeDensity_nonneg hlu hNull Lb hb R ht y x),
    F.reflectedRelativeDensity_symm hlu hNull Lb hb R t y x]

/-- Both factors may use different positive times with the same sum. -/
theorem reflectedRelativeDensity_add_eq_pair {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (x y : ℝ) :
    d (s+r) x y = (inner ℂ (q s x) (q r y)).re := by
  let T := min s r
  have hT : 0 < T := lt_min hs hr
  have hTS : T ≤ s := min_le_left _ _
  have hTR : T ≤ r := min_le_right _ _
  have hS : T + (s-T) = s := add_tsub_cancel_of_le hTS
  have hR : T + (r-T) = r := add_tsub_cancel_of_le hTR
  have hAdd : (s-T)+(r-T)+(T+T) = s+r := by
    rw [show (s-T)+(r-T)+(T+T) = (T+(s-T))+(T+(r-T)) by ac_rfl, hS, hR]
  have hEnc : T ≤ (s+r)/2 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div, NNReal.coe_add]
    have h₁ : (T : ℝ) ≤ s := hTS
    have h₂ : (T : ℝ) ≤ r := hTR
    norm_num only [NNReal.coe_ofNat]
    linarith only [h₁,h₂]
  have hSum : s+r-(T+T) = (s-T)+(r-T) := by rw [← hAdd, add_tsub_cancel_right]
  have hSym := (F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb (s-T)).isSymmetric
  have hEq : inner ℂ (S (s-T) (q T x)) (S (r-T) (q T y)) =
      inner ℂ (q T x) (S (s-T) (S (r-T) (q T y))) := hSym _ _
  have hx : S (s-T) (q T x) = q s x := by
    rw [← F.reflectedRieszRow_add hlu hNull Lb hb R hT, hS]
  have hy : S (r-T) (q T y) = q r y := by
    rw [← F.reflectedRieszRow_add hlu hNull Lb hb R hT, hR]
  rw [F.reflectedRelativeDensity_eq_fixed_split hlu hNull Lb hb R hT hEnc x y, hSum,
    F.reflectedL2Operator_add hlu hNull Lb hb, mul_apply_eq_comp, ← hEq, hx, hy]

/-- The actual reflected density evolves by the actual reflected scalar action. -/
theorem reflectedAction_relativeDensityTest_add {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (x y : ℝ) :
    F.reflectedAction hlu (F.reflectedRelativeDensityTest hlu hNull Lb hb R hr y) s x =
      d (s+r) x y := by
  rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb,
    F.reflectedRelativeDensity_add_eq_pair hlu hNull Lb hb R hr hs,
    F.reflectedRieszRow_eval hlu hNull Lb hb R hs]
  have hAC := F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R hs x
  rw [integral_congr_ae
      (hAC.ae_le (F.reflectedRieszRow_ae_eq_reflectedRelativeDensity hlu hNull Lb hb R hr y)),
    integral_complex_ofReal, Complex.ofReal_re]
  simp only [reflectedRelativeDensityTest_apply]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
