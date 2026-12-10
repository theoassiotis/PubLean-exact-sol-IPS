module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Polynomial separation estimates for a density and its first derivative
from the separated mass estimate and polynomial local spatial bounds. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal Interval

namespace InterlacingDiffusions.Analysis

private theorem value_le_intervalAverage_add_of_nearby_lower {f : ℝ → ℝ}
    {y s b : ℝ} (hs : 0 < s)
    (hi : IntervalIntegrable f volume y (y+s))
    (hNear : ∀ z ∈ Icc y (y+s), f y ≤ f z+b) :
    f y ≤ (∫ z in Ioc y (y+s), f z)/s+b := by
  have hab : y ≤ y+s := le_add_of_nonneg_right hs.le
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hi.add intervalIntegrable_const) hNear
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_of_le hab] at h
  have h' : (f y-b)*s ≤ ∫ z in Ioc y (y+s), f z := by linarith only [h]
  have h'' := (le_div_iff₀ hs).mpr h'
  linarith only [h'']

private theorem rightInterval_separated_subset {x y s ε : ℝ}
    (hSep : 2*ε ≤ |y-x|) (hs : s ≤ ε) :
    Icc y (y+s) ⊆ {z : ℝ | ε ≤ |z-x|} := by
  intro z hz
  change ε ≤ |z-x|
  have hNear : |y-z| ≤ s := by rw [abs_of_nonpos (sub_nonpos.mpr hz.1)]; linarith [hz.2]
  linarith only [abs_sub_le y z x,hNear,hs,hSep]

/-- A kernel density with a polynomial Lipschitz bound on a larger terminal
interval and separated mass decaying at all integer powers has pointwise
density values of all integer orders away from the diagonal. -/
theorem separated_density_le_pow_of_mass
    {X : Type*} (ξ : X → ℝ) (p : ℝ≥0 → X → ℝ → ℝ)
    {L v w U ε ρ B : ℝ} (hLv : L ≤ v) (hwU : w+ρ ≤ U)
    (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hB : 0 ≤ B)
    (d : ℕ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hInt : ∀ t > 0, ∀ x, Integrable (p t x) volume)
    (hPos : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hLip : ∀ t > 0, t ≤ 1 → ∀ x, ∀ y ∈ Icc L U, ∀ z ∈ Icc L U,
      |p t x z-p t x y| ≤ (B/(t:ℝ)^d)*|z-y|)
    (hTail : ∀ j, ∀ t > 0, t ≤ 1 → ∀ x,
      (∫ z in {z : ℝ | ε ≤ |z-ξ x|}, p t x z) ≤ C j*(t:ℝ)^j) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ j, ∀ t > 0, t ≤ 1 → ∀ x, ∀ y ∈ Icc v w,
      2*ε ≤ |y-ξ x| → p t x y ≤ M j*(t:ℝ)^j := by
  let k (j : ℕ) := j+d+1
  refine ⟨fun j => C (j+k j)/ρ+B*ρ,fun j => add_nonneg (div_nonneg (hC _) hρ.le) (mul_nonneg hB hρ.le),?_⟩
  intro j t ht ht1 x y hy hSep
  let T : ℝ := t
  let s := ρ*T^(k j)
  have hT : 0 < T := NNReal.coe_pos.mpr ht
  have hT1 : T ≤ 1 := by exact_mod_cast ht1
  have hs : 0 < s := mul_pos hρ (pow_pos hT _)
  have hsr : s ≤ ρ := mul_le_of_le_one_right hρ.le (pow_le_one₀ hT.le hT1)
  let f := p t x
  have hLocal : Icc y (y+s) ⊆ Icc L U := by
    intro z hz
    exact ⟨hLv.trans (hy.1.trans hz.1),hz.2.trans (by linarith [hy.2])⟩
  have hNear (z : ℝ) (hz : z ∈ Icc y (y+s)) : f y ≤ f z+(B/T^d)*s := by
    have hBound : 0 ≤ B/T^d := by positivity
    have hy' : y ∈ Icc L U := hLocal ⟨le_rfl,le_add_of_nonneg_right hs.le⟩
    have hz' : z ∈ Icc L U := hLocal hz
    have hL := hLip t ht ht1 x y hy' z hz'
    have hzDist : |z-y| ≤ s := by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
    have h := hL.trans (mul_le_mul_of_nonneg_left hzDist hBound)
    linarith only [(abs_le.mp h).1]
  have hA := value_le_intervalAverage_add_of_nearby_lower hs
    (hInt t ht x).intervalIntegrable hNear
  have hSub : Ioc y (y+s) ⊆ {z : ℝ | ε ≤ |z-ξ x|} :=
    Ioc_subset_Icc_self.trans (rightInterval_separated_subset hSep (hsr.trans hρε))
  have hMass : (∫ z in Ioc y (y+s), f z) ≤ C (j+k j)*T^(j+k j) := by
    have hMono := setIntegral_mono_set (hInt t ht x).integrableOn
      (ae_of_all _ (hPos t ht x)) hSub.eventuallySubset
    exact hMono.trans (hTail (j+k j) t ht ht1 x)
  have hRate₁ : C (j+k j)*T^(j+k j)/s = (C (j+k j)/ρ)*T^j := by
    dsimp only [s]
    rw [pow_add]
    field_simp [hρ.ne',hT.ne']
  have hRate₂ : (B/T^d)*s = B*ρ*T^(j+1) := by
    dsimp only [s]
    have hk : k j = d+(j+1) := by dsimp [k]; omega
    rw [hk,pow_add]
    field_simp [hT.ne']
  have hPow : T^(j+1) ≤ T^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hT.le _) hT1
  calc
    p t x y ≤ (∫ z in Ioc y (y+s), f z)/s+(B/T^d)*s := hA
    _ ≤ C (j+k j)*T^(j+k j)/s+(B/T^d)*s :=
      add_le_add_left (div_le_div_of_nonneg_right hMass hs.le) _
    _ ≤ ((C (j+k j)/ρ)+B*ρ)*T^j := by
      rw [hRate₁,hRate₂,add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hPow (mul_nonneg hB hρ.le)) _

private theorem abs_deriv_le_endpoint_norm_add {f : ℝ → ℝ}
    {y s b : ℝ} (hs : 0 < s)
    (hCont : ContinuousOn f (Icc y (y+s)))
    (hDiff : DifferentiableOn ℝ f (Ioo y (y+s)))
    (hNear : ∀ z ∈ Ioo y (y+s), |deriv f y-deriv f z| ≤ b) :
    |deriv f y| ≤ (|f (y+s)|+|f y|)/s+b := by
  have hab : y < y+s := lt_add_of_pos_right y hs
  obtain ⟨z,hz,hDer⟩ := exists_deriv_eq_slope f hab hCont hDiff
  have hA : |deriv f z| ≤ (|f (y+s)|+|f y|)/s := by
    rw [hDer,add_sub_cancel_left,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (abs_sub _ _) hs.le
  calc
    |deriv f y| ≤ |deriv f z|+|deriv f y-deriv f z| := by
      simpa only [sub_zero,add_comm] using abs_sub_le (deriv f y) (deriv f z) (0 : ℝ)
    _ ≤ (|f (y+s)|+|f y|)/s+b := add_le_add hA (hNear z hz)

/-- Under a polynomial Lipschitz bound for the first spatial derivative
on a containing interval, arbitrary-order separated bounds for the
function imply arbitrary-order separated bounds for its derivative. -/
theorem separated_deriv_le_pow_of_values
    {X : Type*} (ξ : X → ℝ) (p : ℝ≥0 → X → ℝ → ℝ)
    {L v w U ε ρ B : ℝ} (hLv : L ≤ v) (hwU : w+ρ ≤ U)
    (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hB : 0 ≤ B)
    (d : ℕ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hCont : ∀ t > 0, t ≤ 1 → ∀ x, ContinuousOn (p t x) (Icc L U))
    (hDiff : ∀ t > 0, t ≤ 1 → ∀ x, DifferentiableOn ℝ (p t x) (Icc L U))
    (hLip : ∀ t > 0, t ≤ 1 → ∀ x, ∀ y ∈ Icc L U, ∀ z ∈ Icc L U,
      |deriv (p t x) z-deriv (p t x) y| ≤ (B/(t:ℝ)^d)*|z-y|)
    (hDecay : ∀ j, ∀ t > 0, t ≤ 1 → ∀ x, ∀ y ∈ Icc L U,
      ε ≤ |y-ξ x| → |p t x y| ≤ C j*(t:ℝ)^j) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ j, ∀ t > 0, t ≤ 1 → ∀ x, ∀ y ∈ Icc v w,
      2*ε ≤ |y-ξ x| → |deriv (p t x) y| ≤ M j*(t:ℝ)^j := by
  let k (j : ℕ) := j+d+1
  refine ⟨fun j => 2*C (j+k j)/ρ+B*ρ,fun j => add_nonneg (div_nonneg (mul_nonneg (by norm_num) (hC _)) hρ.le) (mul_nonneg hB hρ.le),?_⟩
  intro j t ht ht1 x y hy hSep
  let T : ℝ := t
  let s := ρ*T^(k j)
  have hT : 0 < T := NNReal.coe_pos.mpr ht
  have hT1 : T ≤ 1 := by exact_mod_cast ht1
  have hs : 0 < s := mul_pos hρ (pow_pos hT _)
  have hsr : s ≤ ρ := mul_le_of_le_one_right hρ.le (pow_le_one₀ hT.le hT1)
  let f := p t x
  have hLocal : Icc y (y+s) ⊆ Icc L U := by
    intro z hz
    exact ⟨hLv.trans (hy.1.trans hz.1),hz.2.trans (by linarith [hy.2])⟩
  have hy₀ : y ∈ Icc y (y+s) := ⟨le_rfl,le_add_of_nonneg_right hs.le⟩
  have hy₁ : y+s ∈ Icc y (y+s) := ⟨hy₀.2,le_rfl⟩
  have hNear (z : ℝ) (hz : z ∈ Ioo y (y+s)) : |deriv f y-deriv f z| ≤ (B/T^d)*s := by
    have hz' := Ioo_subset_Icc_self hz
    have hBound : 0 ≤ B/T^d := by positivity
    have hzDist : |z-y| ≤ s := by rw [abs_of_nonneg (sub_nonneg.mpr hz'.1)]; linarith [hz'.2]
    rw [abs_sub_comm]
    exact (hLip t ht ht1 x y (hLocal hy₀) z (hLocal hz')).trans
      (mul_le_mul_of_nonneg_left hzDist hBound)
  have hEst := abs_deriv_le_endpoint_norm_add hs ((hCont t ht ht1 x).mono hLocal)
    ((hDiff t ht ht1 x).mono (Ioo_subset_Icc_self.trans hLocal)) hNear
  have hSub := rightInterval_separated_subset hSep (hsr.trans hρε)
  have hVal : |f (y+s)|+|f y| ≤ 2*C (j+k j)*T^(j+k j) := by
    have h₁ := hDecay (j+k j) t ht ht1 x (y+s) (hLocal hy₁) (hSub hy₁)
    have h₂ := hDecay (j+k j) t ht ht1 x y (hLocal hy₀) (hSub hy₀)
    linarith only [h₁,h₂]
  have hRate₁ : 2*C (j+k j)*T^(j+k j)/s = (2*C (j+k j)/ρ)*T^j := by
    dsimp only [s]
    rw [pow_add]
    field_simp [hρ.ne',hT.ne']
  have hRate₂ : (B/T^d)*s = B*ρ*T^(j+1) := by
    dsimp only [s]
    have hk : k j = d+(j+1) := by dsimp [k]; omega
    rw [hk,pow_add]
    field_simp [hT.ne']
  have hPow : T^(j+1) ≤ T^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hT.le _) hT1
  calc
    |deriv f y| ≤ (|f (y+s)|+|f y|)/s+(B/T^d)*s := hEst
    _ ≤ 2*C (j+k j)*T^(j+k j)/s+(B/T^d)*s :=
      add_le_add_left (div_le_div_of_nonneg_right hVal hs.le) _
    _ ≤ ((2*C (j+k j)/ρ)+B*ρ)*T^j := by
      rw [hRate₁,hRate₂,add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hPow (mul_nonneg hB hρ.le)) _

end InterlacingDiffusions.Analysis
