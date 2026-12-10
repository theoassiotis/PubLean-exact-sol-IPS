module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityLocalBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensitySeparation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityDerivativeSeparation
import Mathlib.Tactic

/-! Compact small-time bounds for the exact A and C scalar rows. Applying
the A estimate to the dual gives the D estimate. The actual endpoint mass
is handled by the separate full CDF estimates for B. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k
local notation "CEntry" =>
  (fun (t : ℝ≥0) (x y : ℝ) => scalarBlockCEntry a b c k (fun (s z : ℝ) => p (Real.toNNReal s) z y) (t : ℝ) x)

/-- Under (R), the actual A and C rows are uniformly (O(t^{-2})) on
compact interior rectangles and decay at every integer order on each
positive separation. The C entry uses the reciprocal dual speed. -/
theorem actualLifetimeRegularDensity_local_separated_small_time_bounds
    {l v w r ε : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc v w → y.val ∈ Icc v w →
        |p t x.val y.val| ≤ M/(t:ℝ)^2 ∧ |CEntry t x.val y.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |y.val-x.val| → ∀ n,
          |p t x.val y.val| ≤ C n*(t:ℝ)^n ∧ |CEntry t x.val y.val| ≤ C n*(t:ℝ)^n) := by
  let A := (l+v)/2
  let Z := (w+r)/2
  have hlA : l < A := by dsimp [A]; linarith
  have hAv : A < v := by dsimp [A]; linarith
  have hwZ : w < Z := by dsimp [Z]; linarith
  have hZr : Z < r := by dsimp [Z]; linarith
  have hAZ : A < Z := hAv.trans (hvw.trans_lt hwZ)
  have hK : Icc v w ⊆ Icc A Z := Icc_subset_Icc hAv.le hwZ.le
  have hK' : Icc A Z ⊆ Icc l r := Icc_subset_Icc hlA.le hZr.le
  obtain ⟨M,hM,hLocal⟩ := actualLifetimeRegularDensity_local_small_time_bounds
    F R hNull hc hk hlA hAZ hZr hJ
  obtain ⟨D,hD,hDLocal⟩ := actualLifetimeRegularDensity_startDerivs_le_inv_pow
    F R hNull hc hk hlA hAZ.le hZr hJ
  let ρ := min (ε/4) ((Z-w)/2)
  have hρ : 0 < ρ := lt_min (by positivity) (half_pos (sub_pos.mpr hwZ))
  have hρε : ρ ≤ ε/4 := min_le_left _ _
  have hρZ : w+ρ ≤ Z := by
    have h := min_le_right (ε/4) ((Z-w)/2)
    change ρ ≤ (Z-w)/2 at h
    linarith
  have hLip (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (x : I) (hx : x.val ∈ Icc A Z)
      (y : ℝ) (hy : y ∈ Icc l r) (z : ℝ) (hz : z ∈ Icc l r) :
      |p t x.val z-p t x.val y| ≤ (M/(t:ℝ)^2)*|z-y| := by
    simpa only [Real.norm_eq_abs] using
      (hLocal t ht ht₁).2.2 x ⟨y,hJ hy⟩ ⟨z,hJ hz⟩ (hK' hx) hy hz
  obtain ⟨C,hC,hTail⟩ := actualLifetimeRegularDensity_separated_le_pow_of_terminal_lipschitz
    F R hNull hc hk hAZ.le (hK'.trans hJ) hlv.le (hρZ.trans hZr.le) hρ hρε hM 2 hLip
  have hVal (n : ℕ) (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (y : I) (hy : y.val ∈ Icc v w)
      (x : ℝ) (hx : x ∈ Icc A Z) (hSep : ε/2 ≤ |x-y.val|) :
      |p t x y.val| ≤ C n*(t:ℝ)^n := by
    let X : I := ⟨x,hJ (hK' hx)⟩
    have hP : 0 ≤ p t x y.val := (actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 X _
    rw [abs_of_nonneg hP]
    exact hTail n t ht ht₁ X hx y.val hy (by rw [abs_sub_comm]; linarith)
  obtain ⟨E₀,hE₀,hDeriv⟩ := actualLifetimeRegularDensity_startDeriv_separated_le_pow_of_bounds
    F R hNull hc hk (K := Icc v w) (hK'.trans hJ) hAv.le hρZ hρ
    (hρε.trans (by linarith)) hD 3 C hC hVal
    (fun t ht ht₁ y hy x hx => (hDLocal t ht ht₁ x hx y (hK' (hK hy))).2)
  obtain ⟨C₀,hC₀,hCTail⟩ := actualLifetimeRegularDensity_cEntry_separated_le_pow_of_startDeriv
    F R hNull hc hk (ε := ε) (hK.trans (hK'.trans hJ)) E₀ hE₀
    (fun n t ht ht₁ y hy x hx hSep => hDeriv n t ht ht₁ y hy x hx (by linarith))
  have hInv : ContinuousOn (fun x => (mhat x)⁻¹) (Icc v w) :=
    ((R.scaleDensity_continuousOn hc k).mono (hK.trans (hK'.trans hJ))).inv₀
      (fun x _ => (scalarScaleDensity_pos a b c hk x).ne')
  obtain ⟨A₀,hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hInv
  let B₀ := max A₀ 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  refine ⟨M+B₀*D,add_nonneg hM (mul_nonneg hB₀ hD),fun n => C n+C₀ n,
    fun n => add_nonneg (hC n) (hC₀ n),?_⟩
  intro t ht ht₁ x y hx hy
  have hPV : |p t x.val y.val| ≤ M/(t:ℝ)^2 := by
    simpa only [Real.norm_eq_abs] using (hLocal t ht ht₁).1 x y (hK' (hK hx)) (hK' (hK hy))
  have hCV : |CEntry t x.val y.val| ≤ B₀*D/(t:ℝ)^2 := by
    simp only [scalarBlockCEntry,Real.toNNReal_coe,abs_mul,abs_neg]
    rw [mul_div_assoc]
    exact mul_le_mul ((hA₀ _ hx).trans (le_max_left _ _))
      (hDLocal t ht ht₁ x.val (hK hx) y (hK' (hK hy))).1 (abs_nonneg _) hB₀
  refine ⟨hPV.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hB₀ hD))
    (by positivity)), hCV.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hM)
    (by positivity)),?_⟩
  intro hSep n
  have hSep' : ε ≤ |x.val-y.val| := by rwa [abs_sub_comm]
  refine ⟨(hVal n t ht ht₁ y hy _ (hK hx) (by linarith)).trans ?_,
    (hCTail n t ht ht₁ y hy x.val hx hSep').trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hC₀ n)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC n)) (by positivity)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
