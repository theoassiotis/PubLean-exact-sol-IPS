import ExactSolIPS.Statements
import InterlacingDiffusions.Analysis.ScalarLampertiInverse
import RepulsiveLampertiCorrectionConsumer
import RepulsivePathwiseComparisonConsumer

/-! The repulsive drift in (25) in unit-noise coordinates. On any compact
interior chart the singular part is precisely the reciprocal-gap drift.
The remaining drift satisfies the one-sided energy bound across ties. -/

open Set InterlacingDiffusions
open scoped NNReal Topology

noncomputable section
namespace ExactSolIPS

/-- Drift obtained by applying the scalar Lamperti test to (25). The
arguments of the coefficients remain the original particle positions. -/
def lampertiRepulsiveDrift {N : ℕ} (C : Coefficients) (c : ℝ)
    (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  let φ := scalarLampertiPrimitive C.a c
  C.a (z i) * deriv (deriv φ) (z i) + deriv φ (z i) * repulsiveDrift C i z

private def lampertiPairCorrection (a : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(Real.sqrt (2*a p.1)*lampertiAverageCurvature (scalarLampertiPrimitive a c) p.1 p.2) /
    lampertiAverageSlope (scalarLampertiPrimitive a c) p.1 p.2

/-- Regular remainder of the transformed drift, including at collisions. -/
def lampertiRepulsiveCorrection {N : ℕ} (C : Coefficients) (c : ℝ)
    (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  scalarDiffusionGenerator C.a C.b (scalarLampertiPrimitive C.a c) (z i) +
    ∑ j ∈ Finset.univ.erase i, lampertiPairCorrection C.a c (z i,z j)

variable {I : Set ℝ} {C : Coefficients} {c l u : ℝ}

/-- Equation (25) has a reciprocal-gap term of coefficient one after the
unit-noise change of variables. -/
theorem lampertiRepulsiveDrift_eq_gap_add_correction {N : ℕ}
    (R : ScalarDiffusionRegularOn C.a C.b I) (hc : c ∈ I) (hChart : Icc l u ⊆ I)
    {z : Fin N → ℝ} (hz : StrictMono z) (hInside : ∀ i, z i ∈ Icc l u) (i : Fin N) :
    lampertiRepulsiveDrift C c i z =
      reciprocalGapDrift (fun j => scalarLampertiPrimitive C.a c (z j)) i +
        lampertiRepulsiveCorrection C c i z := by
  let φ := scalarLampertiPrimitive C.a c
  let S := Finset.univ.erase i
  have hσ (x : ℝ) (hx : x ∈ I) : deriv φ x * (2*C.a x) = Real.sqrt (2*C.a x) := by
    have hNormalize := R.lampertiPrimitive_normalizes_noise hc hx
    change deriv φ x * Real.sqrt (2*C.a x) = 1 at hNormalize
    calc
      deriv φ x * (2*C.a x) = deriv φ x * (Real.sqrt (2*C.a x) * Real.sqrt (2*C.a x)) := by
        rw [← pow_two,Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ hx).le)]
      _ = _ := by rw [← mul_assoc,hNormalize,one_mul]
  have hGap : (∑ j ∈ S, (φ (z i)-φ (z j))⁻¹) =
      reciprocalGapDrift (fun j => φ (z j)) i := by
    unfold reciprocalGapDrift
    exact Finset.sum_erase _ (by simp)
  have hPair (j : Fin N) (hj : j ∈ S) :
      Real.sqrt (2*C.a (z i)) * (1/(z i-z j)) =
        (φ (z i)-φ (z j))⁻¹ + lampertiPairCorrection C.a c (z i,z j) := by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hneq := hz.injective.ne hji.symm
    simpa only [lampertiPairCorrection,one_div,← div_eq_mul_inv,neg_div,sub_eq_add_neg]
      using (lampertiPairForce_eq_reciprocal_add_correction R hc hChart
        (hInside i) (hInside j)).2 hneq
  change C.a (z i)*deriv (deriv φ) (z i) +
     deriv φ (z i)*(C.b (z i)+2*C.a (z i)*∑ j ∈ S, 1/(z i-z j)) = _
  rw [mul_add,← mul_assoc,hσ _ (hChart (hInside i)),Finset.mul_sum]
  have hSum := Finset.sum_congr (s₁ := S) rfl hPair
  rw [Finset.sum_add_distrib,hGap] at hSum
  rw [hSum]
  unfold lampertiRepulsiveCorrection scalarDiffusionGenerator
  change _ = _ + (C.a (z i)*deriv (deriv φ) (z i) + C.b (z i)*deriv φ (z i) +
    ∑ j ∈ S, lampertiPairCorrection C.a c (z i,z j))
  ring

/-- The smooth part of the exact transformed drift is one-sided Lipschitz
on an arbitrary compact physical chart. The energy uses Lamperti
coordinates on both rows. -/
theorem exists_lampertiRepulsiveCorrection_energy_bound {N : ℕ}
    (R : ScalarDiffusionRegularOn C.a C.b I) (hc : c ∈ I)
    (hlu : l ≤ u) (hChart : Icc l u ⊆ I) :
    let φ := scalarLampertiPrimitive C.a c
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Fin N → ℝ,
      (∀ i, x i ∈ Icc l u) → (∀ i, y i ∈ Icc l u) →
      (∑ i, (φ (x i)-φ (y i)) *
        (lampertiRepulsiveCorrection C c i x-lampertiRepulsiveCorrection C c i y)) ≤
        K * ∑ i, (φ (x i)-φ (y i))^2 := by
  intro φ
  have ha : ContDiffOn ℝ 2 C.a I := by
    exact (((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
      contDiff_const).contDiffOn
  have hb : ContDiffOn ℝ 1 C.b I :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have hσ : ContDiffOn ℝ 2 (fun z => Real.sqrt (2*C.a z)) I :=
    ContDiffOn.sqrt (contDiffOn_const.mul ha)
      (fun z hz => (mul_pos (by norm_num) (R.positive z hz)).ne')
  have hφ' : ContDiffOn ℝ 2 (deriv φ) I := by
    apply (hσ.inv fun z hz => (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hz))).ne').congr
    intro z hz
    exact (R.hasDerivAt_lampertiPrimitive hc hz).deriv
  let G := scalarDiffusionGenerator C.a C.b φ
  have hG : ContDiffOn ℝ 1 G I :=
    ((ha.of_le (by norm_num)).mul (hφ'.deriv_of_isOpen R.isOpen (by norm_num))).add
      (hb.mul (hφ'.of_le (by norm_num)))
  obtain ⟨L₀,hL₀⟩ := (hG.mono hChart).exists_lipschitzOnWith (by norm_num)
    (convex_Icc l u) isCompact_Icc
  obtain ⟨L₁,hL₁⟩ := exists_lipschitzOnWith_lampertiPairCorrection R ha hc hlu hChart
  let J := Icc (φ l) (φ u)
  let inv := scalarLampertiInverse C.a I c
  have hJ : φ '' Icc l u = J :=
    ContinuousOn.image_Icc_of_monotoneOn hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hChart)
      ((R.lampertiPrimitive_strictMonoOn hc).monotoneOn.mono hChart)
  have hInv : ContDiffOn ℝ 2 inv J := by
    apply (R.lampertiInverse_contDiffOn hc).mono
    rw [← hJ]
    exact image_mono hChart
  obtain ⟨D,hD⟩ := hInv.exists_lipschitzOnWith (by norm_num) (convex_Icc (φ l) (φ u)) isCompact_Icc
  have hPhysical (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
      |x-y| ≤ (D:ℝ)*|φ x-φ y| := by
    have hmem (z : ℝ) (hz : z ∈ Icc l u) : φ z ∈ J := hJ ▸ mem_image_of_mem φ hz
    have h := hD.dist_le_mul (φ x) (hmem x hx) (φ y) (hmem y hy)
    have hRead (z : ℝ) (hz : z ∈ Icc l u) : inv (φ z) = z :=
      R.lampertiInverse_lamperti hc (hChart hz)
    rw [hRead x hx,hRead y hy,Real.dist_eq,Real.dist_eq] at h
    exact h
  refine ⟨(N:ℝ) * (D:ℝ) * ((L₀:ℝ)+(N:ℝ)*(L₁:ℝ)),by positivity,?_⟩
  intro x y hx hy
  let d (i : Fin N) := φ (x i)-φ (y i)
  let E := ∑ i, (d i)^2
  have hEnergy (i : Fin N) : (d i)^2 ≤ E :=
    Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i)
  have hMixed (i j : Fin N) : |d i| * |d j| ≤ E := by
    have hi := hEnergy i
    have hj := hEnergy j
    rw [← sq_abs (d i)] at hi
    rw [← sq_abs (d j)] at hj
    nlinarith only [hi,hj,sq_nonneg (|d i|-|d j|)]
  have h0 (i : Fin N) :
      d i * (G (x i)-G (y i)) ≤ (D:ℝ)*(L₀:ℝ)*E := by
    have hLip := hL₀.dist_le_mul (x i) (hx i) (y i) (hy i)
    rw [Real.dist_eq,Real.dist_eq] at hLip
    have hMult := mul_le_mul_of_nonneg_left
      (hLip.trans (mul_le_mul_of_nonneg_left (hPhysical _ _ (hx i) (hy i)) L₀.coe_nonneg))
      (abs_nonneg (d i))
    calc
      _ ≤ |d i| * |G (x i)-G (y i)| := by simpa only [abs_mul] using le_abs_self (d i*(G (x i)-G (y i)))
      _ ≤ (D:ℝ)*(L₀:ℝ)*(|d i| * |d i|) := by dsimp only [d] at *; nlinarith only [hMult]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMixed i i) (by positivity)
  have h1 (i j : Fin N) :
      d i * (lampertiPairCorrection C.a c (x i,x j)-lampertiPairCorrection C.a c (y i,y j)) ≤
        (D:ℝ)*(L₁:ℝ)*E := by
    have hLip := hL₁.dist_le_mul (x i,x j) ⟨hx i,hx j⟩ (y i,y j) ⟨hy i,hy j⟩
    change dist (lampertiPairCorrection C.a c (x i,x j)) (lampertiPairCorrection C.a c (y i,y j)) ≤ _ at hLip
    rw [Real.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hLip
    have hP (k : Fin N) : |d i| * |x k-y k| ≤ (D:ℝ)*E := by
      have hMul := mul_le_mul_of_nonneg_left (hPhysical _ _ (hx k) (hy k)) (abs_nonneg (d i))
      change |d i| * |x k-y k| ≤ |d i| * ((D:ℝ)*|d k|) at hMul
      nlinarith only [hMul,mul_le_mul_of_nonneg_left (hMixed i k) D.coe_nonneg]
    calc
      _ ≤ |d i| * |lampertiPairCorrection C.a c (x i,x j)-lampertiPairCorrection C.a c (y i,y j)| := by
        simpa only [abs_mul] using le_abs_self (d i*(lampertiPairCorrection C.a c (x i,x j)-lampertiPairCorrection C.a c (y i,y j)))
      _ ≤ |d i| * ((L₁:ℝ)*max |x i-y i| |x j-y j|) := mul_le_mul_of_nonneg_left hLip (abs_nonneg _)
      _ = (L₁:ℝ) * max (|d i| * |x i-y i|) (|d i| * |x j-y j|) := by
        rw [← mul_max_of_nonneg _ _ (abs_nonneg (d i))]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (max_le (hP i) (hP j)) L₁.coe_nonneg).trans_eq (by ring)
  have hEach (i : Fin N) :
      d i * (lampertiRepulsiveCorrection C c i x-lampertiRepulsiveCorrection C c i y) ≤
        (D:ℝ)*((L₀:ℝ)+(N:ℝ)*(L₁:ℝ))*E := by
    unfold lampertiRepulsiveCorrection
    change d i * ((G (x i)+_) - (G (y i)+_)) ≤ _
    rw [add_sub_add_comm,← Finset.sum_sub_distrib,mul_add,Finset.mul_sum]
    have hsum : (∑ j ∈ Finset.univ.erase i, (D:ℝ)*(L₁:ℝ)*E) ≤ (N:ℝ)*((D:ℝ)*(L₁:ℝ)*E) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by dsimp [E]; positivity)
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
    have hsum' := (Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => h1 i j)).trans hsum
    nlinarith only [h0 i,hsum']
  change (∑ i, d i * (lampertiRepulsiveCorrection C c i x-lampertiRepulsiveCorrection C c i y)) ≤ _
  calc
    _ ≤ ∑ _i : Fin N, (D:ℝ)*((L₀:ℝ)+(N:ℝ)*(L₁:ℝ))*E := Finset.sum_le_sum fun i _ => hEach i
    _ = _ := by simp [E]; ring

#print axioms lampertiRepulsiveDrift_eq_gap_add_correction
#print axioms exists_lampertiRepulsiveCorrection_energy_bound

end ExactSolIPS
