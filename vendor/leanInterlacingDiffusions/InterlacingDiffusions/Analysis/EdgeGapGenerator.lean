module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import InterlacingDiffusions.Analysis.EdgeGapCoercivity
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsGrowth
import Mathlib.Tactic

/-! The gap energy used for the Section 4 edge processes admits genuine
vector Itô jets and a localization-independent generator bound. -/

@[expose] public section
noncomputable section

open Function Set
open scoped BigOperators ContDiff

namespace InterlacingDiffusions.Analysis

private def gapLinear {n : ℕ} (j : Fin (n+1)) : (Fin (n+1) → ℝ) →L[ℝ] ℝ :=
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ)
  Fin.cases (proj 0) (fun i => proj i.succ - proj i.castSucc) j

private theorem edgeGapEnergy_eq_sum {n : ℕ} (m : ℕ) (x : Fin (n+1) → ℝ) :
    edgeGapEnergy m x = ∑ j, gapLinear j x ^ (2*m+2) := by
  rw [edgeGapEnergy,Fin.sum_univ_succ]
  simp [gapLinear]

/-- Genuine global C¹,² jets for one plus the even edge gap energy. -/
def edgeGapEnergyJets {n : ℕ} (m : ℕ) :
    C12Jets (fun (_ : ℝ) (x : Fin (n+1) → ℝ) => 1 + edgeGapEnergy m x) :=
  C12Jets.of_contDiff (by
    change ContDiff ℝ ∞ (fun q : ℝ × (Fin (n+1) → ℝ) => 1 + edgeGapEnergy m q.2)
    simp only [edgeGapEnergy_eq_sum]
    refine contDiff_const.add (ContDiff.sum fun j _ => ?_)
    exact ((gapLinear j).contDiff.comp contDiff_snd).pow _)

theorem edgeGapEnergyJets_time {n : ℕ} (m : ℕ) (t : ℝ) (x : Fin (n+1) → ℝ) :
    (edgeGapEnergyJets m).time t x = 0 :=
  (edgeGapEnergyJets m).hasDerivAt_time t x |>.unique (hasDerivAt_const t _)

private theorem edgeGapEnergyJets_partial {n : ℕ} (m : ℕ) (i : Fin (n+1))
    (t : ℝ) (x : Fin (n+1) → ℝ) :
    (edgeGapEnergyJets m).partial i t x =
      ∑ j, ((2*m+2 : ℕ) : ℝ) * gapLinear j x ^ (2*m+1) * gapLinear j (Pi.single i 1) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
    (fun j (_ : j ∈ Finset.univ) => (gapLinear j).hasFDerivAt.pow (2*m+2))
  have h' := h.const_add 1
  simp_rw [← edgeGapEnergy_eq_sum m] at h'
  rw [C12Jets.partial_eq_fderiv,h'.fderiv,sum_apply]
  simp [show 2*m+2-1 = 2*m+1 by omega,nsmul_eq_mul]

private theorem edgeGapEnergyJets_secondPartial {n : ℕ} (m : ℕ) (i k : Fin (n+1))
    (t : ℝ) (x : Fin (n+1) → ℝ) :
    (edgeGapEnergyJets m).secondPartial i k t x =
      ∑ j, ((2*m+2 : ℕ) : ℝ) * (2*m+1 : ℕ) * gapLinear j x ^ (2*m) *
        gapLinear j (Pi.single i 1) * gapLinear j (Pi.single k 1) := by
  let J : C12Jets (fun (_ : ℝ) (y : Fin (n+1) → ℝ) => 1+edgeGapEnergy m y) :=
    edgeGapEnergyJets m
  let u : Fin (n+1) → ℝ := Pi.single k 1
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  have h₁ := ev.hasFDerivAt.comp x (J.hasFDerivAt_hessian t x)
  have h₂ := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
    (fun j (_ : j ∈ Finset.univ) =>
      (((gapLinear j).hasFDerivAt.pow (2*m+1)).const_mul ((2*m+2 : ℕ) : ℝ)).mul_const
        (gapLinear j (Pi.single k 1)))
  have hFun : ev ∘ J.space t =
      fun y => ∑ j, ((2*m+2 : ℕ) : ℝ) * gapLinear j y ^ (2*m+1) *
        gapLinear j (Pi.single k 1) := by
    funext y
    exact edgeGapEnergyJets_partial m k t y
  rw [hFun] at h₁
  have he := congrArg (fun L : (Fin (n+1) → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
    (h₁.unique h₂)
  change J.secondPartial i k t x = _ at he
  simpa [J,show 2*m+1-1 = 2*m by omega,nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using he

/-- The genuine Itô first jet has the appropriate regulator sign for
either orientation at a physical predecessor contact. -/
theorem edgeGapEnergyJets_reflection_nonpos {n : ℕ} (m : ℕ) (side : Bool)
    (t : ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) (hcontact : x i.succ = x i.castSucc)
    (horder : ∀ j : Fin n, 0 ≤ edgeReflectionSign side * (x j.succ-x j.castSucc)) :
    edgeReflectionSign side * (edgeGapEnergyJets m).partial i.succ t x ≤ 0 := by
  obtain ⟨v,hv,hD⟩ := edgeGapEnergy_reflection_deriv_nonpos m side x i hcontact horder
  let w : Fin (n+1) → ℝ := edgeReflectionSign side • Pi.single i.succ 1
  let p (r : ℝ) := x + r • w
  have hp : HasDerivAt p w 0 := by
    simpa [p] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have hp₀ : p 0 = x := by simp [p]
  have hp₁ (r : ℝ) : p r = update x i.succ (x i.succ+edgeReflectionSign side*r) := by
    funext j
    by_cases hj : j = i.succ
    · subst j
      simp [p,w,mul_comm]
    · simp [p,w,hj]
  have h := HasFDerivAt.comp_hasDerivAt 0
    ((edgeGapEnergyJets m).hasFDerivAt_space t (p 0)) hp
  rw [hp₀] at h
  have hD' := hD.const_add 1
  simp only [Function.comp_def,hp₁] at h
  have he := h.unique hD'
  rw [show (edgeGapEnergyJets m).space t x w =
    edgeReflectionSign side * (edgeGapEnergyJets m).partial i.succ t x by
      simp [w,C12Jets.partial]] at he
  exact he ▸ hv

private theorem abs_gapLinear_le {n : ℕ} (j : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    |gapLinear j x| ≤ 2*‖x‖ := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [show gapLinear (0 : Fin (n+1)) x = x 0 by rfl,← Real.norm_eq_abs]
    exact (norm_le_pi_norm x 0).trans (by linarith [norm_nonneg x])
  · change |x k.succ - x k.castSucc| ≤ _
    rw [← Real.norm_eq_abs]
    calc
      ‖x k.succ - x k.castSucc‖ ≤ ‖x k.succ‖ + ‖x k.castSucc‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add (norm_le_pi_norm x k.succ) (norm_le_pi_norm x k.castSucc)
      _ = _ := (two_mul _).symm

private theorem abs_gapLinear_single_le {n : ℕ} (i j : Fin (n+1)) :
    |gapLinear j (Pi.single i 1)| ≤ 1 := by
  let v : Fin (n+1) → ℝ := Pi.single i 1
  refine Fin.cases ?_ (fun k => ?_) j
  · change |v 0| ≤ 1
    simp only [v,Pi.single_apply]
    split <;> norm_num
  · change |v k.succ - v k.castSucc| ≤ 1
    simp only [v,Pi.single_apply]
    split <;> split <;> norm_num

/-- Uniform gap-energy growth under the same quadratic/linear growth
estimates as the scalar moment argument. The vector generator is the sum
of the drift and diagonal Hessian terms, with no mixed term. -/
theorem exists_edgeGapEnergy_generator_le {n : ℕ} (m : ℕ)
    {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ z ∈ I, 0 ≤ a z ∧ a z ≤ A*(1+z^2))
    (hb : ∀ i, ∀ z ∈ I, |b i z| ≤ B*(1+|z|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Fin (n+1) → ℝ), (∀ i, x i ∈ I) →
      (∑ i, (edgeGapEnergyJets m).partial i t x * b i (x i)) +
        (∑ i, (edgeGapEnergyJets m).secondPartial i i t x * a (x i)) ≤
          C*(1+edgeGapEnergy m x) := by
  let N : ℝ := n+1
  let p : ℝ := (2*m+2 : ℕ)
  let q : ℝ := (2*m+1 : ℕ)
  let D := N * (N*p*(2*B) + N*p*q*(2*A))
  have hN : 0 ≤ N := by positivity
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hD : 0 ≤ D := by positivity
  refine ⟨D*(2:ℝ)^(2*m+2)*(1+N^(2*m+2)),by positivity,?_⟩
  intro t x hx
  let R := 2*max 1 ‖x‖
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [le_max_left (1 : ℝ) ‖x‖]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hxR (i : Fin (n+1)) : |x i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans <| by
      dsimp [R]
      linarith [le_max_right (1 : ℝ) ‖x‖,norm_nonneg x]
  have hgR (j : Fin (n+1)) : |gapLinear j x| ≤ R :=
    (abs_gapLinear_le j x).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have h₁ (i : Fin (n+1)) : |(edgeGapEnergyJets m).partial i t x| ≤
      N*p*R^(2*m+1) := by
    rw [edgeGapEnergyJets_partial]
    calc
      _ ≤ ∑ j, |p * gapLinear j x ^ (2*m+1) * gapLinear j (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n+1), p*R^(2*m+1)*1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_pow]
        gcongr
        · exact hgR j
        · exact abs_gapLinear_single_le i j
      _ = _ := by simp [nsmul_eq_mul,N,mul_assoc]
  have h₂ (i : Fin (n+1)) : |(edgeGapEnergyJets m).secondPartial i i t x| ≤
      N*p*q*R^(2*m) := by
    rw [edgeGapEnergyJets_secondPartial]
    calc
      _ ≤ ∑ j, |p*q*gapLinear j x^(2*m) * gapLinear j (Pi.single i 1) *
          gapLinear j (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n+1), p*q*R^(2*m)*1*1 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul,abs_pow,abs_of_nonneg hp,abs_of_nonneg hq]
        gcongr
        · exact hgR j
        · exact abs_gapLinear_single_le i j
        · exact abs_gapLinear_single_le i j
      _ = _ := by simp [nsmul_eq_mul,N,mul_assoc]
  have hbR (i : Fin (n+1)) : |b i (x i)| ≤ (2*B)*R := by
    apply (hb i (x i) (hx i)).trans
    calc
      _ ≤ B*(R+R) := mul_le_mul_of_nonneg_left (add_le_add hR (hxR i)) hB
      _ = _ := by ring
  have haR (i : Fin (n+1)) : |a (x i)| ≤ (2*A)*R^2 := by
    rw [abs_of_nonneg (ha _ (hx i)).1]
    apply (ha _ (hx i)).2.trans
    have hs : (x i)^2 ≤ R^2 := by
      calc
        _ = |x i|^2 := (sq_abs _).symm
        _ ≤ R^2 := pow_le_pow_left₀ (abs_nonneg _) (hxR i) _
    have h1 : (1 : ℝ) ≤ R^2 := by simpa using pow_le_pow_left₀ zero_le_one hR 2
    calc
      _ ≤ A*(R^2 + R^2) := mul_le_mul_of_nonneg_left (add_le_add h1 hs) hA
      _ = _ := by ring
  have hd (i : Fin (n+1)) : (edgeGapEnergyJets m).partial i t x * b i (x i) ≤
      N*p*(2*B) * R^(2*m+2) := by
    calc
      _ ≤ |(edgeGapEnergyJets m).partial i t x * b i (x i)| := le_abs_self _
      _ ≤ N*p*R^(2*m+1) * ((2*B)*R) := by
        rw [abs_mul]
        exact mul_le_mul (h₁ i) (hbR i) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show 2*m+2 = (2*m+1)+1 by omega,pow_succ]; ring
  have hs (i : Fin (n+1)) : (edgeGapEnergyJets m).secondPartial i i t x * a (x i) ≤
      N*p*q*(2*A) * R^(2*m+2) := by
    calc
      _ ≤ |(edgeGapEnergyJets m).secondPartial i i t x * a (x i)| := le_abs_self _
      _ ≤ N*p*q*R^(2*m) * ((2*A)*R^2) := by
        rw [abs_mul]
        exact mul_le_mul (h₂ i) (haR i) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add R (2*m) 2]; ring
  have hE : 0 ≤ edgeGapEnergy m x := edgeGapEnergy_nonneg _ _
  have hmax : (max 1 ‖x‖)^(2*m+2) ≤ 1+N^(2*m+2)*edgeGapEnergy m x := by
    rcases le_total ‖x‖ 1 with h | h
    · rw [max_eq_left h,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right h]
      exact (norm_pow_le_edgeGapEnergy m x).trans (le_add_of_nonneg_left zero_le_one)
  have hbig : 1+N^(2*m+2)*edgeGapEnergy m x ≤
      (1+N^(2*m+2))*(1+edgeGapEnergy m x) := by
    nlinarith only [hE,pow_nonneg hN (2*m+2)]
  have hpow : R^(2*m+2) ≤
      (2:ℝ)^(2*m+2)*((1+N^(2*m+2))*(1+edgeGapEnergy m x)) := by
    dsimp [R]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hmax.trans hbig) (by positivity)
  calc
    _ ≤ (∑ _i : Fin (n+1), N*p*(2*B)*R^(2*m+2)) +
        (∑ _i : Fin (n+1), N*p*q*(2*A)*R^(2*m+2)) :=
      add_le_add (Finset.sum_le_sum fun i _ => hd i) (Finset.sum_le_sum fun i _ => hs i)
    _ = D*R^(2*m+2) := by simp [nsmul_eq_mul,N,D]; ring
    _ ≤ D*((2:ℝ)^(2*m+2)*((1+N^(2*m+2))*(1+edgeGapEnergy m x))) :=
      mul_le_mul_of_nonneg_left hpow hD
    _ = _ := by ring

/-- The literal quadratic diffusion and rank-affine drifts of §4
discharge all growth estimates in the gap-energy generator bound. -/
theorem exists_edgeGapEnergy_generator_le_of_quadratic_affine {n : ℕ} (m : ℕ)
    {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ}
    (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (hpos : ∀ z ∈ I, 0 ≤ a z)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Fin (n+1) → ℝ), (∀ i, x i ∈ I) →
      (∑ i, (edgeGapEnergyJets m).partial i t x * b i (x i)) +
        (∑ i, (edgeGapEnergyJets m).secondPartial i i t x * a (x i)) ≤
          C*(1+edgeGapEnergy m x) := by
  let A := |a₂|+|a₁|+|a₀|
  let B := ∑ i, (|b₁ i|+|b₀ i|)
  apply exists_edgeGapEnergy_generator_le m (I := I) (A := A) (B := B)
      (by positivity) (by positivity)
  · intro z hz
    exact ⟨hpos z hz, (ha z hz).symm ▸
      Stochastic.ScalarStartLaw.quadratic_edge_diffusion_growth a₂ a₁ a₀ z⟩
  · intro i z hz
    rw [hb i z hz]
    apply (Stochastic.ScalarStartLaw.affine_edge_drift_growth (b₁ i) (b₀ i) z).trans
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => |b₁ j|+|b₀ j|)
      (fun j _ => by positivity) (Finset.mem_univ i)) (by positivity)

/-- The exponentially discounted energy makes the drift estimate suitable
for a stopped mean inequality at a random exit. -/
def edgeGapDiscountedEnergyJets {n : ℕ} (m : ℕ) (C : ℝ) :
    C12Jets (fun (t : ℝ) (x : Fin (n+1) → ℝ) =>
      Real.exp (-C*t) * (1 + edgeGapEnergy m x)) where
  time t x := (-C * Real.exp (-C*t)) * (1 + edgeGapEnergy m x)
  space t x := Real.exp (-C*t) • (edgeGapEnergyJets m).space t x
  hessian t x := Real.exp (-C*t) • (edgeGapEnergyJets m).hessian t x
  continuous_value :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (edgeGapEnergyJets m).continuous_value
  continuous_time :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (edgeGapEnergyJets m).continuous_value
  continuous_space :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (edgeGapEnergyJets m).continuous_space
  continuous_hessian :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (edgeGapEnergyJets m).continuous_hessian
  hasDerivAt_time t x := by
    have h := (Real.hasDerivAt_exp (-C*t)).comp t ((hasDerivAt_id t).const_mul (-C))
    simpa only [Function.comp_def,id_eq,mul_one,mul_comm (Real.exp (-C*t)) (-C)] using
      h.mul_const (1 + edgeGapEnergy m x)
  hasFDerivAt_space t x :=
    ((edgeGapEnergyJets m).hasFDerivAt_space t x).const_mul (Real.exp (-C*t))
  hasFDerivAt_hessian t x :=
    ((edgeGapEnergyJets m).hasFDerivAt_hessian t x).const_smul (Real.exp (-C*t))

theorem edgeGapDiscountedEnergyJets_time {n : ℕ} (m : ℕ) (C t : ℝ) (x : Fin (n+1) → ℝ) :
    (edgeGapDiscountedEnergyJets m C).time t x =
      (-C * Real.exp (-C*t)) * (1 + edgeGapEnergy m x) := rfl

theorem edgeGapDiscountedEnergyJets_partial {n : ℕ} (m : ℕ)
    (C t : ℝ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (edgeGapDiscountedEnergyJets m C).partial i t x =
      Real.exp (-C*t) * (edgeGapEnergyJets m).partial i t x := rfl

theorem edgeGapDiscountedEnergyJets_secondPartial {n : ℕ} (m : ℕ)
    (C t : ℝ) (x : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    (edgeGapDiscountedEnergyJets m C).secondPartial i j t x =
      Real.exp (-C*t) * (edgeGapEnergyJets m).secondPartial i j t x := rfl

end InterlacingDiffusions.Analysis
