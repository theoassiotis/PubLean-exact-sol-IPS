module

public import InfiniteDyson.DysonLyapunovAlgebra
public import InterlacingDiffusions.Geometry
public import InterlacingDiffusions.Analysis.C12LocalJets
public import LaguerreGeneral.Internal.VandermondeProducts
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Actual Fréchet calculus of the positive-orientation Vandermonde used in the
finite β=2 Dyson h-transform. The definition is the pinned determinant
`InterlacingDiffusions.vandermonde`; no alternative h or formal jets are used.
from `lean-interlacing-diffusions` ;
the finite absolute-product identity is reused from `VandermondeProducts` in
`lean-laguerre-intertwinings` .
The diagonal Hessian calculation uses actual first-derivative equalities on
the open chamber. Its trace vanishes by the checked pair/triple reciprocal
cancellation in `DysonLyapunovAlgebra`; polynomial analyticity extends this
identity to collision points as well. The product-jet corollary gives the
literal β=2 backward generator from the scalar heat equation.
-/


@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology ContDiff

namespace InfiniteDyson

noncomputable section

/-- The pinned determinant Vandermonde is a globally smooth polynomial. -/
theorem dysonVandermonde_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (@InterlacingDiffusions.vandermonde n) := by
  unfold InterlacingDiffusions.vandermonde
  simp only [Matrix.det_vandermonde]
  fun_prop

/-- Canonical, actual separate jets of the time-independent Vandermonde. -/
def dysonVandermondeJets (n : ℕ) :
    InterlacingDiffusions.Analysis.C12Jets
      (fun (_ : ℝ) (x : Fin n → ℝ) => InterlacingDiffusions.vandermonde x) :=
  InterlacingDiffusions.Analysis.C12Jets.of_contDiff
    ((dysonVandermonde_contDiff n).comp contDiff_snd)

/-- Restriction to any time-space domain preserves the canonical actual jets. -/
def dysonVandermondeJetsOn (n : ℕ) (U : Set (ℝ × (Fin n → ℝ))) :
    InterlacingDiffusions.Analysis.C12JetsOn U
      (fun (_ : ℝ) (x : Fin n → ℝ) => InterlacingDiffusions.vandermonde x) :=
  (dysonVandermondeJets n).on U

@[simp] theorem dysonVandermondeJetsOn_space (n : ℕ) (U : Set (ℝ × (Fin n → ℝ)))
    (t : ℝ) (x : Fin n → ℝ) :
    (dysonVandermondeJetsOn n U).space t x = fderiv ℝ InterlacingDiffusions.vandermonde x := rfl

@[simp] theorem dysonVandermondeJetsOn_hessian (n : ℕ) (U : Set (ℝ × (Fin n → ℝ)))
    (t : ℝ) (x : Fin n → ℝ) :
    (dysonVandermondeJetsOn n U).hessian t x =
      fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) x := rfl

@[simp] theorem dysonVandermondeJetsOn_time (n : ℕ) (U : Set (ℝ × (Fin n → ℝ)))
    (t : ℝ) (x : Fin n → ℝ) : (dysonVandermondeJetsOn n U).time t x = 0 := by
  change (fderiv ℝ (fun _ : ℝ => InterlacingDiffusions.vandermonde x) t) 1 = 0
  simp

private theorem dyson_strictChamber_isOpen (n : ℕ) : IsOpen (InterlacingDiffusions.strictChamber n) := by
  change IsOpen {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_lt (continuous_apply i) (continuous_apply j)

private def dysonPairLog {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i, Real.log (x i - x j)

private def dysonPairLogDifferential {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i, ∑ j ∈ univ.erase i,
    (x i - x j)⁻¹ • ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)

private theorem dysonPairLog_eq_log_vandermonde {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    dysonPairLog x = Real.log (InterlacingDiffusions.vandermonde x) := by
  have hne (i j : Fin n) (hij : j ∈ univ.erase i) : x i - x j ≠ 0 :=
    sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hij) (hx.injective heq).symm)
  have hp := LaguerreGeneral.Internal.prod_abs_nodal_eq_vandermonde_sq n x
  have hinner : (∏ i : Fin n, ∏ j ∈ univ.filter (fun j => i < j), |x j - x i|) =
      InterlacingDiffusions.vandermonde x := by
    rw [InterlacingDiffusions.vandermonde, LaguerreGeneral.Internal.det_vandermonde_eq_factor]
    unfold LaguerreGeneral.Internal.vandermondeFactor
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    exact abs_of_pos (sub_pos.mpr (hx (Finset.mem_filter.mp hj).2))
  rw [hinner] at hp
  have hlog : Real.log (∏ i : Fin n, ∏ j ∈ univ.erase i, |x i - x j|) =
      ∑ i, ∑ j ∈ univ.erase i, Real.log (x i - x j) := by
    rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr
      (fun j hj => abs_ne_zero.mpr (hne i j hj)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_prod (fun j hj => abs_ne_zero.mpr (hne i j hj))]
    simp only [Real.log_abs]
  have he := congrArg Real.log hp
  rw [hlog, Real.log_pow] at he
  unfold dysonPairLog
  change (∑ i, ∑ j ∈ univ.erase i, Real.log (x i - x j)) =
    2 * Real.log (InterlacingDiffusions.vandermonde x) at he
  linarith

private theorem exp_dysonPairLog_eq_vandermonde {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    Real.exp (dysonPairLog x) = InterlacingDiffusions.vandermonde x := by
  rw [dysonPairLog_eq_log_vandermonde hx, Real.exp_log (InterlacingDiffusions.vandermonde_pos hx)]

private theorem hasFDerivAt_dysonPairLog {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    HasFDerivAt dysonPairLog (dysonPairLogDifferential x) x := by
  have hh (i : Fin n) (j : Fin n) (hj : j ∈ univ.erase i) :
      HasFDerivAt (fun y : Fin n → ℝ => Real.log (y i - y j))
        ((x i - x j)⁻¹ • ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)) x := by
    apply ((hasFDerivAt_apply i x).sub (hasFDerivAt_apply j x)).log
    exact sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj) (hx heq).symm)
  have hs := (HasFDerivAt.sum (u := univ) (fun i _ =>
    HasFDerivAt.sum (u := univ.erase i) (fun j hj => hh i j hj))).const_smul (1 / 2 : ℝ)
  unfold dysonPairLog dysonPairLogDifferential
  convert hs using 1
  ext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem dysonPairLogDifferential_single {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    dysonPairLogDifferential x (Pi.single k 1) = ∑ j ∈ univ.erase k, (x k - x j)⁻¹ := by
  let A := fun i j : Fin n => (x i - x j)⁻¹
  let v : Fin n → ℝ := Pi.single k 1
  have herase (i : Fin n) :
      (∑ j ∈ univ.erase i, A i j * (v i - v j)) =
      ∑ j, A i j * (v i - v j) :=
    Finset.sum_erase univ (a := i) (f := fun j => A i j * (v i - v j)) (by simp [A])
  have hswap : (∑ i, A i k) = -(∑ j, A k j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [A]
    rw [show x i - x k = -(x k - x i) by ring, inv_neg]
  unfold dysonPairLogDifferential
  simp only [smul_apply, _root_.sum_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
    A i j * (v i - v j) = _
  simp_rw [herase]
  rw [LaguerreGeneral.Internal.finite_single_direction_double_sum, hswap]
  have hk : (∑ j ∈ univ.erase k, A k j) = ∑ j, A k j := Finset.sum_erase univ (a := k) (f := A k) (by simp [A])
  change _ = ∑ j ∈ univ.erase k, A k j
  rw [hk]
  ring

/-- The actual coordinate derivative is the Vandermonde times the β=2 reciprocal drift. -/
theorem fderiv_dysonVandermonde_single {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (i : Fin n) :
    fderiv ℝ InterlacingDiffusions.vandermonde x (Pi.single i 1) =
      InterlacingDiffusions.vandermonde x * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  have hh := (hasFDerivAt_dysonPairLog hx.injective).exp
  have he : HasFDerivAt InterlacingDiffusions.vandermonde
      (Real.exp (dysonPairLog x) • dysonPairLogDifferential x) x := by
    apply hh.congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, StrictMono y := (dyson_strictChamber_isOpen n).mem_nhds hx
    exact hn.mono (fun y hy => (exp_dysonPairLog_eq_vandermonde hy).symm)
  rw [he.fderiv, smul_apply, smul_eq_mul,
    dysonPairLogDifferential_single, exp_dysonPairLog_eq_vandermonde hx]

/-- The requested logarithmic coordinate derivative on the strict chamber. -/
theorem fderiv_dysonVandermonde_single_div {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (i : Fin n) :
    fderiv ℝ InterlacingDiffusions.vandermonde x (Pi.single i 1) /
        InterlacingDiffusions.vandermonde x = ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  rw [fderiv_dysonVandermonde_single hx]
  field_simp [(InterlacingDiffusions.vandermonde_pos hx).ne']

private def dysonVandermondeDrift {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, (x i - x j)⁻¹

private def dysonVandermondeDriftDifferential {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j ∈ univ.erase i, -((x i - x j)⁻¹) ^ 2 •
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)

private theorem hasFDerivAt_dysonVandermondeDrift {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    HasFDerivAt (fun y => dysonVandermondeDrift y i) (dysonVandermondeDriftDifferential x i) x := by
  have hh (j : Fin n) (hj : j ∈ univ.erase i) :
      HasFDerivAt (fun y : Fin n → ℝ => (y i - y j)⁻¹)
        (-((x i - x j)⁻¹) ^ 2 •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)) x := by
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj) (hx heq).symm)
    have hg : HasFDerivAt (fun y : Fin n → ℝ => y i - y j)
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j) x :=
      (hasFDerivAt_apply i x).sub (hasFDerivAt_apply j x)
    have hi : HasDerivAt (fun r : ℝ => r⁻¹) (-1 / (x i - x j) ^ 2) (x i - x j) := by
      simpa only [Pi.inv_def, id_eq] using (hasDerivAt_id (x i - x j)).inv hne
    have h := hi.comp_hasFDerivAt x hg
    simpa only [Function.comp_def, id_eq, neg_div, one_div, inv_pow] using h
  have hsum := HasFDerivAt.sum (u := univ.erase i) (fun j hj => hh j hj)
  unfold dysonVandermondeDrift dysonVandermondeDriftDifferential
  convert hsum using 1
  ext y
  simp only [Finset.sum_apply]

private theorem dysonVandermondeDriftDifferential_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    dysonVandermondeDriftDifferential x i (Pi.single i 1) =
      -(∑ j ∈ univ.erase i, ((x i - x j)⁻¹) ^ 2) := by
  unfold dysonVandermondeDriftDifferential
  rw [_root_.sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), sub_zero, mul_one]

/-- Actual diagonal Hessian of the pinned Vandermonde, with both reciprocal contributions. -/
theorem fderiv_fderiv_dysonVandermonde_single_diag {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (i : Fin n) :
    fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) x (Pi.single i 1) (Pi.single i 1) =
      InterlacingDiffusions.vandermonde x *
        ((∑ j ∈ univ.erase i, (x i - x j)⁻¹) ^ 2 -
          ∑ j ∈ univ.erase i, ((x i - x j)⁻¹) ^ 2) := by
  let h : (Fin n → ℝ) → ℝ := InterlacingDiffusions.vandermonde
  let e : Fin n → ℝ := Pi.single i 1
  have hd : Differentiable ℝ h := (dysonVandermonde_contDiff n).differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ h) :=
    ((dysonVandermonde_contDiff n).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have heval : HasFDerivAt (fun y => fderiv ℝ h y e)
      ((fderiv ℝ (fderiv ℝ h) x).flip e) x := by
    simpa only [ContinuousLinearMap.comp_zero, add_zero, zero_add] using
      (hdd x).hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  have hp := (hd x).hasFDerivAt.mul (hasFDerivAt_dysonVandermondeDrift hx.injective i)
  have heq : HasFDerivAt (fun y => fderiv ℝ h y e)
      (h x • dysonVandermondeDriftDifferential x i + dysonVandermondeDrift x i • fderiv ℝ h x) x := by
    apply hp.congr_of_eventuallyEq
    have hopen : IsOpen {y : Fin n → ℝ | StrictMono y} := by
      change IsOpen {y : Fin n → ℝ | ∀ a b, a < b → y a < y b}
      simp only [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro a
      apply isOpen_iInter_of_finite
      intro b
      apply isOpen_iInter_of_finite
      intro _
      exact isOpen_lt (continuous_apply a) (continuous_apply b)
    have hn : ∀ᶠ y in 𝓝 x, StrictMono y := hopen.mem_nhds hx
    filter_upwards [hn] with y hy
    exact fderiv_dysonVandermonde_single hy i
  have hjet := congrArg (fun L => L e) (heval.unique heq)
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] at hjet
  change fderiv ℝ (fderiv ℝ h) x e e = _
  rw [hjet]
  dsimp only [h, e, dysonVandermondeDrift]
  rw [dysonVandermondeDriftDifferential_single, fderiv_dysonVandermonde_single hx]
  ring

theorem sum_fderiv_fderiv_dysonVandermonde_diag {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (∑ i, fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) x
      (Pi.single i 1) (Pi.single i 1)) = 0 := by
  simp_rw [fderiv_fderiv_dysonVandermonde_single_diag hx]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have herase (i : Fin n) : (∑ j ∈ univ.erase i, (x i - x j)⁻¹) = ∑ j, (x i - x j)⁻¹ :=
    Finset.sum_erase _ (a := i) (f := fun j => (x i - x j)⁻¹) (by simp)
  have herase2 (i : Fin n) : (∑ j ∈ univ.erase i, ((x i - x j)⁻¹) ^ 2) =
      ∑ j, ((x i - x j)⁻¹) ^ 2 :=
    Finset.sum_erase _ (a := i) (f := fun j => ((x i - x j)⁻¹) ^ 2) (by simp)
  simp_rw [herase, herase2]
  rw [sum_sq_reciprocal_sum_eq_sum_reciprocal_sq univ x
    (fun _ _ _ _ h => hx.injective h), sub_self, mul_zero]

/-- The coordinate Laplacian product rule for the actual Vandermonde jets. -/
theorem dysonVandermondeJetsOn_mul_laplacian {n : ℕ} {U : Set (ℝ × (Fin n → ℝ))}
    {F : ℝ → (Fin n → ℝ) → ℝ}
    (J : InterlacingDiffusions.Analysis.C12JetsOn U F) (t : ℝ) {x : Fin n → ℝ} (hx : StrictMono x) :
    (∑ i, ((dysonVandermondeJetsOn n U).mul J).secondPartial i i t x) =
      InterlacingDiffusions.vandermonde x * (∑ i, J.secondPartial i i t x) +
        2 * InterlacingDiffusions.vandermonde x *
          ∑ i, (∑ j ∈ univ.erase i, (x i - x j)⁻¹) * J.partial i t x := by
  let V := dysonVandermondeJetsOn n U
  have hpart (i : Fin n) : V.partial i t x =
      InterlacingDiffusions.vandermonde x * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
    exact fderiv_dysonVandermonde_single hx i
  have hsecond : (∑ i, V.secondPartial i i t x) = 0 :=
    sum_fderiv_fderiv_dysonVandermonde_diag hx
  have hrow (i : Fin n) : (V.mul J).secondPartial i i t x =
      InterlacingDiffusions.vandermonde x * J.secondPartial i i t x +
      F t x * V.secondPartial i i t x + 2 * (V.partial i t x * J.partial i t x) := by
    simp only [InterlacingDiffusions.Analysis.C12JetsOn.mul,
      InterlacingDiffusions.Analysis.C12JetsOn.secondPartial,
      InterlacingDiffusions.Analysis.C12JetsOn.partial,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hrow' (i : Fin n) : (V.mul J).secondPartial i i t x =
      InterlacingDiffusions.vandermonde x * J.secondPartial i i t x +
      F t x * V.secondPartial i i t x + (2 * InterlacingDiffusions.vandermonde x) *
        ((∑ j ∈ univ.erase i, (x i - x j)⁻¹) * J.partial i t x) := by
    rw [hrow, hpart]
    ring
  change (∑ i, (V.mul J).secondPartial i i t x) = _
  simp_rw [hrow']
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsecond, mul_zero, add_zero]

/-- The β=2 Dyson backward generator obtained from the Vandermonde h-transform heat equation. -/
theorem dysonVandermondeJetsOn_heat_to_dyson {n : ℕ} {U : Set (ℝ × (Fin n → ℝ))}
    {F : ℝ → (Fin n → ℝ) → ℝ}
    (J : InterlacingDiffusions.Analysis.C12JetsOn U F) (t : ℝ) {x : Fin n → ℝ} (hx : StrictMono x)
    (hheat : ((dysonVandermondeJetsOn n U).mul J).time t x =
      (1 / 2 : ℝ) * ∑ i, ((dysonVandermondeJetsOn n U).mul J).secondPartial i i t x) :
    J.time t x = (∑ i, (∑ j ∈ univ.erase i, (x i - x j)⁻¹) * J.partial i t x) +
      (1 / 2 : ℝ) * ∑ i, J.secondPartial i i t x := by
  have htime : ((dysonVandermondeJetsOn n U).mul J).time t x =
      InterlacingDiffusions.vandermonde x * J.time t x := by
    simp only [InterlacingDiffusions.Analysis.C12JetsOn.mul, dysonVandermondeJetsOn_time,
      zero_mul, zero_add]
  rw [htime, dysonVandermondeJetsOn_mul_laplacian J t hx] at hheat
  have hh : InterlacingDiffusions.vandermonde x ≠ 0 := (InterlacingDiffusions.vandermonde_pos hx).ne'
  apply (mul_left_cancel₀ hh)
  nlinarith [hheat]

theorem dysonVandermonde_analyticAt (n : ℕ) (x : Fin n → ℝ) :
    AnalyticAt ℝ InterlacingDiffusions.vandermonde x := by
  unfold InterlacingDiffusions.vandermonde
  simp only [Matrix.det_vandermonde]
  have hi (i : Fin n) : AnalyticAt ℝ (fun y : Fin n → ℝ => y i) x :=
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt x
  have hp := Finset.analyticAt_prod (𝕜 := ℝ) (N := univ) (fun i _ =>
    Finset.analyticAt_prod (𝕜 := ℝ) (N := Finset.Ioi i) (fun j _ => (hi j).sub (hi i)))
  convert hp using 1
  ext y
  simp only [Finset.prod_apply, Pi.sub_apply]

private theorem dysonVandermonde_laplacian_analyticAt (n : ℕ) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y : Fin n → ℝ => ∑ i,
      fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) y (Pi.single i 1) (Pi.single i 1)) x := by
  let T : (((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) →L[ℝ] ℝ :=
    ∑ i : Fin n, (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp
      (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (Pi.single i 1))
  have h := (T.analyticAt _).comp (dysonVandermonde_analyticAt n x).fderiv.fderiv
  convert h using 1
  ext y
  simp only [Function.comp_def, T, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

/-- The pinned Vandermonde is harmonic on the whole row space, including collisions. -/
theorem sum_fderiv_fderiv_dysonVandermonde_diag_eq_zero (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) x
      (Pi.single i 1) (Pi.single i 1)) = 0 := by
  let L := fun y : Fin n → ℝ => ∑ i,
    fderiv ℝ (fderiv ℝ InterlacingDiffusions.vandermonde) y (Pi.single i 1) (Pi.single i 1)
  have hL : AnalyticOnNhd ℝ L univ := fun y _ => dysonVandermonde_laplacian_analyticAt n y
  have hz : AnalyticOnNhd ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) univ := fun _ _ => analyticAt_const
  let x₀ : Fin n → ℝ := fun i => (i.val : ℝ)
  have hx₀ : StrictMono x₀ := by
    intro i j hij
    change (i.val : ℝ) < j.val
    exact_mod_cast hij
  have hopen : IsOpen {y : Fin n → ℝ | StrictMono y} := by
    change IsOpen {y : Fin n → ℝ | ∀ a b, a < b → y a < y b}
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    apply isOpen_iInter_of_finite
    intro b
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (continuous_apply a) (continuous_apply b)
  have hn : ∀ᶠ y in 𝓝 x₀, StrictMono y := hopen.mem_nhds hx₀
  have he : L =ᶠ[𝓝 x₀] (fun _ => (0 : ℝ)) :=
    hn.mono (fun y hy => sum_fderiv_fderiv_dysonVandermonde_diag hy)
  exact congrFun (hL.eq_of_eventuallyEq hz he) x

end
end InfiniteDyson
