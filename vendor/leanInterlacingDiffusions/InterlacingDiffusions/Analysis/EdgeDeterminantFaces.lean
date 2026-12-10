module

public import InterlacingDiffusions.Analysis.EdgeDeterminantMoments
public import InterlacingDiffusions.Analysis.EdgeDeterminantSmooth
import Mathlib.Tactic

/-! The literal edge determinants at the reflecting faces, from the scalar
cumulative identities and spatial density regularity. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set

namespace InterlacingDiffusions

/-- The corrected adjacent CDF identities yield the full lower-tail row
derivative at every integer index that occurs in the determinant. The
positive primitive uses moments through its predecessor rank. The
nonpositive primitive uses the indicated order of terminal derivatives. -/
theorem hasDerivAt_edgeLowerScalarEntry_of_rankCumulatives
    {n : ℕ} {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : Fin n → ℝ)
    (hSign : ∀ i, q i ≤ 0)
    (hCdf : ∀ i : Fin n, ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
      (fun r => ∫ z in I ∩ Iic y, p i.succ t r z)
      (q i * p i.castSucc t x y) x)
    (hMeas : ∀ i, Measurable (uncurry (p i t)))
    (hNonneg : ∀ i, ∀ x ∈ I, ∀ y ∈ I, 0 ≤ p i t x y)
    (hCont : ∀ i, ContinuousOn (uncurry (p i t)) (I ×ˢ I))
    (hMoment : ∀ i, ∀ d < n, ∀ x ∈ I, ∀ y ∈ I, IntegrableOn
      (fun z => edgePrimitiveWeight d y z * p i t x z) (I ∩ Iic y))
    (hDerivCont : ∀ i, ContinuousOn (fun u : ℝ × ℝ => deriv (fun r => p i t r u.2) u.1)
      (I ×ˢ I))
    (hMixed : ∀ i, ∀ d < n, ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
      (fun r => iteratedDeriv d (p i t r) y)
      (iteratedDeriv d (fun z => deriv (fun r => p i t r z) x) y) x)
    (i : Fin n) (j : Fin (n + 1)) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun r => edgeLowerScalarEntry I (p i.succ) ((i.succ.val : ℤ) - j.val) t r y)
      (q i * edgeLowerScalarEntry I (p i.castSucc) ((i.succ.val : ℤ) - j.val - 1) t x y) x := by
  let m : ℤ := (i.succ.val : ℤ) - j.val
  change HasDerivAt (fun r => edgeLowerScalarEntry I (p i.succ) m t r y)
    (q i * edgeLowerScalarEntry I (p i.castSucc) (m - 1) t x y) x
  rcases le_or_gt m 0 with hm | hm
  · have hindex : (-m).toNat < n := by
      have hj := j.isLt
      dsimp [m]
      omega
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hd := hMixed i.succ (-m).toNat hindex x hx y hy
    apply hasDerivAt_edgeLowerScalarEntry_nonpositive I (p i.succ) (p i.castSucc) hm t x y (q i)
      hd.differentiableAt hd.deriv
    apply edgeSource_density_deriv_of_cumulative hI hIC (p i.succ) (p i.castSucc)
      t x y (q i) hx hy (hCdf i) ?_ (hCont i.succ) ?_ (hDerivCont i.succ)
    · intro r hr z hz
      simpa [edgePrimitiveWeight] using hMoment i.succ 0 hn r hr z hz
    · intro r hr z hz
      simpa only [iteratedDeriv_zero] using (hMixed i.succ 0 hn r hr z hz).differentiableAt
  by_cases hone : m = 1
  · rw [hone]
    exact hasDerivAt_edgeLowerScalarEntry_one_of_cumulative I (p i.succ) (p i.castSucc)
      t x y (q i) (hCdf i x hx y hy)
  let d := (m - 2).toNat
  have hindex : m = (d : ℤ) + 2 := by dsimp [d]; omega
  have hi : 0 < i.val := by dsimp [m] at hm hone; omega
  let k : Fin n := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have hk : k.succ = i.castSucc := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castSucc, k]
    omega
  have hmax : d + 1 < n := by
    have hlt := i.succ.isLt
    dsimp [m] at hindex
    omega
  have hprev : ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
      (fun r => ∫ z in I ∩ Iic y, p i.castSucc t r z)
      (q k * p k.castSucc t x y) x := by simpa only [hk] using hCdf k
  rw [hindex, show (d : ℤ) + 2 - 1 = (d : ℤ) + 1 by ring]
  apply hasDerivAt_edgeLowerScalarEntry_nat_add_two_of_cumulatives hI hIC
    (p i.succ) (p i.castSucc) (p k.castSucc) d t x y (q i) (q k) hx hy
    (hSign k) (hCdf i) hprev ?_ ?_ (hNonneg i.castSucc) (hNonneg k.castSucc)
    (hMeas i.castSucc) (hCont i.castSucc)
  · intro r hr
    exact ⟨(hMeas i.succ).comp (measurable_const.prodMk measurable_id),
      hMoment i.succ _ hmax r hr y hy⟩
  · intro r hr
    exact hMoment i.castSucc _ ((Nat.le_succ _).trans_lt hmax) r hr y hy

/-- The upper CDF at (−x,−y) is the lower CDF of the reflected density.
The included observation boundary is preserved under the sign reversal. -/
theorem edge_reflectedLowerCumulative_eq_upperCumulative (I : Set ℝ)
    (p : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    (∫ z in ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic y, edgeReflectDensity p t x z) =
      ∫ z in I ∩ Ici (-y), p t (-x) z := by
  have h := edgeUpperScalarEntry_eq_reflected I p 1 t (-x) (-y)
  simp only [edgeLowerScalarEntry_one, neg_neg, zpow_one, neg_one_mul] at h
  rw [edgeUpperScalarEntry] at h
  norm_num at h
  exact h.symm

/-- Composing the corrected upper-tail scalar derivative with spatial
reflection supplies the lower-CDF derivative with the lower factor. -/
theorem hasDerivAt_edgeReflectedLowerCumulative (I : Set ℝ)
    (p prev : ℝ → ℝ → ℝ → ℝ) (t x y q : ℝ)
    (hUpper : HasDerivAt (fun r => ∫ z in I ∩ Ici (-y), p t r z)
      (-q * prev t (-x) (-y)) (-x)) :
    HasDerivAt (fun r => ∫ z in ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic y,
      edgeReflectDensity p t r z) (q * edgeReflectDensity prev t x y) x := by
  have h := hUpper.comp x (hasDerivAt_neg' x)
  convert h using 1
  · funext r
    exact edge_reflectedLowerCumulative_eq_upperCumulative I p t r y
  · simp [edgeReflectDensity]

/-- The signed upper entry satisfies the same adjacent-rank derivative
factor as the lower entry. Its parity changes by one under the shift of
the integer index, giving the sign from differentiating the reflection. -/
theorem hasDerivAt_edgeUpperScalarEntry_of_reflected_lower (I : Set ℝ)
    (p prev : ℝ → ℝ → ℝ → ℝ) (m : ℤ) (t x y q : ℝ)
    (hLower : HasDerivAt (fun r => edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
      (edgeReflectDensity p) m t r (-y))
      (q * edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
        (edgeReflectDensity prev) (m - 1) t (-x) (-y)) (-x)) :
    HasDerivAt (fun r => edgeUpperScalarEntry I p m t r y)
      (q * edgeUpperScalarEntry I prev (m - 1) t x y) x := by
  have h := (hLower.comp x (hasDerivAt_neg' x)).const_mul ((-1 : ℝ) ^ m)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [edgeUpperScalarEntry_eq_reflected, zpow_sub₀ (show (-1 : ℝ) ≠ 0 by norm_num),
      zpow_one, div_eq_mul_inv, inv_neg, inv_one]
    ring
  · exact Eventually.of_forall fun r => edgeUpperScalarEntry_eq_reflected I p m t r y

/-- Spatial density facts needed at a fixed positive time for the edge
determinant. For (n+1) particles, only orders strictly below (n) enter
the reflecting-face calculation. -/
structure EdgeBoundaryDensityData {n : ℕ} (I : Set ℝ)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Prop where
  measurable : ∀ i, Measurable (uncurry (p i t))
  nonnegative : ∀ i, ∀ x ∈ I, ∀ y ∈ I, 0 ≤ p i t x y
  continuousOn : ∀ i, ContinuousOn (uncurry (p i t)) (I ×ˢ I)
  moments : ∀ i, ∀ d < n, ∀ x ∈ I, ∀ y ∈ I, IntegrableOn
    (fun z => edgePrimitiveWeight d y z * p i t x z) (I ∩ Iic y)
  sourceDerivative_continuousOn : ∀ i,
    ContinuousOn (fun u : ℝ × ℝ => deriv (fun r => p i t r u.2) u.1) (I ×ˢ I)
  mixedDerivative : ∀ i, ∀ d < n, ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
    (fun r => iteratedDeriv d (p i t r) y)
    (iteratedDeriv d (fun z => deriv (fun r => p i t r z) x) y) x

/-- The right-edge determinant (53) has zero normal-coordinate derivative
on each adjacent reflecting face. Both the exact corrected CDF relation and
finite pointwise moments are used. -/
theorem hasDerivAt_edgeLowerDeterminant_of_rankCumulatives {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIC : OrdConnected I)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : Fin n → ℝ)
    (hD : EdgeBoundaryDensityData I p t) (hSign : ∀ i, q i ≤ 0)
    (hCdf : ∀ i : Fin n, ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
      (fun r => ∫ z in I ∩ Iic y, p i.succ t r z)
      (q i * p i.castSucc t x y) x)
    (x y : Fin (n + 1) → ℝ) (i : Fin n)
    (hx : x i.castSucc ∈ I) (hy : ∀ j, y j ∈ I)
    (hcontact : x i.succ = x i.castSucc) :
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeLowerScalarEntry I (p k)) t
        (Function.update x i.succ r) y) 0 (x i.succ) := by
  apply hasDerivAt_edgeDeterminant_adjacent_contact _ t x y i (q i) hcontact
  intro j
  exact hasDerivAt_edgeLowerScalarEntry_of_rankCumulatives hI hIC p t q hSign hCdf
    hD.measurable hD.nonnegative hD.continuousOn hD.moments
    hD.sourceDerivative_continuousOn hD.mixedDerivative i j hx (hy j)

/-- The left-edge determinant (57) has zero normal-coordinate derivative
on each adjacent reflecting face. The upper-tail scalar identity is converted
to a lower cumulative identity for the reflected density, and the same
finite-moment argument applies there. -/
theorem hasDerivAt_edgeUpperDeterminant_of_rankCumulatives {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIC : OrdConnected I)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : Fin n → ℝ)
    (hD : EdgeBoundaryDensityData ((fun z : ℝ => -z) ⁻¹' I) (fun k => edgeReflectDensity (p k)) t)
    (hSign : ∀ i, q i ≤ 0)
    (hCdf : ∀ i : Fin n, ∀ x ∈ I, ∀ y ∈ I, HasDerivAt
      (fun r => ∫ z in I ∩ Ici y, p i.succ t r z)
      (-q i * p i.castSucc t x y) x)
    (x y : Fin (n + 1) → ℝ) (i : Fin n)
    (hx : x i.castSucc ∈ I) (hy : ∀ j, y j ∈ I)
    (hcontact : x i.succ = x i.castSucc) :
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeUpperScalarEntry I (p k)) t
        (Function.update x i.succ r) y) 0 (x i.succ) := by
  let J := (fun z : ℝ => -z) ⁻¹' I
  let p' (k : Fin (n + 1)) := edgeReflectDensity (p k)
  have hJ : IsOpen J := hI.preimage continuous_neg
  have hJC : OrdConnected J := hIC.preimage_anti (fun _ _ hab => neg_le_neg hab)
  have hCdf' : ∀ k : Fin n, ∀ u ∈ J, ∀ v ∈ J, HasDerivAt
      (fun r => ∫ z in J ∩ Iic v, p' k.succ t r z)
      (q k * p' k.castSucc t u v) u := by
    intro k u hu v hv
    exact hasDerivAt_edgeReflectedLowerCumulative I (p k.succ) (p k.castSucc) t u v (q k)
      (hCdf k (-u) hu (-v) hv)
  refine hasDerivAt_edgeUpperDeterminant_adjacent_contact I p t x y i (q i) hcontact ?_
  dsimp only
  intro j
  have hx' : -x i.castSucc ∈ J := by simpa [J] using hx
  have hy' : -y j ∈ J := by simpa [J] using hy j
  exact hasDerivAt_edgeLowerScalarEntry_of_rankCumulatives hJ hJC p' t q hSign hCdf'
    hD.measurable hD.nonnegative hD.continuousOn hD.moments
    hD.sourceDerivative_continuousOn hD.mixedDerivative i j hx' hy'

end InterlacingDiffusions
