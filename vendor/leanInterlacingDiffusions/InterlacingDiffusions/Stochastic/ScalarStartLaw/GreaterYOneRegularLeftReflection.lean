module

public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MixedSiegmundOrientation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperClock
public import InterlacingDiffusions.Stochastic.OneWallGrowthUpper

/-! Orientation reflection of the greater-Y chamber, contact regulators,
collision time and signed block determinant. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000

open Set Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

/-- Reverse coordinate order and negate the positions. -/
def reverseNegateCoordinates {ι : Type*} (e : Equiv.Perm ι) (x : ι → ℝ) : ι → ℝ :=
  fun i => -x (e i)

theorem reverseNegateCoordinates_involutive {ι : Type*} (e : Equiv.Perm ι)
    (he : Involutive e) : Involutive (reverseNegateCoordinates e) := by
  intro x
  funext i
  simp only [reverseNegateCoordinates,he i,neg_neg]

/-- The reversal acts within each row of the block order. -/
def greaterYReverseEquiv (n : ℕ) : Equiv.Perm (Fin n ⊕ Fin (n+1)) :=
  Equiv.sumCongr Fin.revPerm Fin.revPerm

@[simp] theorem greaterYReverseEquiv_inl {n : ℕ} (i : Fin n) :
    greaterYReverseEquiv n (.inl i) = .inl i.rev := rfl

@[simp] theorem greaterYReverseEquiv_inr {n : ℕ} (j : Fin (n+1)) :
    greaterYReverseEquiv n (.inr j) = .inr j.rev := rfl

theorem greaterYReverseEquiv_involutive (n : ℕ) : Involutive (greaterYReverseEquiv n) := by
  intro i
  cases i <;> simp

private theorem greaterYFlowRankEquiv_symm_inl_val {n : ℕ} (i : Fin n) :
    ((greaterYFlowRankEquiv n).symm (.inl i)).val = 2*i.val+1 := by
  change ((unequalFlowRankEquiv n).symm (.inr i)).val = _
  exact unequalFlowRankEquiv_symm_val _

private theorem greaterYFlowRankEquiv_symm_inr_val {n : ℕ} (j : Fin (n+1)) :
    ((greaterYFlowRankEquiv n).symm (.inr j)).val = 2*j.val := by
  change ((unequalFlowRankEquiv n).symm (.inl j)).val = _
  exact unequalFlowRankEquiv_symm_val _

theorem greaterYReverseEquiv_greaterYFlowRankEquiv (n : ℕ) (i : Fin (2*n+1)) :
    greaterYReverseEquiv n (greaterYFlowRankEquiv n i) = greaterYFlowRankEquiv n i.rev := by
  have h (k : Fin n ⊕ Fin (n+1)) :
      (greaterYFlowRankEquiv n).symm (greaterYReverseEquiv n k) =
        ((greaterYFlowRankEquiv n).symm k).rev := by
    apply Fin.ext
    cases k with
    | inl j =>
      have hj := j.isLt
      simp only [greaterYReverseEquiv_inl,greaterYFlowRankEquiv_symm_inl_val,Fin.val_rev]
      omega
    | inr j =>
      have hj := j.isLt
      simp only [greaterYReverseEquiv_inr,greaterYFlowRankEquiv_symm_inr_val,Fin.val_rev]
      omega
  apply (greaterYFlowRankEquiv n).symm.injective
  rw [h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- Each adjacent pair switches its upper and lower wall under orientation
reflection, so the weak source interlacing convention is preserved. -/
theorem greaterYInterlaces_reverseNegate_iff {n : ℕ} (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) :
    greaterYInterlaces (reverseNegateCoordinates Fin.revPerm x)
      (reverseNegateCoordinates Fin.revPerm y) ↔ greaterYInterlaces x y := by
  have h (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) (hxy : greaterYInterlaces x y) :
      greaterYInterlaces (reverseNegateCoordinates Fin.revPerm x)
        (reverseNegateCoordinates Fin.revPerm y) := by
    intro i
    simpa only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_castSucc,
      Fin.rev_succ,neg_le_neg_iff] using And.symm (hxy i.rev)
  refine ⟨fun hx => ?_,h x y⟩
  have h' := h _ _ hx
  rw [reverseNegateCoordinates_involutive Fin.revPerm Fin.rev_involutive x,
    reverseNegateCoordinates_involutive Fin.revPerm Fin.rev_involutive y] at h'
  exact h'

theorem strictMono_reverseNegate_iff {n : ℕ} (x : Fin n → ℝ) :
    StrictMono (reverseNegateCoordinates Fin.revPerm x) ↔ StrictMono x := by
  have h (v : Fin n → ℝ) (hv : StrictMono v) :
      StrictMono (reverseNegateCoordinates Fin.revPerm v) := by
    intro i j hij
    exact neg_lt_neg (hv (Fin.rev_lt_rev.mpr hij))
  refine ⟨fun hx => ?_,h x⟩
  have h' := h _ hx
  rwa [reverseNegateCoordinates_involutive Fin.revPerm Fin.rev_involutive x] at h'

theorem mem_rankedInteriorTerminal_reverseNegate_iff {n : ℕ} {I : Set ℝ}
    (z : (Fin n ⊕ Fin (n+1)) → ℝ) :
    reverseNegateCoordinates (greaterYReverseEquiv n) z ∈
      rankedInteriorTerminal (greaterYFlowRankEquiv n) ((fun r : ℝ => -r) ⁻¹' I) ↔
    z ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) I := by
  have hComp : reverseNegateCoordinates (greaterYReverseEquiv n) z ∘ greaterYFlowRankEquiv n =
      reverseNegateCoordinates Fin.revPerm (z ∘ greaterYFlowRankEquiv n) := by
    funext i
    simp only [Function.comp_apply,reverseNegateCoordinates,Fin.revPerm_apply,
      greaterYReverseEquiv_greaterYFlowRankEquiv]
  change (StrictMono (reverseNegateCoordinates (greaterYReverseEquiv n) z ∘ greaterYFlowRankEquiv n) ∧
        ∀ i, -((reverseNegateCoordinates (greaterYReverseEquiv n) z ∘ greaterYFlowRankEquiv n) i) ∈ I) ↔
    StrictMono (z ∘ greaterYFlowRankEquiv n) ∧ ∀ i, (z ∘ greaterYFlowRankEquiv n) i ∈ I
  rw [hComp]
  simp only [strictMono_reverseNegate_iff,reverseNegateCoordinates,Fin.revPerm_apply,neg_neg]
  refine and_congr_right fun _ => ⟨fun h i => ?_,fun h i => h i.rev⟩
  simpa only [Fin.rev_rev] using h i.rev

theorem measurePreserving_reverseNegateCoordinates {ι : Type*} [Fintype ι]
    (e : Equiv.Perm ι) :
    MeasurePreserving (reverseNegateCoordinates e) (volume : Measure (ι → ℝ)) volume := by
  have hPerm : MeasurePreserving (fun (x : ι → ℝ) i => x (e i)) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm using 1
    funext x i
    symm
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm x (e i)
  have hNeg : MeasurePreserving (fun (x : ι → ℝ) i => -x i) volume volume := by
    simpa only [← volume_pi] using measurePreserving_pi (fun _ : ι => (volume : Measure ℝ))
      (fun _ : ι => (volume : Measure ℝ)) (fun _ => Measure.measurePreserving_neg volume)
  exact hNeg.comp hPerm

/-- The upper-right source rank shift is complemented, with no ambiguous
diagonal equality because the row and column ranks are distinct. -/
theorem greaterYRankStep_rev {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    greaterYRankStep n i.rev j.rev = 1-greaterYRankStep n i j := by
  have hrev : i.rev.val < j.rev.val ↔ ¬ i.val < j.val := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  change (if i.rev.val < j.rev.val then (1 : ℝ) else 0) = 1-(if i.val < j.val then 1 else 0)
  by_cases hij : i.val < j.val
  · have h : ¬ i.rev.val < j.rev.val := fun ht => hrev.mp ht hij
    simp only [ite_eq_right h,ite_eq_left hij,sub_self]
  · simp only [ite_eq_left (hrev.mpr hij),ite_eq_right hij,sub_zero]

namespace Reflection

/-- Actual two-wall reflectors with both moving Y walls reverse their
incidence, exchange the two increasing pushes, and negate the path. -/
def TwoWallSolution.reverseGreaterY {n : ℕ} {z : Fin n → C(ℝ≥0,ℝ)}
    {y : Fin (n+1) → C(ℝ≥0,ℝ)} (S : ∀ i, TwoWallSolution (z i) (y i.castSucc) (y i.succ))
    (i : Fin n) :
    TwoWallSolution (-(z i.rev)) (-(y i.castSucc.rev)) (-(y i.succ.rev)) := by
  let T := (S i.rev).negate
  refine { T with lower_bound := ?_,upper_bound := ?_,lower_contact := ?_,upper_contact := ?_ }
  · simpa only [Fin.rev_castSucc] using T.lower_bound
  · simpa only [Fin.rev_succ] using T.upper_bound
  · simpa only [Fin.rev_castSucc] using T.lower_contact
  · simpa only [Fin.rev_succ] using T.upper_contact

@[simp] theorem TwoWallSolution.reverseGreaterY_path {n : ℕ} {z : Fin n → C(ℝ≥0,ℝ)}
    {y : Fin (n+1) → C(ℝ≥0,ℝ)} (S : ∀ i, TwoWallSolution (z i) (y i.castSucc) (y i.succ))
    (i : Fin n) : (TwoWallSolution.reverseGreaterY S i).path = -(S i.rev).path := rfl

@[simp] theorem TwoWallSolution.reverseGreaterY_lowerPush {n : ℕ} {z : Fin n → C(ℝ≥0,ℝ)}
    {y : Fin (n+1) → C(ℝ≥0,ℝ)} (S : ∀ i, TwoWallSolution (z i) (y i.castSucc) (y i.succ))
    (i : Fin n) : (TwoWallSolution.reverseGreaterY S i).lowerPush = (S i.rev).upperPush := rfl

@[simp] theorem TwoWallSolution.reverseGreaterY_upperPush {n : ℕ} {z : Fin n → C(ℝ≥0,ℝ)}
    {y : Fin (n+1) → C(ℝ≥0,ℝ)} (S : ∀ i, TwoWallSolution (z i) (y i.castSucc) (y i.succ))
    (i : Fin n) : (TwoWallSolution.reverseGreaterY S i).upperPush = (S i.rev).lowerPush := rfl

end Reflection

namespace Stochastic.ScalarStartLaw

/-- Negating coordinates and reversing their order preserves the actual
first-collision clock, including equality at the terminal observation. -/
theorem reflectedFirstCollisionTime_reverseNegate {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) (hXc : Continuous (fun t => X t ω)) :
    reflectedFirstCollisionTime (fun t η => reverseNegateCoordinates Fin.revPerm (X t η)) ω =
      reflectedFirstCollisionTime X ω := by
  let Y (t : ℝ≥0) (η : Ω) := reverseNegateCoordinates Fin.revPerm (X t η)
  have hYc : Continuous (fun t => Y t ω) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply (Fin.revPerm i)).comp hXc).neg
  have hInj (s : ℝ≥0) (η : Ω) : Injective (Y s η) ↔ Injective (X s η) := by
    constructor
    · intro h i j hij
      apply Fin.rev_injective
      apply h
      simp only [Y,reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_rev,hij]
    · intro h i j hij
      exact Fin.rev_injective (h (neg_injective hij))
  have hEvent (t : ℝ≥0) : collisionEvent Y t = collisionEvent X t := by
    ext η
    simp only [collisionEvent,mem_ofPred_eq,hInj]
  apply le_antisymm
  · by_contra! h
    rcases WithTop.ne_top_iff_exists.mp h.ne_top with ⟨t,ht⟩
    have h' : (t : WithTop ℝ≥0) < reflectedFirstCollisionTime Y ω := ht ▸ h
    have h'' := (lt_reflectedFirstCollisionTime_iff_of_continuous Y t ω hYc).mp h'
    rw [hEvent t] at h''
    exact lt_irrefl _ (ht ▸ (lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hXc).mpr h'')
  · by_contra! h
    rcases WithTop.ne_top_iff_exists.mp h.ne_top with ⟨t,ht⟩
    have h' : (t : WithTop ℝ≥0) < reflectedFirstCollisionTime X ω := ht ▸ h
    have h'' := (lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hXc).mp h'
    rw [← hEvent t] at h''
    exact lt_irrefl _ (ht ▸ (lt_reflectedFirstCollisionTime_iff_of_continuous Y t ω hYc).mpr h'')

/-- The literal full absorbed CDF reflects by complementation when the
terminal threshold has no atom. Endpoint absorption remains in the law. -/
theorem reflectedAbsorbedCDF_eq_one_sub_of_no_atom
    (μ : Measure EReal) [IsProbabilityMeasure μ] (z : EReal) (hAtom : μ {z} = 0) :
    (μ.map (fun y => -y)).real (Iic (-z)) = 1 - μ.real (Iic z) := by
  have hPre : (fun y : EReal => -y) ⁻¹' Iic (-z) = Ici z := by
    ext y
    exact EReal.neg_le_neg_iff
  have h := scalar_measureReal_Iic_add_Ici_of_no_atom μ z measurableSet_Ici hAtom
  rw [measureReal_def,Measure.map_apply measurable_neg measurableSet_Iic,hPre,← measureReal_def]
  linarith only [h]

/-- Orientation reflection of the genuine normalized D flow takes the
negative terminal derivative, precisely the sign of the C entry. -/
theorem deriv_normalizedD_reverseNegate (D : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (x z : ℝ)
    (h : DifferentiableAt ℝ (fun y => D x y / m y) z) :
    deriv (fun y => D x (-y) / m (-y)) (-z) = -deriv (fun y => D x y / m y) z := by
  have hD := h.hasDerivAt
  have hg : HasDerivAt (fun s : ℝ => -s) (-1) (-z) := (hasDerivAt_id (-z)).neg
  have hAt : HasDerivAt (fun y => D x y / m y) (deriv (fun y => D x y / m y) z) (-(-z)) :=
    by simpa only [neg_neg] using hD
  simpa only [Function.comp_def,neg_neg,mul_neg,mul_one] using (hAt.comp (-z) hg).deriv

/-- Simultaneous orientation reflection of starts and targets preserves the
greater-Y determinant. A and D are carried over unchanged, while the two
off-diagonal signs cancel by diagonal conjugation. -/
theorem closedGreaterYBlock_det_reverseNegate {n : ℕ}
    (p U C D : ℝ → ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ)
    (x z : (Fin n ⊕ Fin (n+1)) → ℝ) :
    (closedProductBlockMatrix (greaterYRankStep n)
      (fun t x z => p t (-x) (-z)) (fun t x z => 1-U t (-x) (-z))
      (fun t x z => -C t (-x) (-z)) (fun t x z => D t (-x) (-z)) (fun z => m (-z)) t
      (reverseNegateCoordinates (greaterYReverseEquiv n) x)
      (reverseNegateCoordinates (greaterYReverseEquiv n) z)).det =
      (closedProductBlockMatrix (greaterYRankStep n) p U C D m t x z).det := by
  classical
  let e := greaterYReverseEquiv n
  let M := closedProductBlockMatrix (greaterYRankStep n) p U C D m t x z
  let Mr := closedProductBlockMatrix (greaterYRankStep n)
    (fun t x z => p t (-x) (-z)) (fun t x z => 1-U t (-x) (-z))
    (fun t x z => -C t (-x) (-z)) (fun t x z => D t (-x) (-z)) (fun z => m (-z)) t
    (reverseNegateCoordinates e x) (reverseNegateCoordinates e z)
  let s : Fin n ⊕ Fin (n+1) → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let S := diagonal s
  have hS : S*S = 1 := by
    change diagonal s * diagonal s = _
    rw [diagonal_mul_diagonal]
    have h (i : Fin n ⊕ Fin (n+1)) : s i*s i = 1 := by cases i <;> simp [s]
    rw [show (fun i => s i * s i) = (fun _ => 1) from funext h,diagonal_one]
  have hMat : Mr.submatrix e e = S*M*S := by
    ext i j
    change (Mr.submatrix e e) i j = (diagonal s * M * diagonal s) i j
    rw [mul_diagonal,diagonal_mul]
    cases i <;> cases j <;>
      simp [Mr,M,e,s,closedProductBlockMatrix,reverseNegateCoordinates,greaterYRankStep_rev]
    ring
  change Mr.det = M.det
  rw [← det_submatrix_equiv_self e Mr,hMat,det_mul,det_mul]
  have hd : S.det * S.det = 1 := by rw [← det_mul,hS,det_one]
  calc
    S.det * M.det * S.det = (S.det * S.det) * M.det := by ring
    _ = M.det := by rw [hd,one_mul]

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
