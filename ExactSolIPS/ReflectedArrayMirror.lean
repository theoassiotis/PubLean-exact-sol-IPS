module

public import ExactSolIPS.ReflectedArrayDensity
public import ExactSolIPS.RightPrimitiveMirror

/-!
Physical sign reflection and row reversal of the triangular Lebesgue array
in (46). The asymmetric strict/weak edges are exchanged exactly and agree
with the original convention only off the coordinate-contact planes. Those
planes have zero physical product measure. The actual signed density (45)
is preserved by an explicit change of variables: column reversal cancels
its triangular prefactor sign. No positivity or probability normalization
is inferred, and no reflected transition process is postulated.
-/

@[expose] public section
open MeasureTheory Set Matrix
open scoped BigOperators Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Rowwise reversal of the physical triangular sites. -/
def reflectedSiteMirror (N : ℕ) : ReflectedArraySite N ≃ ReflectedArraySite N where
  toFun a := ⟨a.1, a.2.rev⟩
  invFun a := ⟨a.1, a.2.rev⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

/-- Spatial sign change and reversal within every row. -/
def reflectedArrayMirror {N : ℕ} (A : ReflectedArray N) : ReflectedArray N :=
  fun a => -A (reflectedSiteMirror N a)

@[simp] theorem reflectedArrayMirror_apply {N : ℕ} (A : ReflectedArray N)
    (r : Fin N) (c : Fin (r.val + 1)) :
    reflectedArrayMirror A ⟨r,c⟩ = -A ⟨r,c.rev⟩ := rfl

@[simp] theorem reflectedArrayMirror_involutive {N : ℕ} (A : ReflectedArray N) :
    reflectedArrayMirror (reflectedArrayMirror A) = A := by
  funext a
  cases a
  simp

/-- Reflection exchanges the two physically observed edges. -/
@[simp] theorem reflectedArrayEdge_mirror_up {N : ℕ} (A : ReflectedArray N) (j : Fin N) :
    reflectedArrayEdge .up (reflectedArrayMirror A) j = -reflectedArrayEdge .down A j := by
  simp [reflectedArrayEdge]

@[simp] theorem reflectedArrayEdge_mirror_down {N : ℕ} (A : ReflectedArray N) (j : Fin N) :
    reflectedArrayEdge .down (reflectedArrayMirror A) j = -reflectedArrayEdge .up A j := by
  simp [reflectedArrayEdge]

theorem reflectedArrayRow_mirror {N m : ℕ} (A : ReflectedArray N)
    (hm : 0 < m) (hmN : m ≤ N) (j : Fin m) :
    reflectedArrayRow (reflectedArrayMirror A) m j = -reflectedArrayRow A m j.rev := by
  simp only [reflectedArrayRow, reflectedArrayEntry]
  have hr : m-1 < N := by omega
  have hsize : m-1+1 = m := by omega
  simp only [hr, hsize, j.isLt, j.rev.isLt, and_self, dite_true]
  simp only [reflectedArrayMirror_apply]
  congr 1
  congr 1
  apply congrArg (Sigma.mk (⟨m-1, hr⟩ : Fin N))
  apply Fin.ext
  simp [Fin.val_rev, hsize]

@[simp] theorem reflectedArrayTop_mirror {N : ℕ} (A : ReflectedArray N) (j : Fin N) :
    reflectedArrayTop (reflectedArrayMirror A) j = -reflectedArrayTop A j.rev := by
  exact reflectedArrayRow_mirror A (by have := j.isLt; omega) le_rfl j

/-- The top determinant acquires exactly the reversal signature. -/
theorem det_reflectedArrayTop_mirror {N : ℕ} (f : Fin N → ℝ → ℝ)
    (A : ReflectedArray N) :
    (Matrix.of (fun i j => f i (reflectedArrayTop (reflectedArrayMirror A) j))).det =
    (-1 : ℝ)^(N*(N-1)/2) *
      (Matrix.of (fun i j => f i (-reflectedArrayTop A j))).det := by
  simpa only [Matrix.submatrix, Matrix.of_apply, id_eq, Fin.revPerm_apply,
    reflectedArrayTop_mirror] using det_reverse_columns N
      (Matrix.of (fun i j => f i (-reflectedArrayTop A j)))

/-- Reflection swaps the strict and weak side of every adjacent-row link. -/
theorem twoRowInterlaces_mirror_iff {n : ℕ} (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) :
    TwoRowInterlaces (fun i => -x i.rev) (fun j => -y j.rev) ↔
      ∀ i, y i.castSucc ≤ x i ∧ x i < y i.succ := by
  constructor
  · intro h i
    have hi := h i.rev
    simpa only [Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ, neg_lt_neg_iff,
      neg_le_neg_iff, and_comm] using hi
  · intro h i
    have hi := h i.rev
    simpa only [Fin.rev_castSucc, Fin.rev_succ, neg_lt_neg_iff,
      neg_le_neg_iff, and_comm] using hi

/-- Away from contact planes the half-open conventions agree. -/
theorem twoRowInterlaces_mirror_iff_of_noContacts {n : ℕ}
    (x : Fin n → ℝ) (y : Fin (n+1) → ℝ)
    (h₀ : ∀ i, y i.castSucc ≠ x i) (h₁ : ∀ i, x i ≠ y i.succ) :
    TwoRowInterlaces (fun i => -x i.rev) (fun j => -y j.rev) ↔ TwoRowInterlaces x y := by
  rw [twoRowInterlaces_mirror_iff]
  unfold TwoRowInterlaces
  exact forall_congr' fun i => and_congr (le_iff_lt_or_eq.trans (or_iff_left (h₀ i)))
    (lt_iff_le_and_ne.trans (and_iff_left (h₁ i)))

/-- Lebesgue reflection on the actual physical scalar interval. -/
theorem Interval.measurePreserving_neg_mirror (I : Interval) :
    MeasurePreserving (fun u : ℝ => -u) (volume.restrict I.carrier)
      (volume.restrict I.mirror.carrier) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    I.mirror.measurableSet_carrier
  have hs : (fun u : ℝ => -u) ⁻¹' I.mirror.carrier = I.carrier := by
    ext u
    exact I.neg_mem_mirror_carrier u
  rwa [hs] at h

/-- No Jacobian or factorial is introduced by mirroring the physical array. -/
theorem measurePreserving_reflectedArrayMirror (I : Interval) (N : ℕ) :
    MeasurePreserving (reflectedArrayMirror (N := N))
      (reflectedArrayReference I N) (reflectedArrayReference I.mirror N) := by
  have hr := measurePreserving_piCongrLeft
    (fun _ : ReflectedArraySite N => volume.restrict I.carrier) (reflectedSiteMirror N)
  have hn := measurePreserving_pi
    (fun _ : ReflectedArraySite N => volume.restrict I.carrier)
    (fun _ : ReflectedArraySite N => volume.restrict I.mirror.carrier)
    (fun _ => I.measurePreserving_neg_mirror)
  have h := hn.comp hr
  convert h using 1
  funext A a
  cases a
  simp [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, reflectedSiteMirror, reflectedArrayMirror]
  all_goals rfl

/-- The mirror exchanges physical carriers exactly, including unbounded endpoints. -/
theorem reflectedArrayMirror_physical_iff (I : Interval) {N : ℕ} (A : ReflectedArray N) :
    (∀ a, reflectedArrayMirror A a ∈ I.mirror.carrier) ↔ (∀ a, A a ∈ I.carrier) := by
  simp only [reflectedArrayMirror, I.neg_mem_mirror_carrier]
  constructor
  · intro h a
    simpa [reflectedSiteMirror] using h ((reflectedSiteMirror N) a)
  · intro h a
    exact h _

/-- Measurability of avoiding all coordinate-contact hyperplanes. -/
theorem measurableSet_reflectedArray_injective {N : ℕ} :
    MeasurableSet {A : ReflectedArray N | Function.Injective A} := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private theorem mirror_measurableSet_injective_fin (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | Function.Injective y} := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- Diffuse finite products give zero mass to coordinate-contact planes.
The induction is the elementary product-measure proof; no chamber formula is assumed. -/
theorem ae_injective_pi_fin_real (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ => μ), Function.Injective y := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun y => Function.injective_of_subsingleton y
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂μ.prod (Measure.pi (fun _ => μ)),
        Function.Injective (e.symm p) := by
      apply (Measure.ae_prod_iff_ae_ae
        ((mirror_measurableSet_injective_fin (n + 1)).preimage e.symm.measurable)).mpr
      apply Filter.Eventually.of_forall
      intro a
      filter_upwards [ih, Filter.eventually_all.mpr
        (fun i : Fin n => Measure.ae_eval_ne (fun _ => μ) i a)] with y hy hne
      have hc : Function.Injective (Fin.cons a y) := by
        apply Fin.cons_injective_iff.mpr
        refine ⟨?_, hy⟩
        rintro ⟨i, hi⟩
        exact hne i hi
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero] using hc
    have h := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ) 0).quasiMeasurePreserving.ae hp
    change ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => μ),
      Function.Injective (e.symm (e x)) at h
    simpa only [MeasurableEquiv.symm_apply_apply] using h

/-- All distinct physical array sites have distinct coordinates almost everywhere. -/
theorem reflectedArray_ae_injective (I : Interval) (N : ℕ) :
    ∀ᵐ A ∂reflectedArrayReference I N, Function.Injective A := by
  let e := Fintype.equivFin (ReflectedArraySite N)
  have hp := (measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card (ReflectedArraySite N)) => volume.restrict I.carrier) e)
  have h := hp.quasiMeasurePreserving.ae
    (ae_injective_pi_fin_real (volume.restrict I.carrier) _)
  filter_upwards [h] with A hA
  intro a b hab
  have ha := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (Fintype.card (ReflectedArraySite N)) => ℝ) e A a
  have hb := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (Fintype.card (ReflectedArraySite N)) => ℝ) e A b
  apply e.injective
  apply hA
  rwa [ha, hb]

/-- Coordinate contacts between consecutive physical rows are impossible in an
injective array. -/
theorem reflectedArrayRow_ne_next_of_injective {N m : ℕ} (A : ReflectedArray N)
    (hA : Function.Injective A) (hm : 0 < m) (hmN : m < N)
    (i : Fin m) (j : Fin (m+1)) :
    reflectedArrayRow A m i ≠ reflectedArrayRow A (m+1) j := by
  have hr : m-1 < N := by omega
  have hs : m-1+1 = m := by omega
  simp only [reflectedArrayRow, reflectedArrayEntry, hr, hmN, hs, i.isLt, j.isLt,
    Nat.add_sub_cancel, and_self, dite_true]
  intro h
  have he := congrArg (fun a : ReflectedArraySite N => a.1.val) (hA h)
  change m-1 = m at he
  omega

/-- Exact reflection of interlacing away from contact planes. This is not
asserted on the contact planes themselves. -/
theorem reflectedArrayInterlaces_mirror_iff_of_injective {N : ℕ} (A : ReflectedArray N)
    (hA : Function.Injective A) :
    ReflectedArrayInterlaces (reflectedArrayMirror A) ↔ ReflectedArrayInterlaces A := by
  unfold ReflectedArrayInterlaces
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  apply forall_congr'
  intro hmN
  have hr : reflectedArrayRow (reflectedArrayMirror A) m =
      fun j => -reflectedArrayRow A m j.rev := by
    funext j
    exact reflectedArrayRow_mirror A hm (by omega) j
  have hs : reflectedArrayRow (reflectedArrayMirror A) (m+1) =
      fun j => -reflectedArrayRow A (m+1) j.rev := by
    funext j
    exact reflectedArrayRow_mirror A (by omega) hmN j
  rw [hr, hs]
  apply twoRowInterlaces_mirror_iff_of_noContacts
  · intro i
    exact (reflectedArrayRow_ne_next_of_injective A hA hm hmN i i.castSucc).symm
  · intro i
    exact reflectedArrayRow_ne_next_of_injective A hA hm hmN i i.succ

/-- The source half-open support is mirrored only almost everywhere. -/
theorem reflectedArraySupport_mirror_ae (I : Interval) (N : ℕ) :
    ∀ᵐ A ∂reflectedArrayReference I N,
      ReflectedArraySupport I.mirror (reflectedArrayMirror A) ↔ ReflectedArraySupport I A := by
  filter_upwards [reflectedArray_ae_injective I N] with A hA
  exact and_congr (reflectedArrayMirror_physical_iff I A)
    (reflectedArrayInterlaces_mirror_iff_of_injective A hA)

/-- Generic signed top determinant reflection, with no positivity assertion. -/
theorem reflectedArrayDeterminantDensity_mirror_ae (I : Interval) {N : ℕ}
    (f : Fin N → ℝ → ℝ) :
    ∀ᵐ A ∂reflectedArrayReference I N,
      reflectedArrayDeterminantDensity I.mirror f (reflectedArrayMirror A) =
      (-1 : ℝ)^(N*(N-1)/2) *
        reflectedArrayDeterminantDensity I (fun i u => f i (-u)) A := by
  filter_upwards [reflectedArraySupport_mirror_ae I N] with A hA
  unfold reflectedArrayDeterminantDensity
  rw [hA]
  split_ifs with hs
  · exact det_reflectedArrayTop_mirror f A
  · simp

/-- The involution as a measurable equivalence, for exact change of variables. -/
def reflectedArrayMirrorEquiv (N : ℕ) : ReflectedArray N ≃ᵐ ReflectedArray N where
  toFun := reflectedArrayMirror
  invFun := reflectedArrayMirror
  left_inv := reflectedArrayMirror_involutive
  right_inv := reflectedArrayMirror_involutive
  measurable_toFun := measurable_pi_iff.mpr fun a =>
    (measurable_pi_apply (reflectedSiteMirror N a)).neg
  measurable_invFun := measurable_pi_iff.mpr fun a =>
    (measurable_pi_apply (reflectedSiteMirror N a)).neg

/-- Exact change of variables for all real integrands, with Mathlib's total
Bochner integral convention. Integrability equivalence is stated separately. -/
theorem integral_reflectedArrayMirror (I : Interval) {N : ℕ}
    (g : ReflectedArray N → ℝ) :
    (∫ A, g (reflectedArrayMirror A) ∂reflectedArrayReference I N) =
      ∫ A, g A ∂reflectedArrayReference I.mirror N :=
  (measurePreserving_reflectedArrayMirror I N).integral_comp
    (reflectedArrayMirrorEquiv N).measurableEmbedding g

theorem integrable_reflectedArrayMirror_iff (I : Interval) {N : ℕ}
    (g : ReflectedArray N → ℝ) :
    Integrable (fun A => g (reflectedArrayMirror A)) (reflectedArrayReference I N) ↔
      Integrable g (reflectedArrayReference I.mirror N) :=
  (measurePreserving_reflectedArrayMirror I N).integrable_comp_emb
    (reflectedArrayMirrorEquiv N).measurableEmbedding

/-- In the actual signed density (45), top-column reversal cancels the
triangular sign already present in the prefactor. Only the displayed
exponential remains; the terminal functions retain their actual definition. -/
theorem reflectedArrayDensity_mirror_ae {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) :
    ∀ᵐ A ∂reflectedArrayReference I.mirror N,
      reflectedArrayDensity p x t (reflectedArrayMirror A) =
      Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k) *
      reflectedArrayDeterminantDensity I.mirror
        (fun i u => reflectedArrayTerminalFunctions p x t i (-u)) A := by
  have h := reflectedArrayDeterminantDensity_mirror_ae I.mirror
    (reflectedArrayTerminalFunctions p x t)
  simp only [Interval.mirror_mirror] at h
  filter_upwards [h] with A hA
  simp only [reflectedArrayDensity, reflectedArrayPrefactor, hA]
  rcases neg_one_pow_eq_or ℝ (N*(N-1)/2) with hs | hs <;> rw [hs] <;> ring

/-- Source (46) can therefore be mirrored inside an arbitrary finite-array
observable integral. This preserves the signed density and imposes no
unproved positivity or probability normalization. -/
theorem integral_reflectedArrayDensity_mirror {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (g : ReflectedArray N → ℝ) :
    (∫ A, g A * reflectedArrayDensity p x t A ∂reflectedArrayReference I N) =
      Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k) *
      ∫ A, g (reflectedArrayMirror A) *
        reflectedArrayDeterminantDensity I.mirror
          (fun i u => reflectedArrayTerminalFunctions p x t i (-u)) A
        ∂reflectedArrayReference I.mirror N := by
  have h := integral_reflectedArrayMirror I.mirror
    (fun A => g A * reflectedArrayDensity p x t A)
  simp only [Interval.mirror_mirror] at h
  rw [← h]
  calc
    _ = ∫ A, Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k) *
        (g (reflectedArrayMirror A) * reflectedArrayDeterminantDensity I.mirror
          (fun i u => reflectedArrayTerminalFunctions p x t i (-u)) A)
        ∂reflectedArrayReference I.mirror N := by
      apply integral_congr_ae
      filter_upwards [reflectedArrayDensity_mirror_ae p x t] with A hA
      rw [hA]
      ring
    _ = _ := integral_const_mul _ _

/-- Row order is preserved because both the coordinates and their indices
are reversed. This statement includes tied rows. -/
theorem reflectedArrayOrdered_mirror_iff {N : ℕ} (A : ReflectedArray N) :
    ReflectedArrayOrdered (reflectedArrayMirror A) ↔ ReflectedArrayOrdered A := by
  have hforward : ∀ B : ReflectedArray N, ReflectedArrayOrdered B →
      ReflectedArrayOrdered (reflectedArrayMirror B) := by
    intro B hB r i j hij
    simp only [reflectedArrayMirror_apply, neg_le_neg_iff]
    exact hB r (Fin.rev_le_rev.mpr hij)
  constructor
  · intro h
    simpa only [reflectedArrayMirror_involutive] using hforward _ h
  · exact hforward A

/-- The exact weak right-edge event becomes the weak left-edge event at
negated thresholds, with no null-set modification of the event. -/
theorem reflectedEdgeConstraint_up_mirror {N M : ℕ} (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) (A : ReflectedArray N) :
    reflectedArrayEdge .up A ∈ reflectedEdgeConstraint .up n z ↔
      reflectedArrayEdge .down (reflectedArrayMirror A) ∈
        reflectedEdgeConstraint .down n (fun j => -z j) := by
  simp only [reflectedEdgeConstraint, mem_ofPred_eq, reflectedArrayEdge_mirror_down,
    neg_le_neg_iff]

/-- The companion left-edge event becomes a right-edge event. -/
theorem reflectedEdgeConstraint_down_mirror {N M : ℕ} (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) (A : ReflectedArray N) :
    reflectedArrayEdge .down A ∈ reflectedEdgeConstraint .down n z ↔
      reflectedArrayEdge .up (reflectedArrayMirror A) ∈
        reflectedEdgeConstraint .up n (fun j => -z j) := by
  simp only [reflectedEdgeConstraint, mem_ofPred_eq, reflectedArrayEdge_mirror_up,
    neg_le_neg_iff]

end
end ExactSolIPS
