module

public import ExactSolIPS.Section6InverseFibre
public import Mathlib.Topology.TietzeExtension

/-! The differential inverse of the explicit right-edge uniform link, Lemma 6.6. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section

/-- Apply the first-coordinate derivatives in the proof of Lemma 6.6. The
result is the retained fibre with the fixed first coordinate inserted in the test. -/
theorem section6UnnormalizedFibre_peel {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℝ) (hf : Continuous f)
    (x : Fin N → ℝ) (s : ℝ) (hs : StrictMono (Fin.cons (α := fun _ => ℝ) s x)) :
    (-1 : ℝ) ^ N * iteratedDeriv N
      (fun u => section6UnnormalizedFibre f (Fin.cons (α := fun _ => ℝ) u x)) s =
      section6UnnormalizedFibre (fun w => f (Fin.cons (α := fun _ => ℝ) s w)) x := by
  let b : Fin N → ReflectedArray N → ℝ := fun i A => A ⟨i, 0⟩
  let F : ℝ → ReflectedArray N → ℝ := fun u A =>
    f (Fin.cons (α := fun _ => ℝ) u (reflectedArrayEdge .up A))
  let bs := section6ColumnBounds N b
  obtain ⟨K, hK, hGK⟩ := section6FibreSet_subset_compact x
  have hb : ∀ c ∈ bs, Continuous c := by
    intro c hc
    obtain ⟨i, rfl⟩ := mem_range_of_mem_section6ColumnBounds N b hc
    exact continuous_apply _
  have hF : Continuous (uncurry F) := hf.comp (continuous_finCons continuous_fst
    ((continuous_section6ArrayEdge N).comp continuous_snd))
  have hLeft : ∀ᶠ u in 𝓝 s, ∀ i : Fin N, i.val = 0 → u ≤ x i := by
    cases N with
    | zero => exact Eventually.of_forall fun u i => Fin.elim0 i
    | succ n =>
      have h : s < x 0 := hs (show (0 : Fin (n + 2)) < (0 : Fin (n + 1)).succ from by
        exact Nat.zero_lt_one)
      filter_upwards [Iio_mem_nhds h] with u hu i hi
      have hi' : i = 0 := Fin.ext hi
      exact hi' ▸ hu.le
  have hEq : (fun u => section6UnnormalizedFibre f (Fin.cons (α := fun _ => ℝ) u x)) =ᶠ[𝓝 s]
      (fun u => ∫ B in section6FibreSet x, section6NestedLowerIntegral bs F u B
        ∂Measure.pi (section6TopPinnedFactor x)) :=
    hLeft.mono fun u hu => section6UnnormalizedFibre_cons f hf x u hu
  rw [hEq.iteratedDeriv_eq]
  have h := iteratedDeriv_section6NestedLowerIntegral_integral
    (μ := Measure.pi (section6TopPinnedFactor x)) (measurableSet_section6FibreSet x) hGK hK bs hb hF s
  have hLen : bs.length = N := length_section6ColumnBounds N b
  rw [hLen] at h
  exact h

private theorem coordinateDerivativeProduct_cons {N : ℕ} (m : Fin (N + 1) → ℕ)
    (g : (Fin (N + 1) → ℝ) → ℝ) (s : ℝ) (k : ℕ) (x : Fin N → ℝ) :
    coordinateDerivativeProduct m (k + 1) g (Fin.cons (α := fun _ => ℝ) s x) =
      coordinateDerivativeProduct (fun j => m j.succ) k
        (fun w => iteratedDeriv (m 0) (fun u => g (Fin.cons (α := fun _ => ℝ) u w)) s) x := by
  induction k generalizing x with
  | zero =>
    simp only [coordinateDerivativeProduct, dite_eq_left (Nat.succ_pos N)]
    change iteratedDeriv (m 0) (fun u => g (update (Fin.cons (α := fun _ => ℝ) s x) 0 u)) s = _
    simp only [Fin.update_cons_zero]
  | succ k ih =>
    by_cases hk : k < N
    · conv_lhs => rw [coordinateDerivativeProduct, dite_eq_left (Nat.succ_lt_succ hk)]
      conv_rhs => rw [coordinateDerivativeProduct, dite_eq_left hk]
      let i : Fin N := ⟨k, hk⟩
      change iteratedDeriv (m i.succ) (fun u => coordinateDerivativeProduct m (k + 1) g
          (update (Fin.cons (α := fun _ => ℝ) s x) i.succ u)) (x i) = _
      simp_rw [← Fin.cons_update, ih]
      rfl
    · conv_lhs => rw [coordinateDerivativeProduct, dite_eq_right (by omega : ¬ k + 1 < N + 1)]
      conv_rhs => rw [coordinateDerivativeProduct, dite_eq_right hk]
      exact ih x

private theorem section6UnnormalizedFibre_zero (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    section6UnnormalizedFibre f x = f x := by
  have hSet : section6FibreSet x = univ := by
    ext A
    simp only [section6FibreSet, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨fun m _ hm => (Nat.not_lt_zero m hm).elim, Subsingleton.elim _ _⟩
  have hμ : Measure.pi (section6TopPinnedFactor x) univ = 1 := by
    let _ : IsEmpty (ReflectedArraySite 0) := ⟨fun a => Fin.elim0 a.1⟩
    rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  have hFun : (fun A : ReflectedArray 0 => f (reflectedArrayEdge .up A)) = fun _ => f x := by
    funext A
    exact congrArg f (Subsingleton.elim _ _)
  unfold section6UnnormalizedFibre
  rw [hSet, Measure.restrict_univ, hFun, integral_const]
  simp [Measure.real, hμ]

private theorem section6NegativeDerivatives_unnormalizedFibre (I : Interval) {N : ℕ}
    (f : (Fin N → ℝ) → ℝ) (hf : Continuous f) (x : Fin N → ℝ) (hx : strictChamber I x) :
    (-1 : ℝ) ^ (∑ i : Fin N, rightEdgeDerivativeOrders i) *
      coordinateDerivativeProduct rightEdgeDerivativeOrders N (section6UnnormalizedFibre f) x = f x := by
  induction N with
  | zero => simpa [coordinateDerivativeProduct] using section6UnnormalizedFibre_zero f x
  | succ N ih =>
    let s := x 0
    let w := Fin.tail x
    have hxEq : Fin.cons (α := fun _ => ℝ) s w = x := Fin.cons_self_tail x
    let U : Set (Fin N → ℝ) := {y | strictChamber I (Fin.cons (α := fun _ => ℝ) s y)}
    have hU : IsOpen U := (isOpen_strictChamber I (N + 1)).preimage
      (continuous_finCons continuous_const continuous_id)
    have hw : w ∈ U := by change strictChamber I (Fin.cons (α := fun _ => ℝ) s w); rw [hxEq]; exact hx
    have hw' : strictChamber I w := ⟨fun i => hx.1 i.succ,
      fun a b hab => hx.2 (Fin.succ_lt_succ_iff.mpr hab)⟩
    have h₀ : rightEdgeDerivativeOrders (0 : Fin (N + 1)) = N := by
      simp [rightEdgeDerivativeOrders]
    have h₁ : (fun j : Fin N => rightEdgeDerivativeOrders j.succ) = rightEdgeDerivativeOrders := by
      funext j
      have := j.isLt
      simp only [rightEdgeDerivativeOrders, Fin.val_succ]
      omega
    let P := fun y : Fin N → ℝ => iteratedDeriv N
      (fun u => section6UnnormalizedFibre f (Fin.cons (α := fun _ => ℝ) u y)) s
    let f₀ := fun y : Fin N → ℝ => f (Fin.cons (α := fun _ => ℝ) s y)
    have hf₀ : Continuous f₀ := hf.comp (continuous_finCons continuous_const continuous_id)
    have hEq : EqOn (fun y => (-1 : ℝ) ^ N * P y) (section6UnnormalizedFibre f₀) U := by
      intro y hy
      exact section6UnnormalizedFibre_peel f hf y s hy.2
    rw [← hxEq, Fin.sum_univ_succ, h₀, h₁, coordinateDerivativeProduct_cons, h₀, h₁, pow_add]
    change (-1 : ℝ) ^ N * (-1) ^ (∑ i : Fin N, rightEdgeDerivativeOrders i) *
      coordinateDerivativeProduct rightEdgeDerivativeOrders N P w = f₀ w
    rw [mul_comm ((-1 : ℝ) ^ N), mul_assoc, ← coordinateDerivativeProduct_const_mul,
      coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders hU hEq N hw]
    exact ih f₀ hf₀ w hw'

/-- The right-edge projection of the uniform fibre specified by (103). -/
def section6UniformRightEdge {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  section6FibreNormalizer N / vandermonde x * section6UnnormalizedFibre f x

private theorem section6RightEdgeInverse_uniformRightEdge_of_continuous {I : Interval} {N : ℕ}
    (f : (Fin N → ℝ) → ℝ) (hf : Continuous f) (x : Fin N → ℝ) (hx : strictChamber I x) :
    section6RightEdgeInverse (section6UniformRightEdge f) x = f x := by
  have hEq : EqOn (fun z => section6UniformRightEdge f z * vandermonde z)
      (fun z => section6FibreNormalizer N * section6UnnormalizedFibre f z) {z | strictChamber I z} := by
    intro z hz
    change (section6FibreNormalizer N / vandermonde z * section6UnnormalizedFibre f z) *
      vandermonde z = section6FibreNormalizer N * section6UnnormalizedFibre f z
    field_simp [(vandermonde_pos_of_strictMono hz.2).ne']
  unfold section6RightEdgeInverse section6NormalizedNegativeDerivatives
  rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders (isOpen_strictChamber I N) hEq N hx,
    coordinateDerivativeProduct_const_mul, ← mul_assoc, div_mul_cancel₀ _ (section6FibreNormalizer_pos N).ne']
  exact section6NegativeDerivatives_unnormalizedFibre I f hf x hx

private theorem section6Array_mem_Icc_of_top {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) {a b : ℝ}
    (hTop : ∀ i, reflectedArrayTop A i ∈ Icc a b) (u : ReflectedArraySite N) :
    A u ∈ Icc a b := by
  have hRows (m : ℕ) (hm : m ≤ N) : ∀ i, reflectedArrayRow A m i ∈ Icc a b := by
    apply Nat.decreasingInduction (motive := fun m _ => ∀ i, reflectedArrayRow A m i ∈ Icc a b)
      (n := N) ?_ hTop hm
    intro k hk ih i
    by_cases hk₀ : k = 0
    · subst k
      exact Fin.elim0 i
    · have h := hA k (by omega) hk i
      exact ⟨(ih i.castSucc).1.trans h.1.le, h.2.trans (ih i.succ).2⟩
  rw [← reflectedArrayRow_site A u]
  exact hRows (u.1.val + 1) u.1.isLt u.2

/-- Lemma 6.6 on the paper's continuity domain. Localizing to a closed
interior box ensures that every right-edge test in each nearby fibre lies
in the agreement set of the ambient continuous extension. -/
theorem section6RightEdgeInverse_uniformRightEdge {I : Interval} {N : ℕ} (hN : 0 < N)
    (f : (Fin N → ℝ) → ℝ) (hf : ContinuousOn f {y | Direction.up.chamber I y})
    (x : Fin N → ℝ) (hx : strictChamber I x) :
    section6RightEdgeInverse (section6UniformRightEdge f) x = f x := by
  let i₀ : Fin N := ⟨0, hN⟩
  let i₁ : Fin N := ⟨N - 1, by omega⟩
  obtain ⟨a₀,b₀,h₀,hBox₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 i₀))
  obtain ⟨a₁,b₁,h₁,hBox₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 i₁))
  obtain ⟨a,ha₀,ha⟩ := exists_between h₀.1
  obtain ⟨b,hb,hb₁⟩ := exists_between h₁.2
  have haI := hBox₀ ⟨ha₀, ha.trans h₀.2⟩
  have hbI := hBox₁ ⟨h₁.1.trans hb, hb₁⟩
  have hab : Icc a b ⊆ I.carrier := fun _ hu =>
    ⟨haI.1.trans_le (EReal.coe_le_coe_iff.mpr hu.1), (EReal.coe_le_coe_iff.mpr hu.2).trans_lt hbI.2⟩
  let W : Set (Fin N → ℝ) := {y | Monotone y} ∩ pi univ (fun _ => Icc a b)
  let U : Set (Fin N → ℝ) := {y | strictChamber I y} ∩ pi univ (fun _ => Ioo a b)
  have hW : IsClosed W := isClosed_monotone.inter (isClosed_set_pi fun _ _ => isClosed_Icc)
  have hU : IsOpen U := (isOpen_strictChamber I N).inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hxU : x ∈ U := by
    refine ⟨hx, fun i _ => ⟨ha.trans_le (hx.2.monotone (Nat.zero_le _)),
      (hx.2.monotone (show i ≤ i₁ from by change i.val ≤ N - 1; have := i.isLt; omega)).trans_lt hb⟩⟩
  have hWU : U ⊆ W := by
    intro y hy
    exact ⟨hy.1.2.monotone, fun i hi => Ioo_subset_Icc_self (hy.2 i hi)⟩
  have hWf : W ⊆ {y | Direction.up.chamber I y} := fun y hy =>
    ⟨fun i => hab (hy.2 i (mem_univ i)), hy.1⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hW
    (⟨fun y : W => f y, (hf.mono hWf).domRestrict⟩ : C(W, ℝ))
  have heq (y : Fin N → ℝ) (hy : y ∈ W) : g y = f y := by
    have he := congrArg (fun g : C(W, ℝ) => g ⟨y, hy⟩) hg
    exact he
  have hFibre : EqOn (section6UnnormalizedFibre f) (section6UnnormalizedFibre g) U := by
    intro y hy
    unfold section6UnnormalizedFibre
    apply setIntegral_congr_fun (measurableSet_section6FibreSet y)
    intro A hA
    have hTop : ∀ i, reflectedArrayTop A i ∈ Icc a b := by
      rw [hA.2]
      exact fun i => Ioo_subset_Icc_self (hy.2 i (mem_univ i))
    have hEdge : reflectedArrayEdge .up A ∈ W := by
      refine ⟨hA.1.rightEdge_monotone, fun i _ => ?_⟩
      exact section6Array_mem_Icc_of_top hA.1 hTop ⟨i, Fin.last i.val⟩
    exact (heq _ hEdge).symm
  have hEq : EqOn (fun z => section6UniformRightEdge f z * vandermonde z)
      (fun z => section6UniformRightEdge g z * vandermonde z) U := by
    intro y hy
    simp only [section6UniformRightEdge, hFibre hy]
  have hInv : section6RightEdgeInverse (section6UniformRightEdge f) x =
      section6RightEdgeInverse (section6UniformRightEdge g) x := by
    unfold section6RightEdgeInverse section6NormalizedNegativeDerivatives
    rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders hU hEq N hxU]
  rw [hInv, section6RightEdgeInverse_uniformRightEdge_of_continuous g g.continuous x hx, heq x (hWU hxU)]

end
end ExactSolIPS
