module

public import ExactSolIPS.Statements
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace ExactSolIPS

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The unordered range of a labelled distinct tuple. -/
def distinctTupleRange {k : ℕ} (e : Fin k ↪ α) : Finset α := Finset.univ.map e

omit [Fintype α] [DecidableEq α] in
@[simp] theorem card_distinctTupleRange {k : ℕ} (e : Fin k ↪ α) :
    (distinctTupleRange e).card = k := by simp [distinctTupleRange]

/-- Orderings of a fixed `k`-element subset are exactly the tuples with that range. -/
def distinctTupleFiberEquiv (k : ℕ) (s : Finset α) (hs : s.card = k) :
    {e : Fin k ↪ α // distinctTupleRange e = s} ≃ (Fin k ≃ s) where
  toFun e := Equiv.ofBijective
    (fun i => (⟨e.val i, by
      exact Eq.mp (congrArg (fun t : Finset α => e.val i ∈ t) e.property)
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩ : s))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij
      exact e.val.injective (congrArg Subtype.val hij), by simp [hs]⟩)
  invFun g := ⟨g.toEmbedding.trans (Function.Embedding.subtype _), by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact (g i).property
    · intro ha
      obtain ⟨i, hi⟩ := g.surjective ⟨a, ha⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv g := by
    ext i
    rfl

omit [Fintype α] [DecidableEq α] in
/-- A product over a tuple depends only on its unordered range. -/
theorem prod_distinctTuple_eq_prod_range {k : ℕ} (w : α → ℝ) (e : Fin k ↪ α) :
    (∏ i, w (e i)) = ∏ a ∈ distinctTupleRange e, w a := by
  simp [distinctTupleRange]

/-- Each unordered `k`-element set occurs `k!` times among ordered distinct tuples. -/
theorem sum_distinctTuples_eq_factorial_mul (w : α → ℝ) (k : ℕ) :
    (∑ e : Fin k ↪ α, ∏ i, w (e i)) =
      (k.factorial : ℝ) * ∑ s ∈ Finset.univ.powersetCard k, ∏ a ∈ s, w a := by
  classical
  let rangeMap : (Fin k ↪ α) → {s : Finset α // s.card = k} :=
    fun e => ⟨distinctTupleRange e, card_distinctTupleRange e⟩
  have hfiber (s : {s : Finset α // s.card = k}) :
      Fintype.card {e : Fin k ↪ α // rangeMap e = s} = k.factorial := by
    let ee : {e : Fin k ↪ α // rangeMap e = s} ≃
        {e : Fin k ↪ α // distinctTupleRange e = s.val} :=
      Equiv.subtypeEquivRight (fun e => Subtype.ext_iff)
    rw [Fintype.card_congr (ee.trans (distinctTupleFiberEquiv k s.val s.property)),
      Fintype.card_equiv (Fintype.equivOfCardEq (by simp [s.property])), Fintype.card_fin]
  calc
    (∑ e : Fin k ↪ α, ∏ i, w (e i)) =
        ∑ s : {s : Finset α // s.card = k},
          ∑ e : {e : Fin k ↪ α // rangeMap e = s}, ∏ i, w (e.val i) := by
      simpa only [Fintype.sum_sigma] using
        (Fintype.sum_equiv (Equiv.sigmaFiberEquiv rangeMap)
          (fun e => ∏ i, w (e.2.val i)) (fun e => ∏ i, w (e i)) (fun _ => rfl)).symm
    _ = ∑ s : {s : Finset α // s.card = k},
        (k.factorial : ℝ) * ∏ a ∈ s.val, w a := by
      apply Fintype.sum_congr
      intro s
      have he (e : {e : Fin k ↪ α // rangeMap e = s}) :
          (∏ i, w (e.val i)) = ∏ a ∈ s.val, w a := by
        rw [prod_distinctTuple_eq_prod_range]
        have h := congrArg Subtype.val e.property
        exact congrArg (fun t : Finset α => ∏ a ∈ t, w a) h
      simp_rw [he]
      simp [hfiber]
    _ = (k.factorial : ℝ) * ∑ s ∈ Finset.univ.powersetCard k, ∏ a ∈ s, w a := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subtype (Finset.univ.powersetCard k) (by simp)
        (fun s => ∏ a ∈ s, w a)).symm

/-- The ordered distinct-tuple moment of a finite weighted configuration. -/
def distinctTupleWeight (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ e : Fin k ↪ α, ∏ i, w (e i)

omit [DecidableEq α] in
/-- No ordered distinct tuple can exceed the number of available labels. -/
theorem distinctTupleWeight_eq_zero_of_card_lt (w : α → ℝ) {k : ℕ}
    (hk : Fintype.card α < k) : distinctTupleWeight w k = 0 := by
  classical
  have : IsEmpty (Fin k ↪ α) := ⟨fun e => by
    have h := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at h
    omega⟩
  simp [distinctTupleWeight]

/-- Finite inclusion-exclusion in ordered distinct-tuple form. This is the
factorial normalization needed in a Fredholm gap expansion. The weights are
arbitrary real numbers. -/
theorem finite_gap_inclusion_exclusion (w : α → ℝ) :
    (∏ a, (1 - w a)) =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * distinctTupleWeight w k := by
  classical
  have hprod :
      (∏ a, (1 - w a)) =
        ∑ k ∈ Finset.range (Fintype.card α + 1),
          (-1 : ℝ) ^ k * ∑ s ∈ Finset.univ.powersetCard k, ∏ a ∈ s, w a := by
    rw [show (∏ a, (1 - w a)) =
        ∑ s ∈ Finset.univ.powerset, (-1 : ℝ) ^ s.card * ∏ a ∈ s, w a by
      simpa using Finset.prod_sub (fun _ : α => (1 : ℝ)) w Finset.univ]
    rw [Finset.sum_powerset]
    simp only [Finset.card_univ]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hprod]
  apply Finset.sum_congr rfl
  intro k _
  unfold distinctTupleWeight
  rw [sum_distinctTuples_eq_factorial_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The corresponding series is actually finite, with no convergence assumption. -/
theorem hasSum_finite_gap_inclusion_exclusion (w : α → ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k.factorial : ℝ) * distinctTupleWeight w k)
      (∏ a, (1 - w a)) := by
  rw [finite_gap_inclusion_exclusion]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hcard : Fintype.card α < k := by simpa using hk
  rw [distinctTupleWeight_eq_zero_of_card_lt w hcard, mul_zero]

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ : Ω → ℝ) (w : Ω → α → ℝ)

omit [DecidableEq α] in
/-- Integrability of the ordered tuple tests implies integrability of their
finite factorial moment. The scalar density `ρ` may have either sign. -/
theorem integrable_density_distinctTupleWeight (k : ℕ)
    (htest : ∀ e : Fin k ↪ α, Integrable (fun ω => ρ ω * ∏ i, w ω (e i)) μ) :
    Integrable (fun ω => ρ ω * distinctTupleWeight (w ω) k) μ := by
  simp only [distinctTupleWeight, Finset.mul_sum]
  exact integrable_finsetSum _ (fun e _ => htest e)

omit [MeasurableSpace Ω] in
/-- A pointwise finite expansion before integration. -/
theorem density_gap_eq_sum :
    (fun ω => ρ ω * ∏ a, (1 - w ω a)) =
      fun ω => ∑ k ∈ Finset.range (Fintype.card α + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * (ρ ω * distinctTupleWeight (w ω) k) := by
  funext ω
  rw [finite_gap_inclusion_exclusion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Explicit tuple-test integrability suffices for the signed finite-density
gap observable itself to be integrable. -/
theorem integrable_density_gap
    (htest : ∀ (k : ℕ) (e : Fin k ↪ α),
      Integrable (fun ω => ρ ω * ∏ i, w ω (e i)) μ) :
    Integrable (fun ω => ρ ω * ∏ a, (1 - w ω a)) μ := by
  rw [density_gap_eq_sum ρ w]
  exact integrable_finsetSum _ (fun k _ =>
    (integrable_density_distinctTupleWeight μ ρ w k (htest k)).const_mul _)

/-- Inclusion-exclusion integrated against an arbitrary signed scalar density.
All interchanges are finite and all required tuple-test integrability is explicit. -/
theorem integral_density_gap
    (htest : ∀ (k : ℕ) (e : Fin k ↪ α),
      Integrable (fun ω => ρ ω * ∏ i, w ω (e i)) μ) :
    (∫ ω, ρ ω * ∏ a, (1 - w ω a) ∂μ) =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          ∫ ω, ρ ω * distinctTupleWeight (w ω) k ∂μ := by
  rw [density_gap_eq_sum ρ w, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    exact integral_const_mul _ _
  · intro k _
    exact (integrable_density_distinctTupleWeight μ ρ w k (htest k)).const_mul _

/-- The integrated expansion has finite support in its order, so no interchange
of an infinite series and an integral is assumed. -/
theorem hasSum_integral_density_gap
    (htest : ∀ (k : ℕ) (e : Fin k ↪ α),
      Integrable (fun ω => ρ ω * ∏ i, w ω (e i)) μ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      ∫ ω, ρ ω * distinctTupleWeight (w ω) k ∂μ)
      (∫ ω, ρ ω * ∏ a, (1 - w ω a) ∂μ) := by
  rw [integral_density_gap μ ρ w htest]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hcard : Fintype.card α < k := by simpa using hk
  simp only [distinctTupleWeight_eq_zero_of_card_lt _ hcard, mul_zero,
    integral_zero]

/-- Factorial moment identities for the chosen weights and signed density.
This explicitly includes integrability of every Fredholm minor and equality
of its integral with the corresponding ordered distinct-tuple moment.
Deriving these tests from compactly supported correlations is a separate obligation. -/
def HasFiniteFactorialMomentIdentities {M : ℕ} (I : Interval)
    (K : (Fin M × ℝ) → (Fin M × ℝ) → ℝ) : Prop :=
  ∀ k : ℕ,
    Integrable (fredholmMinor K k) (Measure.pi fun _ : Fin k => spaceMeasure I M) ∧
      (∫ u, fredholmMinor K k u ∂(Measure.pi fun _ : Fin k => spaceMeasure I M)) =
        ∫ ω, ρ ω * distinctTupleWeight (w ω) k ∂μ

/-- The finite-configuration factorial moments imply the project's actual
Fredholm-series gap identity. The desired conclusion is not a premise. -/
theorem hasFredholmValue_of_finite_factorial_moments {M : ℕ} (I : Interval)
    (K : (Fin M × ℝ) → (Fin M × ℝ) → ℝ)
    (htest : ∀ (k : ℕ) (e : Fin k ↪ α),
      Integrable (fun ω => ρ ω * ∏ i, w ω (e i)) μ)
    (hfactorial : HasFiniteFactorialMomentIdentities μ ρ w I K) :
    HasFredholmValue I K (∫ ω, ρ ω * ∏ a, (1 - w ω a) ∂μ) := by
  refine ⟨fun k => (hfactorial k).1, ?_⟩
  have hs := hasSum_integral_density_gap μ ρ w htest
  convert hs using 1
  funext k
  rw [(hfactorial k).2]

end Integrals

/-- The embedding presentation agrees with the injectivity-filtered function
sum used in the source-facing definition of factorial observables. -/
theorem distinctTupleWeight_eq_sum_injective (w : α → ℝ) (k : ℕ) :
    distinctTupleWeight w k =
      ∑ a : Fin k → α, if Function.Injective a then ∏ i, w (a i) else 0 := by
  classical
  unfold distinctTupleWeight
  calc
    (∑ e : Fin k ↪ α, ∏ i, w (e i)) =
        ∑ e : {a : Fin k → α // Function.Injective a}, ∏ i, w (e.val i) := by
      exact (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin k) α)
        (fun e => ∏ i, w (e.val i)) (fun e => ∏ i, w (e i)) (fun _ => rfl)).symm
    _ = ∑ a : Fin k → α, if Function.Injective a then ∏ i, w (a i) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (p := Function.Injective)
        (Finset.univ.filter Function.Injective) (by simp)
        (fun a : Fin k → α => ∏ i, w (a i))).symm

/-- The finite labelled-site moment is exactly the existing factorial observable
for a product test on the observed time slices. -/
theorem factorialObservable_product_eq_distinctTupleWeight
    {Ω : Type*} [MeasurableSpace Ω] {N M k : ℕ} (P : Process Ω N)
    (times : Fin M → ℝ≥0) (c : Fin M × ℝ → ℝ) (ω : Ω) :
    factorialObservable P times (fun u : Fin k → Fin M × ℝ => ∏ i, (c (u i) : ℂ)) ω =
      (distinctTupleWeight (fun a : Fin M × Fin N =>
        c (a.1, P.path (times a.1) ω a.2)) k : ℂ) := by
  classical
  rw [distinctTupleWeight_eq_sum_injective]
  unfold factorialObservable
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

end
end ExactSolIPS
