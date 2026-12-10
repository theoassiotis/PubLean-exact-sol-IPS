module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

/-! Actual progressive versions of strongly adapted processes with a.e.
continuous paths, on the original filtration. Left-time step approximations
and a measurable pointwise limit avoid modifying the filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InfiniteDyson

/-- The deterministic grid point immediately to the left of a nonnegative time. -/
noncomputable def leftTimeGrid (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor (((n : ℝ≥0) + 1) * t) : ℝ≥0) / ((n : ℝ≥0) + 1)

theorem leftTimeGrid_bounds (n : ℕ) (t : ℝ≥0) :
    leftTimeGrid n t ≤ t ∧ t ≤ leftTimeGrid n t + 1 / ((n : ℝ≥0) + 1) := by
  have hq : 0 < (n : ℝ≥0) + 1 := by positivity
  constructor
  · apply (div_le_iff₀ hq).mpr
    simpa only [mul_comm] using Nat.floor_le (show 0 ≤ ((n : ℝ≥0) + 1) * t by positivity)
  · rw [leftTimeGrid, ← add_div]
    apply (le_div_iff₀ hq).mpr
    have hf := (Nat.lt_floor_add_one (((n : ℝ≥0) + 1) * t)).le
    simpa only [mul_comm] using hf

theorem leftTimeGrid_tendsto (t : ℝ≥0) :
    Tendsto (fun n => leftTimeGrid n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hl : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (leftTimeGrid_bounds n t).2
  · intro n
    exact_mod_cast (leftTimeGrid_bounds n t).1

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E]

/-- Every left-grid step approximation is actually strongly progressive. -/
theorem stronglyAdapted_leftTimeGrid_isStronglyProgressive
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : StronglyAdapted F M) (n : ℕ) :
    IsStronglyProgressive F (fun t ω => M (leftTimeGrid n t) ω) := by
  intro T
  let : MeasurableSpace Ω := F T
  let q : ℝ≥0 := (n : ℝ≥0) + 1
  let G : ℕ → Ω → E := fun j ω => if (j : ℝ≥0) / q ≤ T then M ((j : ℝ≥0) / q) ω else 0
  have hG (j : ℕ) : StronglyMeasurable (G j) := by
    by_cases hj : (j : ℝ≥0) / q ≤ T
    · simpa only [G, ite_eq_left hj] using (hM ((j : ℝ≥0) / q)).mono (F.mono hj)
    · simpa only [G, ite_eq_right hj] using
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => (0 : E)))
  have hg : StronglyMeasurable (Function.uncurry G) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ => continuous_of_discreteTopology) hG
  have hclock : Measurable (fun p : Set.Iic T × Ω =>
      (Nat.floor (q * (p.1 : ℝ≥0)), p.2)) :=
    ((measurable_fst.subtype_val.const_mul q).nat_floor).prodMk measurable_snd
  convert hg.comp_measurable hclock using 1
  funext p
  have hp : (Nat.floor (q * (p.1 : ℝ≥0)) : ℝ≥0) / q ≤ T :=
    (leftTimeGrid_bounds n p.1).1.trans p.1.property
  simp only [Function.comp_apply, Function.uncurry_apply_pair, G, ite_eq_left hp]
  rfl

variable [CompleteSpace E]

/-- A canonical actual progressive version, defined everywhere by a measurable
limit of left-grid samples, including on exceptional paths. -/
noncomputable def progressiveVersion (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  limUnder atTop (fun n : ℕ => M (leftTimeGrid n t) ω)

theorem progressiveVersion_isStronglyProgressive
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : StronglyAdapted F M) :
    IsStronglyProgressive F (progressiveVersion M) := by
  intro T
  let : MeasurableSpace Ω := F T
  exact StronglyMeasurable.limUnder
    (fun n => stronglyAdapted_leftTimeGrid_isStronglyProgressive F M hM n T)

omit [CompleteSpace E] in
theorem progressiveVersion_indistinguishable
    {P : Measure Ω} (M : ℝ≥0 → Ω → E)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t, progressiveVersion M t ω = M t ω := by
  filter_upwards [hc] with ω hω
  intro t
  exact ((hω.tendsto t).comp (leftTimeGrid_tendsto t)).limUnder_eq

/-- A strongly adapted process with a.e. continuous paths has an actual strongly
progressive version indistinguishable from it, without changing the filtration. -/
theorem exists_stronglyProgressive_indistinguishable
    {P : Measure Ω} (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E)
    (hM : StronglyAdapted F M) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ V : ℝ≥0 → Ω → E, IsStronglyProgressive F V ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = M t ω) :=
  ⟨progressiveVersion M, progressiveVersion_isStronglyProgressive F M hM,
    progressiveVersion_indistinguishable M hc⟩

/-- The progressive version of a continuous true martingale is itself a true
martingale in the same filtration and has a.e. continuous paths. -/
theorem exists_stronglyProgressive_martingale_version
    [NormedSpace ℝ E] {P : Measure Ω} (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ V : ℝ≥0 → Ω → E, IsStronglyProgressive F V ∧ Martingale V F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = M t ω) := by
  obtain ⟨V, hp, he⟩ := exists_stronglyProgressive_indistinguishable F M hM.stronglyAdapted hc
  refine ⟨V, hp, hM.congr hp.stronglyAdapted (fun t => he.mono fun ω hω => (hω t).symm), ?_, he⟩
  filter_upwards [hc, he] with ω hω heω
  simpa only [heω] using hω

end InfiniteDyson
