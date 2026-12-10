module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayConstruction
public import Mathlib.Probability.ProductMeasure

/-! A common independent Brownian driver basis for the family of strict
Gibbs starts that approach a coincident point. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Lift a measure-preserving map to the actual completed probability spaces. -/
theorem measurePreserving_of_completion {Ω Γ : Type*} [mΩ : MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] {P : Measure Ω} {Q : Measure Γ} {f : Ω → Γ}
    (h : MeasurePreserving f P Q) :
    @MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Γ Q)
      inferInstance inferInstance (fun ω => f ω) P.completion Q.completion := by
  have hm : @Measurable (NullMeasurableSpace Ω P) (NullMeasurableSpace Γ Q)
      inferInstance inferInstance (fun ω => f ω) := by
    intro S hS
    change @NullMeasurableSet Γ mΓ S Q at hS
    change @NullMeasurableSet Ω mΩ (f ⁻¹' S) P
    exact hS.preimage h.quasiMeasurePreserving
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change P (f ⁻¹' S) = Q S
  change @NullMeasurableSet Γ mΓ S Q at hS
  have hs : @NullMeasurableSet Γ mΓ S (P.map f) := h.map_eq.symm ▸ hS
  exact (Measure.map_apply₀ h.measurable.aemeasurable hs).symm.trans
    (congrArg (fun μ : Measure Γ => μ S) h.map_eq)

namespace BrownianGTCoalescence

def spacing (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem spacing_pos (k : ℕ) : 0 < spacing k := by
  unfold spacing
  positivity

theorem spacing_tendsto : Tendsto spacing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A deterministic strict top row on a vanishing affine mesh. -/
def top (N : ℕ) (c : ℝ) (k : ℕ) : GTInteriorRow univ N :=
  ⟨fun i => c + spacing k * (i.val : ℝ),
    (fun _ _ hij => add_lt_add_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (spacing_pos k)) c),
    fun _ => mem_univ _⟩

theorem tendsto_top (N : ℕ) (c : ℝ) :
    Tendsto (fun k => (top N c k).val) atTop (𝓝 (fun _ => c)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Tendsto (fun k => c + spacing k * (i.val : ℝ)) atTop (𝓝 (c + 0 * (i.val : ℝ))) :=
    tendsto_const_nhds.add (spacing_tendsto.mul_const _)
  simpa only [top, zero_mul, add_zero] using h

theorem top_bounds (N : ℕ) (c : ℝ) (k : ℕ) (i : Fin (N+1)) :
    c ≤ (top N c k).val i ∧ (top N c k).val i ≤ c + spacing k * (N : ℝ) := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (spacing_pos k).le (by positivity))
  · exact add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
        (spacing_pos k).le) c

def startLaw (N : ℕ) (c : ℝ) (k : ℕ) : Measure (GTInteriorRow univ N) :=
  Measure.dirac (top N c k)

instance startLaw_probability (N : ℕ) (c : ℝ) (k : ℕ) :
    IsProbabilityMeasure (startLaw N c k) := by
  unfold startLaw
  infer_instance

/-- The entire sequence of strict initial arrays, with each sampled from
its own verified Gibbs link. -/
def initialMeasure (N : ℕ) (c : ℝ) : Measure (ℕ → BrownianGTInitialArray N) :=
  Measure.infinitePi (fun k => brownianGTInitialMeasure (startLaw N c k))

instance initialMeasure_probability (N : ℕ) (c : ℝ) :
    IsProbabilityMeasure (initialMeasure N c) := by
  unfold initialMeasure
  infer_instance

local notation "DriverLaw" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

abbrev Sample (N : ℕ) (c : ℝ) := InitialProductSpace (initialMeasure N c) (DriverLaw N)

def measure (N : ℕ) (c : ℝ) : Measure (Sample N c) :=
  ((initialMeasure N c).prod (DriverLaw N)).completion

attribute [local instance] constructedBrownianDriverMeasure_probability in
instance measure_probability (N : ℕ) (c : ℝ) : IsProbabilityMeasure (measure N c) :=
  completion_probability _

/-- Read the (k)-th Gibbs initial array together with the common drivers. -/
def approximation (N : ℕ) (c : ℝ) (k : ℕ) (ω : Sample N c) :
    BrownianGTCanonicalSample (startLaw N c k) :=
  (ω.1 k, ω.2)

attribute [local instance] constructedBrownianDriverMeasure_probability in
theorem measurePreserving_approximation (N : ℕ) (c : ℝ) (k : ℕ) :
    MeasurePreserving (approximation N c k) (measure N c)
      (brownianGTCanonicalMeasure (startLaw N c k)) := by
  have h : MeasurePreserving
      (fun ω : (ℕ → BrownianGTInitialArray N) × ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) =>
        (ω.1 k, ω.2)) ((initialMeasure N c).prod (DriverLaw N))
        ((brownianGTInitialMeasure (startLaw N c k)).prod (DriverLaw N)) :=
    (measurePreserving_eval_infinitePi (fun k => brownianGTInitialMeasure
      (startLaw N c k)) k).prod (MeasurePreserving.id (DriverLaw N))
  have hc := measurePreserving_of_completion h
  exact hc

end BrownianGTCoalescence

end InterlacingDiffusions.Stochastic.ScalarStartLaw
