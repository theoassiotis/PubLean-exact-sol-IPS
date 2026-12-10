module

public import InfiniteDyson.InfiniteGapComparison
public import InfiniteDyson.FiniteDysonUniqueness
public import InfiniteDyson.FiniteStieltjesLimit
public import InfiniteDyson.RegularParticleVersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruction from the anchor and adjacent gaps, Assiotis–Li,
arXiv:2609.26386v1, §8.3, (8.12), (8.57)–(8.58). The adjacent
principal-drift difference equation is retained as an explicit geometric input. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

namespace InfiniteDyson

noncomputable section

/-- One chosen finite solution array suffices for the universal version
quantifier in the coupled limit. Uniqueness is needed only on active labels. -/
theorem CoupledLimit.of_finiteDyson_versions
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration Time m} {B X : Particles Ω} {β γ : ℝ}
    {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {XN YN : ℕ → Particles Ω}
    (hlim : CoupledLimit P a XN X γ) (hβ : 0 ≤ β)
    (ha : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x₀ i : EReal)))
    (hX : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hY : ∀ N, FiniteDysonSolution P G B β (a N).labels (a N).positions (YN N)) :
    CoupledLimit P a YN X γ := by
  have heq : ∀ᵐ ω ∂P, ∀ N, ∀ i ∈ (a N).labels, ∀ t,
      XN N i t ω = YN N i t ω :=
    ae_all_iff.mpr fun N => (hX N).pathwise_unique hβ (hY N)
  filter_upwards [hlim, heq] with ω hω heqω
  refine ⟨?_, hω.2.1, ?_⟩
  · intro i
    apply (hω.1 i).congr_inseparable
    filter_upwards [eventually_mem_labels_of_padded_tendsto (ha i)] with N hNi t
    exact Inseparable.of_eq (heqω N i hNi t)
  · apply hω.2.2.congr
    intro N q hq
    unfold finiteStieltjes
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [heqω N i hi q.1]

/-- The adjacent difference equations telescope to every integer label,
retaining the same Brownian driver and the exact common drift correction. -/
theorem particle_equations_of_anchor_and_adjacent_gaps
    {X : Time → ℤ → ℝ} {B : ℤ → Time → ℝ} {x₀ : ℤ → ℝ}
    {β κ ρ p γ : ℝ} (hreg : RegularGapPath κ ρ p X)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hanchor : ∀ t : Time, X t 0 = x₀ 0 + B 0 t + β / 2 *
      ∫ s in (0 : ℝ)..(t : ℝ), principalDrift (X s.toNNReal) 0 - γ)
    (hgap : ∀ i : ℤ, ∀ t : Time,
      realGaps (X t) i = realGaps x₀ i + (B (i + 1) t - B i t) + β / 2 *
        ∫ s in (0 : ℝ)..(t : ℝ),
          principalDrift (X s.toNNReal) (i + 1) - principalDrift (X s.toNNReal) i) :
    ∀ i : ℤ, ∀ t : Time,
      IntervalIntegrable (fun s : ℝ => principalDrift (X s.toNNReal) i - γ)
        volume 0 (t : ℝ) ∧
      X t i = x₀ i + B i t + β / 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), principalDrift (X s.toNNReal) i - γ := by
  have hint (i : ℤ) (t : Time) : IntervalIntegrable
      (fun s : ℝ => principalDrift (X s.toNNReal) i - γ) volume 0 (t : ℝ) :=
    (((hreg.continuous_principalDrift hκ hκ₁ hρ i).comp
      continuous_real_toNNReal).sub continuous_const).intervalIntegrable _ _
  have hdiff (i : ℤ) (t : Time) :
      (∫ s in (0 : ℝ)..(t : ℝ),
        principalDrift (X s.toNNReal) (i + 1) - principalDrift (X s.toNNReal) i) =
      (∫ s in (0 : ℝ)..(t : ℝ), principalDrift (X s.toNNReal) (i + 1) - γ) -
      (∫ s in (0 : ℝ)..(t : ℝ), principalDrift (X s.toNNReal) i - γ) := by
    rw [← intervalIntegral.integral_sub (hint (i + 1) t) (hint i t)]
    congr 1
    funext s
    ring
  intro i t
  refine ⟨hint i t, ?_⟩
  refine Int.inductionOn' i 0 (hanchor t) ?_ ?_
  · intro i hi ih
    have hg := hgap i t
    rw [hdiff] at hg
    unfold realGaps at hg
    linarith
  · intro i hi ih
    have hg := hgap (i - 1) t
    rw [hdiff] at hg
    simp only [sub_add_cancel] at hg
    unfold realGaps at hg
    simp only [sub_add_cancel] at hg
    linarith

/-- Anchor and adjacent-gap equations imply the full regular solution predicate. -/
theorem regularDysonSolution_of_anchor_and_adjacent_gaps
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {x₀ : ℤ → ℝ}
    {β κ ρ p γ : ℝ} (hXa : ∀ i, Adapted F (X i))
    (hreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω))
    (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B 0 t ω))
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hanchor : ∀ᵐ ω ∂P, ∀ t : Time, X 0 t ω = x₀ 0 + B 0 t ω + β / 2 *
      ∫ s in (0 : ℝ)..(t : ℝ), principalDrift (fun i => X i s.toNNReal ω) 0 - γ)
    (hgap : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ t : Time,
      realGaps (fun j => X j t ω) i = realGaps x₀ i + (B (i + 1) t ω - B i t ω) + β / 2 *
        ∫ s in (0 : ℝ)..(t : ℝ),
          principalDrift (fun j => X j s.toNNReal ω) (i + 1) -
            principalDrift (fun j => X j s.toNNReal ω) i) :
    RegularDysonSolution P F B β κ ρ p γ x₀ X := by
  refine ⟨hXa, ?_⟩
  filter_upwards [hreg, hBc, hanchor, hgap] with ω hr hbc ha hg
  have hdc : Continuous (fun s : ℝ =>
      principalDrift (fun i => X i s.toNNReal ω) 0 - γ) :=
    ((hr.continuous_principalDrift hκ hκ₁ hρ 0).comp
      continuous_real_toNNReal).sub continuous_const
  have hprim : Continuous (fun t : Time => ∫ s in (0 : ℝ)..(t : ℝ),
      principalDrift (fun i => X i s.toNNReal ω) 0 - γ) :=
    (intervalIntegral.continuous_primitive (fun a b => hdc.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have h0c : Continuous (fun t => X 0 t ω) := by
    apply ((continuous_const.add hbc).add (continuous_const.mul hprim)).congr
    exact fun t => (ha t).symm
  refine ⟨?_, hr, ?_, ?_⟩
  · intro i
    have hc := (continuous_particle_difference_of_gaps hr.2.1 i).add h0c
    apply hc.congr
    intro t
    change (X i t ω - X 0 t ω) + X 0 t ω = X i t ω
    exact sub_add_cancel _ _
  · intro t i
    exact (hr.regularGaps_at t).principalDriftPartial_tendsto hκ hρ i
  · exact particle_equations_of_anchor_and_adjacent_gaps
      (X := fun t i => X i t ω) (B := fun i t => B i t ω) (x₀ := x₀)
      hr hκ hκ₁ hρ ha hg

/-- A pointwise measurable finite-array limit. Inactive labels are filled by
constants, so every approximant is adapted on every path. -/
def finiteParticleLimit {Ω : Type*} (a : ℕ → FiniteRow) (XN : ℕ → Particles Ω) :
    Particles Ω :=
  fun i t ω => limUnder atTop (fun N =>
    if i ∈ (a N).labels then XN N i t ω else (a N).positions i)

theorem finiteParticleLimit_adapted
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B : Particles Ω} {β : ℝ}
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω}
    (hfinite : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N)) :
    ∀ i, Adapted F (finiteParticleLimit a XN i) := by
  intro i t
  let : MeasurableSpace Ω := F t
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro N
  by_cases hi : i ∈ (a N).labels
  · simpa only [ite_eq_left hi] using ((hfinite N).1 i hi t).stronglyMeasurable
  · simpa only [ite_eq_right hi] using
      (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => (a N).positions i))

theorem finiteParticleLimit_strongFor
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : Particles Ω}
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω}
    (hstrong : ∀ N, StrongFor P B (XN N)) : StrongFor P B (finiteParticleLimit a XN) := by
  intro i t
  let : MeasurableSpace Ω := augmentedBrownianPast P B t
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro N
  by_cases hi : i ∈ (a N).labels
  · simpa only [ite_eq_left hi] using (hstrong N i t).stronglyMeasurable
  · simpa only [ite_eq_right hi] using
      (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => (a N).positions i))

/-- On convergent paths, the measurable array limit is exactly the coordinate limit. -/
theorem finiteParticleLimit_eq_of_tendsto
    {Ω : Type*} {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω}
    {x₀ : ℤ → ℝ} (ha : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x₀ i : EReal)))
    {ω : Ω} {i : ℤ} {t : Time} {r : ℝ}
    (hlim : Tendsto (fun N => XN N i t ω) atTop (𝓝 r)) :
    finiteParticleLimit a XN i t ω = r := by
  apply Filter.Tendsto.limUnder_eq
  apply hlim.congr'
  filter_upwards [eventually_mem_labels_of_padded_tendsto (ha i)] with N hNi
  exact (ite_eq_left hNi).symm

/-- Restore the common translation to a supplied regular gap carrier using
its principal anchor drift and the original Brownian driver. -/
def anchorGapReconstruction {Ω : Type*} (x₀ : ℤ → ℝ) (B Y : Particles Ω)
    (β γ : ℝ) : Particles Ω :=
  fun i t ω => (Y i t ω - Y 0 t ω) + (x₀ 0 + B 0 t ω + β / 2 *
    ∫ s in (0 : ℝ)..(t : ℝ), principalDrift (fun j => Y j s.toNNReal ω) 0 - γ)

theorem anchorGapReconstruction_row_eq_add_const {Ω : Type*}
    (x₀ : ℤ → ℝ) (B Y : Particles Ω) (β γ : ℝ) (t : Time) (ω : Ω) :
    (fun i => anchorGapReconstruction x₀ B Y β γ i t ω) =
      (fun i => Y i t ω + (x₀ 0 + B 0 t ω + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), principalDrift (fun j => Y j s.toNNReal ω) 0 - γ) -
        Y 0 t ω)) := by
  funext i
  unfold anchorGapReconstruction
  ring

@[simp] theorem realGaps_anchorGapReconstruction {Ω : Type*}
    (x₀ : ℤ → ℝ) (B Y : Particles Ω) (β γ : ℝ) (t : Time) (ω : Ω) :
    realGaps (fun i => anchorGapReconstruction x₀ B Y β γ i t ω) =
      realGaps (fun i => Y i t ω) := by
  rw [anchorGapReconstruction_row_eq_add_const, realGaps_add_const]

@[simp] theorem principalDrift_anchorGapReconstruction {Ω : Type*}
    (x₀ : ℤ → ℝ) (B Y : Particles Ω) (β γ : ℝ) (t : Time) (ω : Ω) (i : ℤ) :
    principalDrift (fun j => anchorGapReconstruction x₀ B Y β γ j t ω) i =
      principalDrift (fun j => Y j t ω) i := by
  rw [anchorGapReconstruction_row_eq_add_const, principalDrift_add_const]

theorem regularGapPath_anchorGapReconstruction {Ω : Type*}
    {x₀ : ℤ → ℝ} {B Y : Particles Ω} {β γ κ ρ p : ℝ} {ω : Ω}
    (hr : RegularGapPath κ ρ p (fun t i => Y i t ω)) :
    RegularGapPath κ ρ p (fun t i => anchorGapReconstruction x₀ B Y β γ i t ω) := by
  simpa only [RegularGapPath, realGaps_anchorGapReconstruction] using hr

/-- The anchor limit and the signed cumulative-gap limit yield all particle limits. -/
theorem particle_limit_of_original_reciprocal_and_gap_inputs
    {Ω : Type*} {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ}
    {b reciprocalLimit β : ℝ} {B Y : Particles Ω} {XN : ℕ → Particles Ω} {ω : Ω}
    (hx₀ : RegularGaps κ ρ p (realGaps x₀)) (ha : RegularApproximation κ ρ p a x₀)
    (hb : AdmissibleLabelCutoff b a x₀)
    (hfinite : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit))
    (hreg : RegularGapPath κ ρ p (fun t i => Y i t ω))
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (T : Time)
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => XN N i t ω - XN N 0 t ω)
      (fun t => Y i t ω - Y 0 t ω) atTop (Iic T))
    (hdisplace : ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(XN N i t ω - XN N 0 t ω) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ))
    (heq : ∀ᶠ N in atTop, ∀ t ≤ T,
      IntervalIntegrable (fun s : ℝ => finiteDrift (a N).labels
        (fun i => XN N i s.toNNReal ω) 0) volume 0 (t : ℝ) ∧
      XN N 0 t ω = (a N).positions 0 + B 0 t ω + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels
          (fun i => XN N i s.toNNReal ω) 0)) :
    let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x₀)
    ∀ i : ℤ, TendstoUniformlyOn (fun N t => XN N i t ω)
      (fun t => anchorGapReconstruction x₀ B Y β γ i t ω) atTop (Iic T) := by
  let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x₀)
  change ∀ i : ℤ, TendstoUniformlyOn (fun N t => XN N i t ω)
    (fun t => anchorGapReconstruction x₀ B Y β γ i t ω) atTop (Iic T)
  have hanc := anchor_limit_of_original_reciprocal_inputs hx₀ ha hb hfinite hreg hκ hκ₁ hρ T
    hgap hdisplace heq
  have hint (t : Time) : IntervalIntegrable
      (fun s : ℝ => principalDrift (fun i => Y i s.toNNReal ω) 0) volume 0 (t : ℝ) :=
    ((hreg.continuous_principalDrift_zero hκ hκ₁ hρ).comp
      continuous_real_toNNReal).intervalIntegrable _ _
  have hanc' : TendstoUniformlyOn (fun N t => XN N 0 t ω)
      (fun t => x₀ 0 + B 0 t ω + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), principalDrift (fun i => Y i s.toNNReal ω) 0 - γ))
      atTop (Iic T) := by
    apply hanc.congr_right
    intro t ht
    dsimp only
    rw [intervalIntegral.integral_sub (hint t) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    dsimp only [γ]
    ring
  intro i
  have hfull := (hgap i).fun_add hanc'
  apply hfull.congr
  exact Eventually.of_forall fun N t ht => by
    dsimp only
    exact sub_add_cancel _ _

/-- Conditional §8.3 assembly from the exact original reciprocal assumptions,
a supplied regular adjacent-gap solution, and the source convergence/displacement
inputs. The actual limit is measurable in both the original common filtration
and the precise Brownian past in `StrongFor`. -/
theorem regularDyson_reconstruction_of_original_reciprocal_and_gap_inputs
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B Y : Particles Ω} {XN : ℕ → Particles Ω}
    {κ ρ p β b reciprocalLimit : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ}
    (hB : BrownianFamily P F B)
    (hfinite : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hstrong : ∀ N, StrongFor P B (XN N))
    (hx₀ : RegularGaps κ ρ p (realGaps x₀)) (ha : RegularApproximation κ ρ p a x₀)
    (hb : AdmissibleLabelCutoff b a x₀)
    (hrec : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit))
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => Y i t ω))
    (hgapEq : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ t : Time,
      realGaps (fun j => Y j t ω) i = realGaps x₀ i + (B (i + 1) t ω - B i t ω) + β / 2 *
        ∫ s in (0 : ℝ)..(t : ℝ),
          principalDrift (fun j => Y j s.toNNReal ω) (i + 1) -
            principalDrift (fun j => Y j s.toNNReal ω) i)
    (hgaplim : ∀ᵐ ω ∂P, ∀ T : Time, ∀ i : ℤ,
      TendstoUniformlyOn (fun N t => XN N i t ω - XN N 0 t ω)
        (fun t => Y i t ω - Y 0 t ω) atTop (Iic T))
    (hdisplace : ∀ᵐ ω ∂P, ∀ T : Time, ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(XN N i t ω - XN N 0 t ω) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ)) :
    let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x₀)
    RegularDysonSolution P F B β κ ρ p γ x₀ (finiteParticleLimit a XN) ∧
      StrongFor P B (finiteParticleLimit a XN) ∧
      CoupledLimit P a XN (finiteParticleLimit a XN) γ ∧
      ∀ᵐ ω ∂P, ∀ i t,
        finiteParticleLimit a XN i t ω = anchorGapReconstruction x₀ B Y β γ i t ω := by
  let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x₀)
  let X := finiteParticleLimit a XN
  let Z := anchorGapReconstruction x₀ B Y β γ
  change RegularDysonSolution P F B β κ ρ p γ x₀ X ∧ StrongFor P B X ∧
    CoupledLimit P a XN X γ ∧ ∀ᵐ ω ∂P, ∀ i t, X i t ω = Z i t ω
  have hanchorFinite := ae_finite_anchor_equations hfinite ha.1
  have hcoordU : ∀ᵐ ω ∂P, ∀ T : Time, ∀ i : ℤ,
      TendstoUniformlyOn (fun N t => XN N i t ω) (fun t => Z i t ω) atTop (Iic T) := by
    filter_upwards [hreg, hgaplim, hdisplace, hanchorFinite] with ω hr hg hd he
    intro T
    exact particle_limit_of_original_reciprocal_and_gap_inputs hx₀ ha hb hrec hr
      hκ hκ₁ hρ T (hg T) (hd T) (he.mono fun N hN t ht => hN t)
  have heq : ∀ᵐ ω ∂P, ∀ i t, X i t ω = Z i t ω := by
    filter_upwards [hcoordU] with ω hc
    intro i t
    exact finiteParticleLimit_eq_of_tendsto ha.1 ((hc t i).tendsto_at le_rfl)
  have hregX : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω) := by
    filter_upwards [hreg, heq] with ω hr he
    simpa only [he] using
      (regularGapPath_anchorGapReconstruction (x₀ := x₀) (B := B) (β := β) (γ := γ) hr)
  have hanchorX : ∀ᵐ ω ∂P, ∀ t : Time, X 0 t ω = x₀ 0 + B 0 t ω + β / 2 *
      ∫ s in (0 : ℝ)..(t : ℝ), principalDrift (fun i => X i s.toNNReal ω) 0 - γ := by
    filter_upwards [heq] with ω he
    intro t
    have hD (s : Time) (i : ℤ) : principalDrift (fun j => X j s ω) i =
        principalDrift (fun j => Y j s ω) i := by
      simp only [he, Z, principalDrift_anchorGapReconstruction]
    rw [he 0 t]
    simp only [Z, anchorGapReconstruction, sub_self, zero_add, hD]
  have hgapX : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ t : Time,
      realGaps (fun j => X j t ω) i = realGaps x₀ i + (B (i + 1) t ω - B i t ω) + β / 2 *
        ∫ s in (0 : ℝ)..(t : ℝ),
          principalDrift (fun j => X j s.toNNReal ω) (i + 1) -
            principalDrift (fun j => X j s.toNNReal ω) i := by
    filter_upwards [heq, hgapEq] with ω he hg
    simpa only [he, Z, realGaps_anchorGapReconstruction,
      principalDrift_anchorGapReconstruction] using hg
  have hsol : RegularDysonSolution P F B β κ ρ p γ x₀ X :=
    regularDysonSolution_of_anchor_and_adjacent_gaps (finiteParticleLimit_adapted hfinite)
      hregX (hB.1 0).1.cont hκ hκ₁ hρ hanchorX hgapX
  have hcoordL : ∀ᵐ ω ∂P, ∀ i,
      TendstoLocallyUniformly (fun N t => XN N i t ω) (fun t => X i t ω) atTop := by
    filter_upwards [hcoordU, heq] with ω hc he
    intro i
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨T, hT⟩ := hK.bddAbove
    apply ((hc T i).mono hT).congr_right
    intro t ht
    exact (he i t).symm
  have hdisc : HasReciprocalDiscrepancy b a x₀ γ :=
    hx₀.reciprocal_discrepancy_all_cutoffs hκ hρ ha hb hrec b hb
  refine ⟨hsol, finiteParticleLimit_strongFor hstrong, ?_, heq⟩
  apply coupledLimit_of_regular_cumulative_gap_inputs ha hb hdisc hκ hκ₁ hρ hregX
    (hsol.2.mono fun ω h => h.1 0) (hcoordL.mono fun ω h => h 0) ?_ hdisplace
  filter_upwards [hcoordL] with ω hc
  intro i
  exact (hc i).fun_sub (hc 0)

end
end InfiniteDyson
