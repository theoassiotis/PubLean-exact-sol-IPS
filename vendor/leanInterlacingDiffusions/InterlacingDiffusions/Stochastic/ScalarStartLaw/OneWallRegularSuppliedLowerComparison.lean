module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.DualInterlacingClockLimits

/-! Compare the supplied live lower path with a deterministic-start
family on a common chart. The existing random-initial comparison applies
to the same scalar prefixes with the constant initial vector. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

/-- Recenter a common exhaustion at a point already inside its first
interval. All spatial bounds and clock horizons are retained. -/
def recenterLowerExhaustion {I : Set ℝ} {c z : ℝ}
    (E : ScalarInteriorExhaustion I c) (hz : z ∈ Ioo (E.lower 0) (E.upper 0)) :
    ScalarInteriorExhaustion I z where
  lower := E.lower
  upper := E.upper
  lower_antitone := E.lower_antitone
  upper_monotone := E.upper_monotone
  lower_initial j := (E.lower_antitone (Nat.zero_le j)).trans_lt hz.1
  upper_initial j := hz.2.trans_le (E.upper_monotone (Nat.zero_le j))
  inside := E.inside
  covers := E.covers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c z : ℝ}
  (E : ScalarInteriorExhaustion I c) (hz : z ∈ Ioo (E.lower 0) (E.upper 0))
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b (recenterLowerExhaustion E hz))

/-- The deterministic family presented as an initially constant random
family on its same closed prefixes and with its same scalar clock. -/
def fixedLowerAsRandom : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E (fun _ => z) where
  initial_inside _ := hz
  prefix_data j := {
    path := (F.prefix_data j).path
    equation := (F.prefix_data j).toUnreflected (F.noise_cap j) (F.noise_bound j)
    equation_path := rfl
    continuous_path := (F.prefix_data j).continuous_path
    initial := (F.prefix_data j).initial
  }
  consistent := F.consistent

@[simp] theorem fixedLowerAsRandom_lifetime :
    (fixedLowerAsRandom E hz F).lifetime = F.lifetime := rfl

@[simp] theorem fixedLowerAsRandom_path :
    (fixedLowerAsRandom E hz F).path = F.path := rfl

section LowerVector

variable {n : ℕ} {BY : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hBY : ∀ i, IsBrownianReal (BY i) P}
  {hBYa : ∀ i, StronglyAdapted ℱ (BY i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => BY i t ω-BY i s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ}
  (hyI : ∀ i, y i ∈ Ioo (E.lower 0) (E.upper 0))
  (G : ∀ i, ScalarInteriorFamily P (BY i) (hBY i) ℱ (hBYa i) (hindY i)
    a b (recenterLowerExhaustion E (hyI i)))
  (δ : ℕ → ℝ)

local notation "Gᵣ" => fun i : Fin (n+1) => fixedLowerAsRandom (z := y i) E (hyI i) (G i)

/-- The two presentations of the deterministic lower row give exactly the
same literal collision-or-endpoint lifetime, regardless of the gap
sequence used in the deterministic chart. -/
theorem fixedLowerAsRandom_jointLifetime (hy : StrictMono y)
    (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) :
    RandomInitialDualClock.lifetime (y := fun _ => y) Gᵣ =ᵐ[P] DualInterlacingClock.lifetime G δ := by
  have hRand := RandomInitialDualClock.lt_lifetime_iff_no_collision (y := fun _ => y) Gᵣ (fun _ => hy)
  have hFixed := DualInterlacingClock.lt_lifetime_iff_no_collision G δ hδ hδ0 hGap
  filter_upwards [hRand,hFixed] with ω hR hF
  have h (t : ℝ≥0) :
      (t : WithTop ℝ≥0) < RandomInitialDualClock.lifetime (y := fun _ => y) Gᵣ ω ↔
        (t : WithTop ℝ≥0) < DualInterlacingClock.lifetime G δ ω := (hR t).trans (hF t).symm
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hgt)
    exact (lt_irrefl _) (ht ▸ (h t).mp ((ht ▸ hgt) : (t : WithTop ℝ≥0) < _))
  · by_contra! hgt
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hgt)
    exact (lt_irrefl _) (ht ▸ (h t).mpr ((ht ▸ hgt) : (t : WithTop ℝ≥0) < _))

/-- The supplied lower coordinates are determined on the live side
of their literal endpoint or collision time by the original local
equations on the same Brownian drivers. -/
theorem suppliedFixedLower_agrees_before_death
    (hy : StrictMono y) (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ)
    (hY₀ : Y 0 =ᵐ[P] fun _ => y)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hDeath : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      0 < d ∧ IsLowerDeathTrace I (fun t => Y t ω) d)
    (hEq : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, UnreflectedPrefixEquation P (BY i) (hBY i) ℱ (hBYa i) (hindY i)
        (fun z => Real.sqrt (2*a z)) b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ z ∈ I, x ≠ z →
      (Real.sqrt (a x) - Real.sqrt (a z))^2 ≤ ρ |x-z|) :
    ζ =ᵐ[P] DualInterlacingClock.lifetime G δ ∧
      (∀ j, ∀ᵐ ω ∂P, (DualInterlacingClock.stageClock G (δ j) j ω : WithTop ℝ≥0) < ζ ω ∧
        ∀ t ≤ DualInterlacingClock.stageClock G (δ j) j ω, Y t ω = DualInterlacingClock.raw G j t ω) := by
  have hComp := (ScalarStartLaw.predeathLowerLifetime_eq_reference_of_equations (y := fun _ => y)
    Gᵣ Y hYa ζ hζ hY₀ (fun _ => hy) hNull hLive hDeath hEq hρ 2 L (sqrt_two_noise_bound hNoise) hb).2
  have hLife := fixedLowerAsRandom_jointLifetime E hyI G δ hy hδ hδ0 hGap
  refine ⟨?_,fun j => ?_⟩
  · filter_upwards [hComp,hLife] with ω h hc
    exact h.1.trans hc
  filter_upwards [hComp,hLife,DualInterlacingClock.stageClock_strict_lt_lifetime G δ hδ hδ0 hGap,
    DualInterlacingClock.path_eq_raw_on_common_prefix G] with ω h hc hlt hp
  have hStage := (hlt j).trans_eq (h.1.trans hc).symm
  exact ⟨hStage,fun t ht =>
    (h.2 t ((WithTop.coe_le_coe.mpr ht).trans_lt hStage)).trans
      (hp j t (ht.trans (DualInterlacingClock.stageClock_le_physical G (δ j) j ω)))⟩

end LowerVector

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
