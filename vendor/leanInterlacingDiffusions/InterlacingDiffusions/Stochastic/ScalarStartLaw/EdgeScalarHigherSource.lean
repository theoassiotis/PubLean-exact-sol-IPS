module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherSeparated
public import InterlacingDiffusions.Analysis.EdgeDeterminantReflection
import Mathlib.Tactic

/-! Source-facing consequences for (55): arbitrary terminal derivatives and
literal nonpositive-index entries. Quadratic/affine identities discharge
all smoothness hypotheses without strengthening the source assumptions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

lemma edgeHigher_smooth_of_quadratic_affine {a b : ℝ → ℝ} {I : Set ℝ}
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀z∈I,a z=a₂*z^2+a₁*z+a₀) (hb : ∀z∈I,b z=b₁*z+b₀) :
    ContDiffOn ℝ ∞ a I ∧ ContDiffOn ℝ ∞ b I := by
  constructor
  · exact (show ContDiff ℝ ∞ (fun z : ℝ => a₂*z^2+a₁*z+a₀) by fun_prop).contDiffOn.congr ha
  · exact (show ContDiff ℝ ∞ (fun z : ℝ => b₁*z+b₀) by fun_prop).contDiffOn.congr hb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "pr" => (fun r : ℝ => p (Real.toNNReal r))

/-- Literal quadratic diffusion and affine drift suffice for all-order
actual terminal off-diagonal decay, with no derivative bound premise. -/
theorem actualLifetimeRegularDensity_terminalDeriv_allOrders_separated_of_quadratic_affine
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀z∈I,a z=a₂*z^2+a₁*z+a₀) (hb : ∀z∈I,b z=b₁*z+b₀) :
    ∀ n : ℕ,∀ {l v w u ε : ℝ},l<v → v<w → w<u → Icc l u⊆I → 0<ε →
      ∃ C : ℕ → ℝ,(∀ j,0≤C j) ∧
        ∀j (t : ℝ≥0),0<t → t≤1 → ∀x y : I,x.val∈Icc v w → y.val∈Icc v w →
          ε≤|y.val-x.val| → |iteratedDeriv n (p t x.val) y.val|≤C j*(t:ℝ)^j := by
  obtain ⟨haS,hbS⟩ := edgeHigher_smooth_of_quadratic_affine a₂ a₁ a₀ b₁ b₀ ha hb
  exact actualLifetimeRegularDensity_terminalDeriv_allOrders_separated_le_pow F R hNull hc hk haS hbS

/-- The literal nonpositive entries in both edge formulas inherit the
proved actual compact derivative envelope. -/
theorem actualDensity_edge_nonpositive_local_invPower_bound
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {l v w u : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (m : ℤ) (hm : m≤0) :
    ∃ C : ℝ,0≤C ∧ ∃ d : ℕ,∀ t : ℝ≥0,0<t → t≤1 →
      ∀x y : I,x.val∈Icc v w → y.val∈Icc v w →
        |edgeLowerScalarEntry I pr m t x.val y.val|≤C/(t:ℝ)^d ∧
        |edgeUpperScalarEntry I pr m t x.val y.val|≤C/(t:ℝ)^d := by
  obtain ⟨C,hC,d,hbnd⟩ := actualLifetimeRegularDensity_terminalDeriv_local_invPower_bound
    F R hNull hc hk ha hb hlv hvw hwu hJ (-m).toNat
  refine ⟨C,hC,d,?_⟩
  intro t ht ht1 x y hx hy
  have hh := hbnd t ht ht1 x y hx hy
  constructor <;> simpa only [edgeLowerScalarEntry,edgeUpperScalarEntry,ite_eq_right (not_lt.mpr hm),Real.toNNReal_coe] using hh

/-- All nonpositive scalar entries in (53)/(57) have every small-time
polynomial order off the diagonal, for the actual canonical scalar density. -/
theorem actualDensity_edge_nonpositive_offDiagonal_le_pow
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {l v w u ε : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I) (hε : 0<ε)
    (m : ℤ) (hm : m≤0) :
    ∃ C : ℕ → ℝ,(∀ j,0≤C j) ∧
      ∀j (t : ℝ≥0),0<t → t≤1 → ∀x y : I,x.val∈Icc v w → y.val∈Icc v w →
        ε≤|y.val-x.val| →
        |edgeLowerScalarEntry I pr m t x.val y.val|≤C j*(t:ℝ)^j ∧
        |edgeUpperScalarEntry I pr m t x.val y.val|≤C j*(t:ℝ)^j := by
  obtain ⟨C,hC,hbnd⟩ := actualLifetimeRegularDensity_terminalDeriv_allOrders_separated_le_pow
    F R hNull hc hk ha hb (-m).toNat hlv hvw hwu hJ hε
  refine ⟨C,hC,?_⟩
  intro j t ht ht1 x y hx hy hsep
  have hh := hbnd j t ht ht1 x y hx hy hsep
  constructor <;> simpa only [edgeLowerScalarEntry,edgeUpperScalarEntry,ite_eq_right (not_lt.mpr hm),Real.toNNReal_coe] using hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
