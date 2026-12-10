module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup

/-! The weighted and normalized one-wall kernel identities specialized
to the actual global upper collision-killed transition. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
    else scalarFellerLowerSigma a b I c k q₀ = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "Π" => liveYProjectionKernel weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "hw" => isClosed_unequalInterlacing (n+1)
local notation "hJ" => R.isOpen.measurableSet.insert wall
local notation "Lw" => regularWeightedFibreKernel R.isOpen hJ hw w
local notation "Li" => actualOneWallUnequalInteriorWeightedFibreKernel
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qw" => OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel (n := n)
  F G R D hNull hc hk L hb hρ hNoise u v
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc hkhat

local notation "Kw" => F.actualOneWallUpperKernel (m := n+2) G R D hNull hc hk L hb hρ hNoise u v
local notation "Ki" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "hEnd" => Or.inl hSigma
local notation "Qh" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma

include q₀ huv hSigma in
/-- The actual collision-killed upper kernels are bounded by probability
mass for every time, including the identity at zero. -/
theorem actualOneWallUnequalUpperKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Kw t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v]
    infer_instance
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  intro x
  exact (F.actualOneWallUpperKernel_properties (n := n+1) G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hEnd ht x).2

include q₀ huv hSigma in
/-- Equation (25) for the actual upper collision-killed one-wall
transition and the actual reflected two-level transition. -/
theorem actualOneWallUnequalUpperWeightedKernel_intertwining (t : ℝ≥0) :
    Lw ∘ₖ Kw t = Qw t ∘ₖ Lw :=
  F.actualOneWallUnequalWeightedKernel_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma Kw
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (fun _ ht x => F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x) t

include q₀ huv hSigma in
/-- Equation (26) for the actual upper and lower collision-killed
Karlin–McGregor transitions. -/
theorem actualOneWallUnequalUpperWeightedY_intertwining (t : ℝ≥0) :
    (Π ∘ₖ Lw) ∘ₖ Kw t = Khat t ∘ₖ (Π ∘ₖ Lw) :=
  F.actualOneWallUnequalWeightedY_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma Kw
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (fun _ ht x => F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x) t

include q₀ huv hSigma in
/-- The actual upper kernel on strict interior observations, with
the source Doob factor of the actual weighted lower integral. -/
def actualOneWallUnequalUpperDoobKernel (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) : Kernel Xi Xi :=
  letI := F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma t
  actualOneWallUnequalInteriorUpperDoobKernel R.isOpen (Kw t) (fellerDoobEigenvalue rate t) (H h)

local notation "Ph" => F.actualOneWallUnequalUpperDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma

include q₀ huv hSigma in
/-- The actual upper row has the factor exp(-λt) H(x') / H(x). -/
theorem actualOneWallUnequalUpperDoobKernel_apply (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    Ph t rate h x = (Ki t x).withDensity (fun x' =>
      ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * H h x' / H h x) := by
  let _ := F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma t
  let _ := regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  have hm : Measurable (H h) := measurable_actualOneWallUnequalNormalizer R.isOpen h hh
  simp only [actualOneWallUnequalUpperDoobKernel,actualOneWallUnequalInteriorUpperDoobKernel,
    hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Ki t) (measurable_weight hm hm _) x

include q₀ huv hSigma in
/-- The literal normalizer of (27) is an eigenfunction of the actual
upper killed transition on its strict interior observation states. -/
theorem actualOneWallUnequalUpperKernel_normalizer_eigen
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Xi) :
    ∫⁻ x', H h x' ∂Ki t x = fellerDoobEigenvalue rate t * H h x :=
  F.actualOneWallUnequalUpperNormalizer_eigen G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma Kw
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (fun _ ht x => F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x) rate h hh hEigen t x

include q₀ huv hSigma in
/-- Equation (27) for the actual one-wall upper and joint Doob
transitions. Only the strict interior upper starts require the actual
finite-positive normalizer. -/
theorem actualOneWallUnequalUpperWeightedDoob_intertwining (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (t : ℝ≥0) :
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel (Ph t rate h) ∧
      IsMarkovKernel (Qh t (fellerDoobEigenvalue rate t) h) ∧
      Λ h ∘ₖ Ph t rate h = Qh t (fellerDoobEigenvalue rate t) h ∘ₖ Λ h :=
  F.actualOneWallUnequalWeightedDoob_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma Kw
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (fun _ ht x => F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x)
    (F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma)
    rate h hh hhPosFin hEigen hH t

include q₀ huv hSigma in
/-- Project the normalized joint link to the lower level. The two
actual Karlin–McGregor Doob kernels then satisfy the normalized lower
intertwining on the strict interior upper initial states. -/
theorem actualOneWallUnequalUpperWeightedYDoob_intertwining (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    let Pd := actualFellerKMDoobKernel G R.dual hNull hc hkhat t (fellerDoobEigenvalue rate t) h
    (Π ∘ₖ Λ h) ∘ₖ Ph t rate h = Pd ∘ₖ (Π ∘ₖ Λ h) := by
  intro Pd
  have hLink := (F.actualOneWallUnequalUpperWeightedDoob_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma rate h hh hhPosFin hEigen hH t).2.2.2
  have hProj : Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h = Pd ∘ₖ Π :=
    (F.actualOneWallUnequalYDoobKernel_projection G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma t rate h hh hhPosFin (hEigen t)).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ Ph t rate h) := by rw [Kernel.comp_assoc]
    _ = (Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include q₀ huv hSigma in
/-- The upper Doob transition has the identity at zero, unit mass and
Chapman–Kolmogorov on the strict physical interior observation states. -/
theorem actualOneWallUnequalUpperDoobKernel_semigroup (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) :
    Ph 0 rate h = Kernel.id ∧ (∀ t, IsMarkovKernel (Ph t rate h)) ∧
      ∀ s t, Ph (s+t) rate h = Ph t rate h ∘ₖ Ph s rate h :=
  F.actualOneWallUnequalUpperDoobKernel_semigroup_of_rows G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma Kw
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (fun _ ht x => F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x)
    (F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma)
    (F.actualOneWallUpperKernel_add G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd)
    rate h hh hEigen hH

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
