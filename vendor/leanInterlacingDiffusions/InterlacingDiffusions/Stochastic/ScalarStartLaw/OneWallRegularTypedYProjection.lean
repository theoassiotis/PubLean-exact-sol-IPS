module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBoundOfSign
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUnequalSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Kernel.LiveYProjection

/-! Projection of the actual one-wall unequal kernel to the strict dual
Karlin–McGregor kernel, as a kernel identity on the half-closed carrier. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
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
  (u v : I)

local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)

variable {n : ℕ}

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "Ψ" => liveYProjectionKernel weak (insert wall I) I
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)

/-- Proposition 2.15 for the actual regular-wall unequal kernel. The
observation lands in the strict interior dual chamber. -/
theorem actualOneWallUnequalBlockKernel_project_y
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    (t : ScalarPositiveTime) :
    Ψ ∘ₖ F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v
      weak (isClosed_unequalInterlacing n) rank t =
      actualFellerKMKernel G R.dual hNull hc kd t.val ∘ₖ Ψ := by
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
  intro z
  have hMap := F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) weak (isClosed_unequalInterlacing n) rank t z
  have hProj := (F.actualOneWallUnequalDensity_terminal_marginal G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hSigma t.property z.val.1 z.val.2
    z.property.2.2.1 z.property.2.2.2 z.property.1).1
  have hObs := congrArg (Measure.map Prod.snd) hMap
  rw [Measure.map_map measurable_snd measurable_subtype_coe] at hObs
  simp only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] at hProj
  exact hObs.trans (hProj.trans
    (actualFellerKMKernel_map G R.dual hNull hc kd t.property (liveYProjection z)).symm)

/-- The lower projection identity includes time zero for the actual
half-closed block semigroup. -/
theorem actualOneWallUnequalSemigroupKernel_project_y {m : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    (t : ℝ≥0) :
    let Y := liveYProjectionKernel (nx := m+2) (ny := m+1)
      {z | unequalInterlaces z.1 z.2} (insert wall I) I
    Y ∘ₖ OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel (n := m)
      F G R D hNull hc hk L hb hρ hNoise u v t =
      actualFellerKMKernel G R.dual hNull hc kd t ∘ₖ Y := by
  intro Y
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_zero,
      actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  · rw [OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_pos
      F G R D hNull hc hk L hb hρ hNoise u v t ht]
    exact F.actualOneWallUnequalBlockKernel_project_y G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hSigma ⟨t,ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
