module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperAlternating
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCompactKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallWeakLaw
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! Actual upper Karlin–McGregor density for independently driven
once-reflected diffusions up to their collision or scalar lifetimes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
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
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "State" => insert wall I

/-- Literal continued scalar row on the half-closed starts and interior
terminals, with zero extension for ambient measure calculations. -/
def upperScalarDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  (State ×ˢ I).indicator (uncurry (p t u v)) (x,y)

local notation "d" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v

theorem upperScalarDensity_apply_of_mem (t : ℝ≥0) {x y : ℝ} (hx : x ∈ State) (hy : y ∈ I) :
    d t x y = p t u v x y :=
  indicator_of_mem (show (x,y) ∈ State ×ˢ I from ⟨hx,hy⟩) _

include q₀ huv hEnd in
theorem measurable_upperScalarDensity {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (d t)) := by
  classical
  have h := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd
  let embed (x : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,x)
  have hc' : Continuous embed := continuous_const.prodMk continuous_id
  have hCont : ContinuousOn (uncurry (p t u v)) (State ×ˢ I) := by
    change ContinuousOn (fun z : ℝ × ℝ => p t u v z.1 z.2) (State ×ˢ I)
    simpa only [embed,Function.comp_def, Real.toNNReal_coe] using
      h.comp hc'.continuousOn (fun _ hy => ⟨NNReal.coe_pos.mpr ht,hy⟩)
  have hm := (R.isOpen.measurableSet.insert wall).prod R.isOpen.measurableSet
  change Measurable ((State ×ˢ I).indicator (uncurry (p t u v)))
  convert hCont.measurable_piecewise continuous_zero.continuousOn hm using 1
  funext z
  by_cases hz : z ∈ State ×ˢ I <;> simp [hz]

include q₀ huv hEnd in
theorem upperScalarDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) : 0 ≤ d t x y := by
  by_cases h : (x,y) ∈ State ×ˢ I
  · rw [F.upperScalarDensity_apply_of_mem G R D hNull hc hk L hb hρ hNoise u v t h.1 h.2]
    exact F.averagedDensity_nonneg_insertWall G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht h.1 h.2
  · simp only [upperScalarDensity,indicator_of_notMem h,le_rfl]

include q₀ huv hEnd in
theorem realTimeKernel_eq_withDensity_upperScalarDensity {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    κ t x = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (d t x y)) := by
  by_cases hx : x ∈ State
  · rw [F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with y hy
    rw [F.upperScalarDensity_apply_of_mem G R D hNull hc hk L hb hρ hNoise u v t hx hy]
  · change F.realStartKernel hNull R D L hb hρ hNoise (x,t) =
      (volume.restrict I).withDensity (fun y => ENNReal.ofReal (d t x y))
    rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hNoise (x,t) hx]
    have hzero (y : ℝ) : d t x y = 0 :=
      indicator_of_notMem (fun hy : (x,y) ∈ State ×ˢ I => hx hy.1) _
    simp only [hzero, ENNReal.ofReal_zero]
    exact withDensity_zero.symm

include q₀ huv hEnd in
theorem integrable_upperScalarDensity {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    Integrable (d t x) (volume.restrict I) := by
  let q := κ t x
  let : IsFiniteMeasure q := ⟨(F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t)).trans_lt
    ENNReal.one_lt_top⟩
  have hrow := F.realTimeKernel_eq_withDensity_upperScalarDensity G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht x
  have hrow' : q.restrict I = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (d t x y)) := by
    rw [show q = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (d t x y)) from hrow,
      restrict_withDensity R.isOpen.measurableSet, Measure.restrict_restrict R.isOpen.measurableSet, inter_self]
  exact integrable_interior_scalarDensity q volume I R.isOpen.measurableSet (d t x)
    (F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht).of_uncurry_left
    (fun y _ => F.upperScalarDensity_nonneg G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht x y) hrow'

/-- Reference volume of the literal positive-time upper determinant. -/
theorem upperInteriorVolume_eq {m : ℕ} :
    (volume : Measure (Fin m → ℝ)).restrict (interiorStrictChamber I m) =
      (Measure.pi (fun _ : Fin m => volume.restrict I)).restrict (strictChamber m) := by
  rw [← Measure.restrict_pi_pi, ← scalarInteriorProduct_eq_pi, ← volume_pi,
    Measure.restrict_restrict (measurableSet_strictChamber m), interiorStrictChamber]

theorem determinantKernel_upperScalarDensity_eq {m : ℕ} (t : ℝ≥0)
    {x y : Fin m → ℝ} (hx : ∀ i, x i ∈ State) (hy : ∀ i, y i ∈ I) :
    determinantKernel (d t) x y = determinantKernel (p t u v) x y := by
  unfold determinantKernel
  congr 1
  ext i j
  exact F.upperScalarDensity_apply_of_mem G R D hNull hc hk L hb hρ hNoise u v t (hx i) (hy j)

include q₀ huv hEnd in
/-- The positive-time density of the actual independent reflected vector
killed at collision or a coordinate lifetime, including reflecting-wall
starts. The density is with respect to the original interior terminal
volume, with no atom removed from the killed law. -/
theorem oneWallUpperCollisionKilledLaw_eq_averagedDensity
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω-A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))
    (x : interiorStrictChamber State (n+1)) {t : ℝ≥0} (ht : 0 < t) :
    let μ := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
    (0 ≤ᵐ[μ] determinantKernel (p t u v) x.val) ∧
      oneWallUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t =
        μ.withDensity (fun y => ENNReal.ofReal (determinantKernel (p t u v) x.val y)) := by
  let X (i : Fin (n+1)) : ↑(State : Set ℝ) := ⟨x.val i,x.property.2 i⟩
  let ν := oneWallUpperCollisionKilledLaw V X t
  let q := fun i => (V i).law (X i) t
  let μ := (volume : Measure ℝ).restrict I
  let M := (Measure.pi (fun _ : Fin (n+1) => μ)).restrict (strictChamber (n+1))
  let (i : Fin (n+1)) : IsFiniteMeasure (q i) := by unfold q law; infer_instance
  have hM : M = (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1)) :=
    (upperInteriorVolume_eq (I := I) (m := n+1)).symm
  have hd := F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht
  have hp (i : Fin (n+1)) : Integrable (d t (x.val i)) μ :=
    F.integrable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht _
  have hRow (i : Fin (n+1)) :
      q i = μ.withDensity (fun y => ENNReal.ofReal (d t (x.val i) y)) := by
    change (V i).law (X i) t = _
    rw [← F.law_eq_of_brownian_bases hNull hNullA R D L hb hρ hNoise (V i) (X i) t]
    rw [← F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (x.val i,t) (x.property.2 i)]
    exact F.realTimeKernel_eq_withDensity_upperScalarDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht _
  have hInt : Integrable (determinantKernel (d t) x.val) M :=
    (integrable_determinantKernel_of_scalar μ (d t) x.val hp).integrableOn
  have hTest (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f)
      (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, determinantKernel (d t) x.val y * f y ∂M := by
    obtain ⟨C,hC,hBound⟩ := hBound
    rw [integral_oneWallUpperCollisionKilledLaw_eq V X R D L hb hρ hNoise hNullA hPaths hVector
      x.property.1 t f hf C hC hBound]
    exact integral_alternating_of_killed_scalar_rows μ (d t) x.val q
      (fun _ => hd.of_uncurry_left)
      (fun i => F.upperScalarDensity_nonneg G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht (x.val i))
      hp hRow f hf C hC hBound
  have hEq : determinantKernel (d t) x.val =ᵐ[M] determinantKernel (p t u v) x.val := by
    rw [hM]
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
    exact F.determinantKernel_upperScalarDensity_eq G R D hNull hc hk L hb hρ hNoise u v t x.property.2 hy.2
  change (0 ≤ᵐ[_] determinantKernel (p t u v) x.val) ∧ ν = _
  rw [← hM]
  refine ⟨?_,?_⟩
  · filter_upwards [ae_nonneg_of_bounded_test_integrals ν M _ hInt hTest,hEq] with y hy he
    exact he ▸ hy
  · rw [measure_eq_withDensity_of_bounded_test_integrals ν M _ hInt hTest]
    exact withDensity_congr_ae (hEq.mono (fun _ he => congrArg ENNReal.ofReal he))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
