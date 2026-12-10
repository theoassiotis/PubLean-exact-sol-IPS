module

public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCEntry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJointJets
import Mathlib.Tactic

/-! Literal regular-wall block rows from actual continued scalar laws. The
physical time derivatives are produced by the actual scalar evaluation theorem;
no time-jet witness or substitute block generator is supplied. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))



include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- All four actual regular block row families with their physical equations
and their physical primal-wall Neumann jets. Both literal rank conventions
are admitted by the unchanged fixed matrix rank. -/
theorem exists_actualRegularBlock_joint_row_families
    (u v : I) (huv : u.val < v.val)
    (n : ℕ) {T : Type*} [MetricSpace T] {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j)) :
    let fold := oneWallRegularArgument isLower wall
    let p (t x y : ℝ) := F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v (fold x) y
    let cdf (t x y : ℝ) := F.absorbedRealCDF t.toNNReal (fold x) y
    let phat := actualLifetimeRegularDensityReal G R.dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
    let mhat := scalarScaleDensity a b c k
    let X (z : T) (j : Fin nx) := (xp z j).val
    let Y (z : T) (j : Fin ny) := (yp z j).val
    let DX := Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n)
    let DY := Ioi (0 : ℝ) ×ˢ I
    let PX := Ioi (0 : ℝ) ×ˢ Icc (W.lower n) (W.upper n)
    let Dom : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => DX) (fun _ => DY)
    let Physical : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => PX) (fun _ => DY)
    ∃ K : ∀ i j, C12JointFamilyOn (Dom i)
        (fun z t x => diffusionBlockRows rank p cdf phat mhat (X z) (Y z) i t x j),
      (∀ z i j t x, (t,x)∈Physical i →
        ((K i j).jets z).time t x = a x * ((K i j).jets z).hessian t x 1 1 +
          diffusionBlockRowCoefficient b (fun r => deriv a r-b r) i x * ((K i j).jets z).space t x 1) ∧
      (∀ z (i : Fin nx) j t, 0<t → ((K (.inl i) j).jets z).space t wall 1=0) := by
  let fold := oneWallRegularArgument isLower wall
  let p (t x y : ℝ) := F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v (fold x) y
  let cdf (t x y : ℝ) := F.absorbedRealCDF t.toNNReal (fold x) y
  let phat := actualLifetimeRegularDensityReal G R.dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
  let mhat := scalarScaleDensity a b c k
  let DX := Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n)
  let DY := Ioi (0 : ℝ) ×ˢ I
  let PX := Ioi (0 : ℝ) ×ˢ Icc (W.lower n) (W.upper n)
  obtain ⟨JA,hA,hAw⟩ := F.exists_averagedDensity_joint_regular_backward_jets
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv n
  obtain ⟨JF,hF,hFw⟩ := F.exists_absorbedRealCDF_joint_regular_backward_jets
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv n
  obtain ⟨JC₀,hC₀⟩ := F.exists_averagedDensity_CEntry_joint_jets_oneWall
    G R hNull hc hk D L hb hρ hNoise q₀.property hEnd u v huv
  obtain ⟨JD,_hDt,hD⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets G R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
  have heq (z : I) : EqOn (uncurry (scalarBlockCEntry a b c k (fun t x =>
      F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v x z.val)))
      (uncurry (fun t x => -(mhat x)⁻¹ * deriv (fun r => p t r z.val) x)) DY := by
    intro tx htx
    dsimp [uncurry,scalarBlockCEntry,mhat]
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [oneWallRegularArgument_eventually_eq_self W R D htx.2] with r hr
    dsimp [p,fold]
    rw [hr]
  let JC : C12JointFamilyOn DY (fun z : I => fun t x => -(mhat x)⁻¹ * deriv (fun r => p t r z.val) x) :=
    JC₀.congr (isOpen_Ioi.prod R.isOpen) heq
  have hm : Continuous (fun z : I => mhat z.val) :=
    (R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)
  obtain ⟨K,hK,hKw⟩ := C12IntegratedBlock.exists_joint_regular_scalar_block_rows
    rank p cdf phat mhat a b a (fun r => deriv a r-b r) DX DY PX xp yp hxp hyp hm JA JF JC JD
    (fun z t x hx => hA z t hx.1 x hx.2)
    (fun z t x hx => hF z t hx.1 x hx.2) hC₀ hD wall (Ioi (0 : ℝ)) hAw hFw
  refine ⟨K,?_,hKw⟩
  intro z i j t x hx
  cases i with
  | inl i => exact hK z (.inl i) j t x hx
  | inr i => exact hK z (.inr i) j t x hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
