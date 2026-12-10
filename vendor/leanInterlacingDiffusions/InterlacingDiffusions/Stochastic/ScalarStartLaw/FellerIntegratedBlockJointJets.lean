module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockScalarRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityCJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.JointFellerBEntryJets

/-! Actual scalar densities and absorbed CDFs yield continuous integrated
block jets for both interlacing sizes. -/

@[expose] public section
noncomputable section

open Set Matrix Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)
local notation "hD₀" => (isOpen_Ioi.prod R.isOpen)

set_option maxHeartbeats 1800000 in
/-- The four genuine joint scalar row families of the literal actual block,
together with their backwards equations. This supplies the row hypotheses
in the compact stopped-prefix mean. -/
theorem exists_actualFellerBlock_joint_row_families
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤)
    {T : Type*} [MetricSpace T] {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j)) :
    let X (z : T) (j : Fin nx) := (xp z j).val
    let Y (z : T) (j : Fin ny) := (yp z j).val
    ∃ K : ∀ i j, C12JointFamilyOn D₀
        (fun z t x => diffusionBlockRows rank p cdf phat mhat (X z) (Y z) i t x j),
      ∀ z i j t x, (t,x) ∈ D₀ →
        ((K i j).jets z).time t x =
          a x * ((K i j).jets z).hessian t x 1 1 +
          diffusionBlockRowCoefficient b (fun r => deriv a r-b r) i x * ((K i j).jets z).space t x 1 := by
  obtain ⟨JA,_,hA⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets F R hNull hc hk
  obtain ⟨JD,_,hD⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets G R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
  obtain ⟨JC,hC⟩ := exists_actualLifetimeRegularDensityReal_CEntry_joint_jets F R hNull hc hk
  have hB (i : Fin nx) (j : Fin ny) :
      ∃ JB : C12JointFamilyOn D₀ (fun z : I => fun t x => mhat z.val * (cdf t x z.val - rank i j)),
        ∀ (z : I) t x, (t,x) ∈ D₀ →
          (JB.jets z).time t x = a x * (JB.jets z).hessian t x 1 1 + b x * (JB.jets z).space t x 1 := by
    obtain ⟨JB,hPDE,hv,ht,hx,hxx⟩ :=
      F.exists_actualFellerB_joint_backward_jets R hNull hc hk G hq hLower hUpper (rank i j)
    let J : C12JointFamilyOn D₀ (fun z : I => fun t x =>
        scalarSpeedDensity a (fun r => deriv a r-b r) c (1/(a c*k)) z.val *
          (cdf t x z.val-rank i j)) := ⟨JB,hv,ht,hx,hxx⟩
    let J' : C12JointFamilyOn D₀ (fun z : I => fun t x =>
        mhat z.val * (cdf t x z.val - rank i j)) := J.congr hD₀ (fun z r _ => by
      dsimp only [uncurry]
      rw [R.dual_speedDensity hc z.property hk])
    exact ⟨J',hPDE⟩
  exact C12IntegratedBlock.exists_joint_scalar_block_rows rank p cdf phat mhat
    a b (fun x => deriv a x-b x) xp yp hxp hyp JA (fun i j => (hB i j).choose) JC JD
    hA (fun i j => (hB i j).choose_spec) hC hD

/-- Integrated jets and the backwards PDE of the literal actual block on
a continuously parameterized interior terminal domain. The endpoint
hypotheses are the ones needed for the actual absorbed CDF jets. -/
theorem exists_actualFellerIntegratedBlock_continuousFamily
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤)
    {T : Type*} [MetricSpace T] {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j)) :
    let X (z : T) (j : Fin nx) := (xp z j).val
    let Y (z : T) (j : Fin ny) := (yp z j).val
    let D (_ : Fin nx ⊕ Fin ny) := D₀
    ∃ J : ∀ z i j, C12JetsOn (D i)
        (fun t x => diffusionBlockRows rank p cdf phat mhat (X z) (Y z) i t x j),
      (∀ z i j t x, (t,x) ∈ D i →
        (J z i j).time t x = a x * (J z i j).hessian t x 1 1 +
          diffusionBlockRowCoefficient b (fun r => deriv a r-b r) i x * (J z i j).space t x 1) ∧
      (∀ θ, C12IntegratedBlock.ContinuousFamily rank p cdf phat mhat X Y D (fun _ => hD₀) J θ) := by
  let X (z : T) (j : Fin nx) := (xp z j).val
  let Y (z : T) (j : Fin ny) := (yp z j).val
  obtain ⟨K,hK⟩ :=
    exists_actualFellerBlock_joint_row_families F G R hNull hc hk hq hLower hUpper rank xp yp hxp hyp
  let J (z : T) (i j : Fin nx ⊕ Fin ny) := (K i j).jets z
  refine ⟨J,hK,?_⟩
  intro θ
  exact C12IntegratedBlock.continuousFamily_of_rows rank p cdf phat mhat X Y
    (fun _ => D₀) (fun _ => hD₀) J θ (fun i j => (K i j).value) (fun i j => (K i j).time)
    (fun i j => (K i j).space) (fun i j => (K i j).hessian)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
