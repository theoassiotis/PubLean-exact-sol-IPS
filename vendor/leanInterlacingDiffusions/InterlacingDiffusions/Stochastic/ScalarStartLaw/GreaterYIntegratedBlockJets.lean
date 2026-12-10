module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockScalarRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityCJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYConservativeCDFJets
public import InterlacingDiffusions.Analysis.ScalarAffineBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest

/-! Actual scalar densities and absorbed CDFs yield continuous integrated
block jets in the opposite unequal case. -/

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
theorem exists_actualFellerBlock_joint_row_families_of_both_primalN
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperN a b I c k q = ⊤)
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
  obtain ⟨JU,hU,hv,ht,hx,hxx⟩ :=
    F.exists_actualCDF_joint_backward_jets_of_both_primalN R hNull hc hk G hq hLower hUpper
  have hm : ContinuousOn (fun v : (ℝ × ℝ) × I => mhat v.2.val) (D₀ ×ˢ univ) :=
    (R.scaleDensity_continuousOn hc k).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun u _ => u.2.property)
  have hB (i : Fin nx) (j : Fin ny) :
      ∃ JB : C12JointFamilyOn D₀ (fun z : I => fun t x => mhat z.val * (cdf t x z.val - rank i j)),
        ∀ (z : I) t x, (t,x) ∈ D₀ →
          (JB.jets z).time t x = a x * (JB.jets z).hessian t x 1 1 + b x * (JB.jets z).space t x 1 := by
    let J (z : I) := (JU z).scalarAffine (mhat z.val) (rank i j)
    let K : C12JointFamilyOn D₀ (fun z : I => fun t x =>
      mhat z.val * (cdf t x z.val-rank i j)) :=
      ⟨J, hm.mul (hv.sub continuousOn_const), hm.mul ht, hm.smul hx, hm.smul hxx⟩
    exact ⟨K,fun z => (JU z).scalarAffine_backward a b (hU z) _ _⟩
  exact C12IntegratedBlock.exists_joint_scalar_block_rows rank p cdf phat mhat
    a b (fun x => deriv a x-b x) xp yp hxp hyp JA (fun i j => (hB i j).choose) JC JD
    hA (fun i j => (hB i j).choose_spec) hC hD

section Test

variable {A : Type*} [MeasurableSpace A] {nx ny : ℕ}
  (μ : Measure A) (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)

local notation "xpR" => (fun z j => (xp z j).val)
local notation "ypR" => (fun z j => (yp z j).val)

variable [MetricSpace A] [CompactSpace A] [BorelSpace A] [IsFiniteMeasure μ]
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperN a b I c k v = ⊤)

include hxp hyp hv hLower hUpper in
theorem continuousOn_actualFellerBlockTest_of_both_primalN (f : A → ℝ) (hf : Continuous f) (θ : ℝ) :
    ContinuousOn (Function.uncurry (actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ))
      (C12IntegratedBlock.domain (fun _ => D₀) θ) := by
  obtain ⟨K,_⟩ := exists_actualFellerBlock_joint_row_families_of_both_primalN
    F G R hNull hc hk hv hLower hUpper rank xp yp hxp hyp
  let J (z : A) (i j : Fin nx ⊕ Fin ny) := (K i j).jets z
  have hJ := C12IntegratedBlock.continuousFamily_of_rows rank p cdf phat mhat xpR ypR
    (fun _ => D₀) (fun _ => hD₀) J θ (fun i j => (K i j).value) (fun i j => (K i j).time)
    (fun i j => (K i j).space) (fun i j => (K i j).hessian)
  exact C12IntegratedBlock.continuousOn_test_action μ rank p cdf phat mhat xpR ypR
    (fun _ => D₀) (fun _ => hD₀) J θ hJ f hf


end Test

end InterlacingDiffusions.Stochastic.ScalarStartLaw
