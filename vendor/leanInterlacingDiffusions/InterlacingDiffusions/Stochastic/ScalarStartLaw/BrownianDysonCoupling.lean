module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonKernels
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings

/-! Proposition 3.2 of arXiv:1607.07182v3. The strict-start full-line
reflected Brownian coupling, with both actual Dyson Markov laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon RandomInitialSourceBrownianBasis

/-- The Gaussian Vandermonde transforms as a time-homogeneous Markov
transition family on the strict chamber. -/
def gaussianDysonTransitions (n : ℕ) : MarkovTransitionFamily (StrictY n) where
  kernel s t := gaussianDyson n (t-s)
  markov s t := isMarkovKernel_gaussianDyson n (t-s)
  identity s := by simp
  composition s t u hst htu := by
    rw [← gaussianDyson_add,add_comm,tsub_add_tsub_cancel htu hst]

private theorem gaussianDyson_naturalMarkov_of_coordinates {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {n : ℕ}
    (Z : ℝ≥0 → Ω → interiorStrictChamber (univ : Set ℝ) n)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily (interiorStrictChamber (univ : Set ℝ) n))
    (hM : HasNaturalMarkovProperty ν Z hZ M)
    (hKernel : ∀ s t, s ≤ t → ∀ x,
      (M.kernel s t x).map (fullLineBrownianChamberEquiv n) =
        gaussianDyson n (t-s) (fullLineBrownianChamberEquiv n x)) :
    HasNaturalMarkovProperty ν (fun t => fullLineBrownianChamberEquiv n ∘ Z t)
      (fun t => ((fullLineBrownianChamberEquiv n).measurable.comp (hZ t).measurable).stronglyMeasurable)
      (gaussianDysonTransitions n) := by
  let e := fullLineBrownianChamberEquiv n
  apply HasNaturalMarkovProperty.project ν Z hZ M hM e e.measurable
  intro s t hst
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
  ext1 x
  rw [Kernel.map_apply _ e.measurable,Kernel.comap_apply]
  exact hKernel s t hst x

/-- Continuous physical positions, two regulator rows and the upper
Brownian drivers in the full-line unequal coupling. -/
abbrev BrownianDysonPath (n : ℕ) :=
  C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n))

attribute [local instance] gaussianSequenceMeasure_probability completion_probability
  constructedBrownianDriverMeasure_probability

local notation "R" => fullLineBrownianR
local notation "hc" => (mem_univ (0 : ℝ))
local notation "F" => KernelFamilies.primal (canonicalKernelFamilies R hc)
local notation "G" => KernelFamilies.dual (canonicalKernelFamilies R hc)
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "A" => fullLineBrownianA

set_option maxHeartbeats 4500000 in
/-- Strict-start full-line Proposition 3.2. The deterministic upper
start and the Brownian link give the literal joint initial law. The
same continuous positions solve the reflected Brownian equations and
both position rows have the stated Gaussian Dyson Markov laws. -/
theorem proposition32 {n : ℕ} (x : StrictX (n+1)) :
    ∃ (ν : Measure (BrownianDysonPath (n+1)))
      (X : ℝ≥0 → BrownianDysonPath (n+1) → StrictY (n+2))
      (Y : ℝ≥0 → BrownianDysonPath (n+1) → StrictY (n+1))
      (hν : IsProbabilityMeasure ν),
      letI := hν
      ∃ (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t)),
        HasCanonicalReflectedSDER ν A fullLineBrownianB univ (InterlacingWallIndices.unequal (n+1)) ∧
        iIndepFun (fun (i : Fin (n+2)) (f : BrownianDysonPath (n+1)) =>
          (canonicalReflectedDriver i).comp f) ν ∧
        IndepFun (fun f : BrownianDysonPath (n+1) => canonicalReflectedDriverVector.comp f)
          (fun f => canonicalReflectedLowerRow.comp f) ν ∧
        (∀ᵐ f ∂ν, ∀ t, unequalInterlaces (f t).1.1 (f t).1.2 ∧
          (X t f).val = (f t).1.1 ∧ (Y t f).val = (f t).1.2) ∧
        ν.map (X 0) = Measure.dirac x ∧
        ν.map (Y 0) = brownianLiveKernel (n+1) x ∧
        ν.map (fun f => (X 0 f,Y 0 f)) = (brownianLiveKernel (n+1) x).map (Prod.mk x) ∧
        HasNaturalMarkovProperty ν X hX (gaussianDysonTransitions (n+2)) ∧
        HasNaturalMarkovProperty ν Y hY (gaussianDysonTransitions (n+1)) := by
  let eX := fullLineBrownianChamberEquiv (n+2)
  let eY := fullLineBrownianChamberEquiv (n+1)
  let xx := eX.symm x
  let h := fullLineBrownianWeight (n+1)
  let w := gtFibreNormalizer R 0 1 h
  have hLp : LipschitzOnWith 0 fullLineBrownianB univ := (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  have hLd : LipschitzOnWith 0 (fun r => deriv A r - fullLineBrownianB r) univ := by
    rw [fullLineBrownian_dualDrift]
    exact hLp
  have hk : (0 : ℝ) < 1 := one_pos
  have hkd : 0 < 1 / (A 0 * 1) := one_div_pos.mpr (mul_pos (fullLineBrownianR.positive _ hc) hk)
  have hN : ∀ (s : ℝ) (_ : s ∈ (univ : Set ℝ)) (r : ℝ) (_ : r ∈ (univ : Set ℝ)), s ≠ r →
      (Real.sqrt (2 * A s) - Real.sqrt (2 * A r))^2 ≤ (0 : ℝ) * (fun z : ℝ => z) |s-r| := by
    intros
    norm_num [fullLineBrownianA]
  have hEigen := fullLineBrownian_actualKM_eigen (n := n+1) G fullLineBrownianR.dual
    fullLineBrownian_dualDrift hNull hkd
  obtain ⟨_,ν,_,hν,hSDER,_,hInd,hFresh,hInterlace,_,_,_,hXread,hYread,
    hInitX,_,hInitJ,hJoint,hUpper,hLower⟩ :=
    actualFellerUnequalConstructedBrownianCoupling_nonregular_BC R hc hk xx 0 h
      hc fullLineBrownian_lowerSigma fullLineBrownian_upperSigma 0 0 0 hLp hLd
      scalarLinearYWModulus hN (measurable_fullLineBrownianWeight (n+1))
      (fullLineBrownianWeight_pos_fin (n+1)) hEigen fullLineBrownian_fibre_pos_fin
  let _ := hν
  obtain ⟨MX,hXm,hXK,hX⟩ := hUpper
  obtain ⟨MY,hYm,hYK,hY⟩ := hLower
  obtain ⟨J,hJm,_,_⟩ := hJoint
  let z₀ := StrictUnequalInitialFibre.pair fullLineBrownianR.ordConnected (StrictUnequalInitialFibre.midpoint xx)
  let X₀ (t : ℝ≥0) (f : BrownianDysonPath (n+1)) :=
    observationIn xx (fun z : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) => z.1.1) (f t)
  let Y₀ (t : ℝ≥0) (f : BrownianDysonPath (n+1)) :=
    observationIn (liveYProjection z₀) (fun z : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) => z.1.2) (f t)
  let J₀ (t : ℝ≥0) (f : BrownianDysonPath (n+1)) := observationIn z₀ (fun z => z.1) (f t)
  change ∀ t, StronglyMeasurable (X₀ t) at hXm
  change ∀ t, StronglyMeasurable (Y₀ t) at hYm
  change ∀ t, StronglyMeasurable (J₀ t) at hJm
  let X (t : ℝ≥0) := eX ∘ X₀ t
  let Y (t : ℝ≥0) := eY ∘ Y₀ t
  have hXm' (t : ℝ≥0) : StronglyMeasurable (X t) :=
    (eX.measurable.comp (hXm t).measurable).stronglyMeasurable
  have hYm' (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    (eY.measurable.comp (hYm t).measurable).stronglyMeasurable
  have hW : Measurable w := by
    let _ := physicalWeightedFibreKernel_isSFinite fullLineBrownianR.isOpen
      (isClosed_unequalInterlacing (n+1))
      (actualPhysicalDualSpeed_ne_top (I := univ) (a := A) (b := fullLineBrownianB) (c := 0) (k := 1))
    apply measurable_kernelNormalizer
    exact (measurable_fullLineBrownianWeight (n+1)).comp measurable_liveYProjection
  have hDX : HasNaturalMarkovProperty ν X hXm' (gaussianDysonTransitions (n+2)) := by
    apply gaussianDyson_naturalMarkov_of_coordinates X₀ hXm MX hX
    intro s t _ z
    rw [hXK]
    exact fullLineBrownian_actualDoob_map F R rfl hNull hk (t-s) w hW
      fullLineBrownian_fibre_ratio z
  have hDY : HasNaturalMarkovProperty ν Y hYm' (gaussianDysonTransitions (n+1)) := by
    apply gaussianDyson_naturalMarkov_of_coordinates Y₀ hYm MY hY
    intro s t _ z
    rw [hYK]
    exact fullLineBrownian_actualDoob_map G fullLineBrownianR.dual fullLineBrownian_dualDrift hNull hkd
      (t-s) h (measurable_fullLineBrownianWeight (n+1)) (fun _ _ => rfl) z
  have hX0 : ν.map (X 0) = Measure.dirac x := by
    change ν.map (eX ∘ X₀ 0) = _
    rw [← Measure.map_map eX.measurable (hXm 0).measurable,hInitX,Measure.map_dirac' eX.measurable]
    exact congrArg Measure.dirac (eX.apply_symm_apply x)
  have hRead : (eY ∘ liveYProjection) ∘ J₀ 0 =ᵐ[ν] Y 0 := by
    filter_upwards [hYread] with f hf
    apply congrArg eY
    apply Subtype.ext
    exact (congrArg Prod.snd (hf 0).2).trans (hf 0).1.symm
  have hY0 : ν.map (Y 0) = brownianLiveKernel (n+1) x := by
    rw [← Measure.map_congr hRead,← Measure.map_map (eY.measurable.comp measurable_liveYProjection)
      (hJm 0).measurable,hInitJ]
    rw [Measure.dirac_bind (Kernel.measurable _),← Measure.map_map eY.measurable
      measurable_liveYProjection,← Kernel.map_apply _ measurable_liveYProjection]
    change (gtLowerLink R 0 1 h xx).map eY = _
    rw [(fullLineBrownian_fibre xx).2]
    exact congrArg (brownianLiveKernel (n+1)) (eX.apply_symm_apply x)
  have hXY0 : ν.map (fun f => (X 0 f,Y 0 f)) =
      (brownianLiveKernel (n+1) x).map (Prod.mk x) := by
    have hX₀ : HasLaw (X 0) (Measure.dirac x) ν :=
      ⟨(hXm' 0).measurable.aemeasurable,hX0⟩
    have he : (fun f => (X 0 f,Y 0 f)) =ᵐ[ν] Prod.mk x ∘ Y 0 :=
      hX₀.ae_eq_of_dirac.mono fun f hf => congrArg (fun u => (u,Y 0 f)) hf
    have hMk : Measurable (Prod.mk x : StrictY (n+1) → StrictY (n+2) × StrictY (n+1)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_congr he,← Measure.map_map hMk (hYm' 0).measurable,hY0]
  refine ⟨ν,X,Y,hν,hXm',hYm',hSDER,hInd,hFresh,?_,hX0,hY0,hXY0,hDX,hDY⟩
  filter_upwards [hInterlace,hXread,hYread] with f hInt hXR hYR t
  exact ⟨(hInt t).1,hXR t,(hYR t).1⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
