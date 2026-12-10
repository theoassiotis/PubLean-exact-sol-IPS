module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.OneWallRegularWeightedFibreKernel

/-! The lower-eigenfunction Doob transform of the actual two-wall block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "Y" => interiorStrictChamber I n
local notation "Live" => twoRegularUnequalBlockLiveSet l u n
local notation "Π" => liveYProjectionKernel weak J I
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "Khat" => actualFellerKMKernel (n := n) G Rd hNull hc hkhat
local notation "Q" => F.actualTwoRegularUnequalSemigroupKernel (n := n) hlu hNull Lb hb R G hc

/-- Weight the original joint transition only by the lower observation.
Both physical reflecting walls remain in the starting carrier. -/
def actualTwoRegularUnequalYDoobKernel (t : ℝ≥0) (η : ℝ≥0∞) (h : Y → ℝ≥0∞) :
    Kernel Live Live :=
  letI := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n) hlu hNull Lb hb R G hc t
  hTransform (Q t) η (h ∘ liveYProjection)

local notation "Qh" => F.actualTwoRegularUnequalYDoobKernel (n := n) hlu hNull Lb hb R G hc

/-- The row measure has the source factor `exp(-λt) h(y') / h(y)`. -/
theorem actualTwoRegularUnequalYDoobKernel_apply (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (z : Live) :
    Qh t (fellerDoobEigenvalue rate t) h z =
      (Q t z).withDensity (fun z' =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h (liveYProjection z') / h (liveYProjection z)) := by
  let _ := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n) hlu hNull Lb hb R G hc t
  simp only [actualTwoRegularUnequalYDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Q t)
    (measurable_weight (hh.comp measurable_liveYProjection) (hh.comp measurable_liveYProjection) _) z

/-- Every positive-time transformed row has strictly ordered interior
upper observations, including rows from a physical reflecting wall. -/
theorem actualTwoRegularUnequalYDoobKernel_ae_upper_strictInterior {t : ℝ≥0} (ht : 0 < t)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h) (z : Live) :
    ∀ᵐ z' ∂Qh t (fellerDoobEigenvalue rate t) h z,
      z'.val.1 ∈ interiorStrictChamber I (n+1) := by
  rw [F.actualTwoRegularUnequalYDoobKernel_apply hlu hNull Lb hb R G hc t rate h hh]
  have hSupport : ∀ᵐ z' ∂Q t z, z'.val.1 ∈ interiorStrictChamber I (n+1) := by
    have he : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe
      (measurableSet_twoRegularBlockLiveCarrier weak (isClosed_unequalInterlacing n))
    have hMap : (∀ᵐ w ∂Measure.map (Subtype.val : Live → Pair) (Q t z),
        w.1 ∈ interiorStrictChamber I (n+1)) ↔
        ∀ᵐ w ∂Q t z, w.val.1 ∈ interiorStrictChamber I (n+1) := he.ae_map_iff
    apply hMap.mp
    rw [F.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull Lb hb R G hc t ht,
      F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc ⟨t,ht⟩ z]
    apply (ae_terminalInterlacingVolume_strictUpper R.isOpen (isClosed_unequalInterlacing n) ?_).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
    intro w hw
    exact Fin.monotone_iff_le_succ.mpr (fun i => (hw i).1.trans (hw i).2)
  exact hSupport.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- The actual live Doob kernel projects to the actual strict dual Doob
kernel. The lower eigenfunction is positive and finite at every live lower
row and its eigenrelation is required for the given time. -/
theorem actualTwoRegularUnequalYDoobKernel_projection (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let Pdual := actualFellerKMDoobKernel G Rd hNull hc hkhat t (fellerDoobEigenvalue rate t) h
    IsMarkovKernel (Qh t (fellerDoobEigenvalue rate t) h) ∧
      IsMarkovKernel Pdual ∧ Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h = Pdual ∘ₖ Π := by
  let _ := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n) hlu hNull Lb hb R G hc t
  let _ := actualFellerKMKernel_isFinite (n := n) G Rd hNull hc hkhat t
  exact projected_hTransform measurable_liveYProjection (Q t) (Khat t)
    (F.actualTwoRegularUnequalSemigroupKernel_project_y (n := n) hlu hNull Lb hb R G hc t)
    hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) hEigen

/-- The actual projected eigenrelation normalizes the full joint
semigroup as soon as its Chapman–Kolmogorov law is available. -/
theorem actualTwoRegularUnequalYDoobKernel_semigroup_of_add (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hAdd : ∀ s t : ℝ≥0, Q (s+t) = Q t ∘ₖ Q s) :
    let T (t : ℝ≥0) := Qh t (fellerDoobEigenvalue rate t) h
    T 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (T t)) ∧ ∀ s t, T (s+t) = T t ∘ₖ T s := by
  let _ (t : ℝ≥0) := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n) hlu hNull Lb hb R G hc t
  exact hTransform_semigroup Q (fellerDoobEigenvalue rate) (hh.comp measurable_liveYProjection)
    (fun z => hhPosFin (liveYProjection z)) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate)
    (F.actualTwoRegularUnequalSemigroupKernel_zero (n := n) hlu hNull Lb hb R G hc) hAdd
    (fun t => eigen_comp_projection measurable_liveYProjection (Q t) (Khat t)
      (F.actualTwoRegularUnequalSemigroupKernel_project_y (n := n) hlu hNull Lb hb R G hc t)
      hh (hEigen t))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
