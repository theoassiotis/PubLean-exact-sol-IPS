module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualNonregularTerminalProjection
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import InterlacingDiffusions.Kernel.DensityComposition

/-! Joint Borel measurability and the actual positive-time block kernels
on the full live carrier in the nonregular endpoint regimes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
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
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "mhat" => scalarScaleDensity a b c k

variable {nx ny : ℕ} (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
  (rank : Matrix (Fin nx) (Fin ny) ℝ)

local notation "S" => interlacingLiveSet weak I I
local notation "μ" => interlacingLiveVolume weak I I

def actualFellerBlockDensity (t : ℝ≥0) (z z' : S) : ℝ :=
  diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat z.val.1 z'.val.1 z.val.2 z'.val.2

local notation "q" => actualFellerBlockDensity F G R hNull hc hk weak rank

/-- Fixed-positive-time joint continuity on all interior live starts
and targets, including weak reflection faces. -/
theorem continuous_actualFellerBlockDensity {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Continuous (Function.uncurry (q t)) := by
  let xp (z : S) (i : Fin nx) : I := ⟨z.val.1 i,z.property.2.2.1 i⟩
  let yp (z : S) (j : Fin ny) : I := ⟨z.val.2 j,z.property.2.2.2 j⟩
  have hx (i : Fin nx) : Continuous (fun z => xp z i) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hy (j : Fin ny) : Continuous (fun z => yp z j) :=
    ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  obtain ⟨J,_⟩ := exists_actualFellerBlock_joint_row_families F G R hNull hc hk hv hLower hUpper rank xp yp hx hy
  let zCoord (i : Fin nx ⊕ Fin ny) (z : S) : ℝ := Sum.elim z.val.1 z.val.2 i
  have hc' (i : Fin nx ⊕ Fin ny) : Continuous (zCoord i) := by
    cases i with
    | inl i => exact continuous_subtype_val.comp (hx i)
    | inr i => exact continuous_subtype_val.comp (hy i)
  have hm (z : S) (i : Fin nx ⊕ Fin ny) : zCoord i z ∈ I := by
    cases i with
    | inl i => exact (xp z i).property
    | inr i => exact (yp z i).property
  have hEntry (i j : Fin nx ⊕ Fin ny) :=
    (J i j).value.comp_continuous
      (((continuous_const.prodMk ((hc' i).comp continuous_fst)).prodMk continuous_snd) :
        Continuous (fun u : S × S => (((t : ℝ),zCoord i u.1),u.2)))
      (fun u => ⟨⟨NNReal.coe_pos.mpr ht,hm u.1 i⟩,mem_univ _⟩)
  change Continuous (fun u : S × S => (diffusionBlockMatrix rank (p t) (F.absorbedRealCDF t)
    (phat t) mhat u.1.val.1 u.2.val.1 u.1.val.2 u.2.val.2).det)
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [diffusionBlockRows,xp,yp,zCoord,Function.comp_def,Sum.elim_inl,
      actualLifetimeRegularDensityReal,Real.toNNReal_coe] using! hEntry (.inl i) (.inl j)
  · simpa only [diffusionBlockRows,xp,yp,zCoord,Function.comp_def,Sum.elim_inl,
      actualLifetimeRegularDensityReal,Real.toNNReal_coe] using! hEntry (.inl i) (.inr j)
  · simpa only [diffusionBlockRows,xp,yp,zCoord,Function.comp_def,Sum.elim_inr,
      actualLifetimeRegularDensityReal,Real.toNNReal_coe] using! hEntry (.inr i) (.inl j)
  · simpa only [diffusionBlockRows,xp,yp,zCoord,Function.comp_def,Sum.elim_inr,
      actualLifetimeRegularDensityReal,Real.toNNReal_coe] using! hEntry (.inr i) (.inr j)

include R in
theorem liveVolume_sFinite (hw : IsClosed weak) : SFinite μ := by
  let _ : LocallyCompactSpace S := interlacingLiveSet_locallyCompactSpace hw
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let _ : IsFiniteMeasureOnCompacts μ := interlacingLiveVolume_finite_on_compacts hw
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  infer_instance

/-- The actual positive-time determinant kernel on the full live carrier. -/
def actualFellerBlockKernel (hw : IsClosed weak) (t : ℝ≥0) : Kernel S S :=
  let _ : SFinite μ := liveVolume_sFinite R weak hw
  if t = 0 then Kernel.id else densityKernel μ (fun z z' => ENNReal.ofReal (q t z z'))

@[simp] theorem actualFellerBlockKernel_zero (hw : IsClosed weak) :
    actualFellerBlockKernel F G R hNull hc hk weak rank hw 0 = Kernel.id := by
  simp only [actualFellerBlockKernel,ite_true]

theorem actualFellerBlockKernel_apply (hw : IsClosed weak) {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    actualFellerBlockKernel F G R hNull hc hk weak rank hw t z =
      (μ).withDensity (fun z' => ENNReal.ofReal (q t z z')) := by
  let _ : SFinite μ := liveVolume_sFinite R weak hw
  have hm : Measurable (Function.uncurry (fun u v => ENNReal.ofReal (q t u v))) :=
    ENNReal.measurable_ofReal.comp (continuous_actualFellerBlockDensity F G R hNull hc hk
      weak rank hv hLower hUpper ht).measurable
  have h := densityKernel_apply μ hm z
  simpa only [actualFellerBlockKernel,ite_eq_right ht.ne'] using h

theorem actualFellerBlockKernel_map_snd (hw : IsClosed weak) {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    Measure.map (fun z' : S => z'.val.2) (actualFellerBlockKernel F G R hNull hc hk weak rank hw t z) =
      Measure.map Prod.snd ((terminalInterlacingVolume weak I).withDensity
        (fun z' => ENNReal.ofReal (diffusionBlockDensity rank (p t) (F.absorbedRealCDF t)
          (phat t) mhat z.val.1 z'.1 z.val.2 z'.2))) := by
  let d (z' : (Fin nx → ℝ) × (Fin ny → ℝ)) := ENNReal.ofReal
    (diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat z.val.1 z'.1 z.val.2 z'.2)
  rw [actualFellerBlockKernel_apply F G R hNull hc hk weak rank hw hv hLower hUpper ht z]
  change Measure.map (Prod.snd ∘ (Subtype.val : S → _))
      ((μ).withDensity (fun z' => d z'.val)) = _
  rw [← Measure.map_map measurable_snd measurable_subtype_coe]
  exact congrArg (Measure.map Prod.snd)
    (map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume hw R.isOpen d)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
