module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockSignLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalMarginal
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import InterlacingDiffusions.Geometry

/-! The literal positive-time regular wall block gives a Borel kernel on the half-closed starting carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
set_option Elab.async false
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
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
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

variable {nx ny : ℕ}
local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)

variable (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Terminal" => interlacingLiveSet weak I I

local notation "Q" => fun (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x z : Pair) =>
  diffusionBlockDensity rank (p t.val u v) (F.absorbedRealCDF t.val) (phat t.val) mhat x.1 z.1 x.2 z.2

/-- The regular half-closed live carrier is Borel in the ambient pair. -/
theorem measurableSet_oneWallBlockLiveCarrier (hI : IsOpen I) (hw : IsClosed weak) :
    MeasurableSet Live := by
  have hP : MeasurableSet {z : Pair | ∀ i, z.1 i ∈ insert wall I} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (hI.measurableSet.insert wall).preimage ((measurable_pi_apply i).comp measurable_fst)
  have hQ : MeasurableSet {z : Pair | ∀ j, z.2 j ∈ I} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => hI.measurableSet.preimage ((measurable_pi_apply j).comp measurable_snd)
  change MeasurableSet (weak ∩ ((Prod.snd ⁻¹' strictChamber ny) ∩
    ({z : Pair | ∀ i, z.1 i ∈ insert wall I} ∩ {z : Pair | ∀ j, z.2 j ∈ I})))
  exact hw.measurableSet.inter (((measurableSet_strictChamber ny).preimage measurable_snd).inter (hP.inter hQ))

/-- The very same scalar determinant as in the source, set to zero
outside the reference measure's interior terminal chamber. -/
def actualOneWallBlockTerminalDensity
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) (z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (Set.indicator Terminal (Q rank t x.val) z)

include q₀ huv hEnd in
/-- The actual block density is jointly Borel in the true half-closed
source and the ambient terminal pair, for each positive elapsed time. -/
theorem measurable_actualOneWallBlockTerminalDensity (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    Measurable (Function.uncurry
      (F.actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise u v weak rank t)) := by
  let f (x : Live) (z : Pair) : ℝ := Set.indicator Terminal (Q rank t x.val) z
  have hJ : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      by_cases hz : z ∈ Terminal
      · let g (x : Live) : (Fin nx ⊕ Fin ny) → ℝ := Sum.elim x.val.1 x.val.2
        have hg : Continuous g := by
          apply continuous_pi
          intro i
          cases i with
          | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
          | inr i => exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
        have hInto (x : Live) : g x ∈
            univ.pi (Sum.elim (fun _ : Fin nx => insert wall I) (fun _ : Fin ny => I)) := by
          apply mem_univ_pi.mpr
          intro i
          cases i with
          | inl i => exact x.property.2.2.1 i
          | inr i => exact x.property.2.2.2 i
        have hc := F.actualOneWallBlockDensity_continuousOn_start G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd rank t.property z.1 z.2 hz.2.2.1 hz.2.2.2
        simpa only [f,indicator_of_mem hz,g,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
          using hc.comp_continuous hg hInto
      · simpa only [f,indicator_of_notMem hz] using (continuous_const : Continuous (fun _ : Live => (0 : ℝ)))
    · intro x
      exact F.measurable_actualOneWallBlockDensity_terminal_indicator G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd weak hw rank t.property x.val.1 x.val.2 x.property.2.2.1 x.property.2.2.2
  exact hJ.ennreal_ofReal

/-- Ambient realization of the actual one-wall block against the physical
interior terminal volume. The positive-time kernel remains defined on
regular physical wall starts. -/
def actualOneWallAmbientBlockKernel (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    Kernel Live Pair := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  exact densityKernel (terminalInterlacingVolume weak I)
    (F.actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise u v weak rank t)

include q₀ huv hEnd in
/-- Each ambient row is the literal determinant measure on the physical
reference volume, with no extra terminal constraint on its integrand. -/
theorem actualOneWallAmbientBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    F.actualOneWallAmbientBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak rank t x =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (Q rank t x.val z)) := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  unfold actualOneWallAmbientBlockKernel
  rw [densityKernel_apply _ (F.measurable_actualOneWallBlockTerminalDensity G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd weak hw rank t)]
  apply withDensity_congr_ae
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  filter_upwards [hA] with z hz
  simp only [actualOneWallBlockTerminalDensity,indicator_of_mem hz]

/-- Actual regular transition kernel with the same half-closed type for
starts and target values. Its rows are supported on the physical interior. -/
def actualOneWallBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) : Kernel Live Live :=
  (F.actualOneWallAmbientBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak rank t).comapRight
    (MeasurableEmbedding.subtype_coe (measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen hw))

include q₀ huv hEnd in
/-- Re-embedding the carrier-valued transition gives exactly the original
ambient determinant measure. -/
theorem map_actualOneWallBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    Measure.map (Subtype.val : Live → Pair)
      (F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t x) =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (Q rank t x.val z)) := by
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen hw)
  rw [actualOneWallBlockKernel,Kernel.comapRight_apply,emb.map_comap,Subtype.range_coe,
    F.actualOneWallAmbientBlockKernel_apply G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd weak hw rank t x]
  apply Measure.restrict_eq_self_of_ae_mem
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  exact hA.mono fun z hz =>
    ⟨hz.1,hz.2.1,fun i => mem_insert_of_mem wall (hz.2.2.1 i),hz.2.2.2⟩


include q₀ huv hEnd in
/-- Every positive-time row is supported in the original physical
interior, including rows whose primal start is at the reflecting wall. -/
theorem actualOneWallBlockKernel_ae_terminalInterior (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    ∀ᵐ z ∂F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t x,
      Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m := by
  have hS := measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen hw
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe hS
  let μ := F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t x
  let good (z : Pair) : Prop := Sum.elim z.1 z.2 ∘ r ∈ scalarInteriorProduct I m
  change ∀ᵐ z ∂μ, good z.val
  have hIff : (∀ᵐ z ∂μ.map (Subtype.val : Live → Pair), good z) ↔ (∀ᵐ z ∂μ, good z.val) :=
    emb.ae_map_iff
  refine hIff.mp ?_
  rw [show μ.map Subtype.val =
    (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (Q rank t x.val z)) from
    F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd weak hw rank t x]
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  filter_upwards [hA] with z hz j
  rcases hr : r j with i | i
  · simpa only [Function.comp_apply,hr,Sum.elim_inl] using hz.2.2.1 i
  · simpa only [Function.comp_apply,hr,Sum.elim_inr] using hz.2.2.2 i

include q₀ huv hEnd in
/-- A row of the half-closed kernel acts on ranked compact tests by
integrating the original signed block when its density is integrable and
nonnegative on the physical terminal carrier. -/
theorem integral_rankedLiveCompactFunction_actualOneWallBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) (f : C_c((Fin m → ℝ), ℝ))
    (hInt : Integrable (Q rank t x.val) (terminalInterlacingVolume weak I))
    (hNonneg : ∀ᵐ z ∂terminalInterlacingVolume weak I, 0 ≤ Q rank t x.val z) :
    (∫ z : Live, rankedLiveCompactFunction r f z
      ∂F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t x) =
      ∫ z, Q rank t x.val z * f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  let κ := F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t
  let e := rankedTerminalPairEquiv r
  let g (z : Pair) := f (e.symm z)
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen hw)
  have he (z : Live) : e.symm z.val = Sum.elim z.val.1 z.val.2 ∘ r := by
    simpa only [e,MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm z.val)).symm
  calc
    _ = ∫ z : Live, g z.val ∂κ x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [g,he,rankedLiveCompactFunction_apply]
    _ = ∫ z, g z ∂(Measure.map (Subtype.val : Live → Pair) (κ x)) := (emb.integral_map g).symm
    _ = ∫ z, g z ∂(terminalInterlacingVolume weak I).withDensity
        (fun z => ENNReal.ofReal (Q rank t x.val z)) := by
      rw [F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd weak hw rank t x]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hInt.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hNonneg] with z hz
      simp only [ENNReal.toReal_ofReal hz,smul_eq_mul,g,e]

include q₀ huv hEnd in
/-- An ambient row mass bound transports to the actual half-closed
transition kernel. This is applied to the checked collision-killed
terminal marginal. -/
theorem actualOneWallBlockKernel_isFinite_of_terminal_mass_le_one (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime)
    (hMass : ∀ x : Live,
      ((terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (Q rank t x.val z))) univ ≤ 1) :
    IsFiniteKernel (F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak hw rank t) := by
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  intro x
  have h := hMass x
  rw [← F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd weak hw rank t x,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ] at h
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
