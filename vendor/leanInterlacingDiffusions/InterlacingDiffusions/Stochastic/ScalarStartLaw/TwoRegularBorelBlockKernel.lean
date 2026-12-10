module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalMarginal
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import InterlacingDiffusions.Geometry

/-! The literal two-wall block is a Borel transition kernel on the live
carrier with both closed primal endpoints. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option Elab.async false
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis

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

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

variable {nx ny : ℕ}
local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)

variable (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
local notation "Live" => interlacingLiveSet weak (J) I
local notation "Terminal" => interlacingLiveSet weak I I

local notation "density" => fun (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x z : Pair) =>
  diffusionBlockDensity rank (p t.val) (Q t.val) (phat t.val) mhat x.1 z.1 x.2 z.2

/-- The regular closed live carrier is Borel in the ambient pair. -/
theorem measurableSet_twoRegularBlockLiveCarrier (hw : IsClosed weak) : MeasurableSet Live :=
  interlacingLiveSet_measurableSet hw isClosed_Icc.isLocallyClosed isOpen_Ioo.isLocallyClosed

/-- The very same scalar determinant as in the source, set to zero
outside the reference measure's interior terminal chamber. -/
def actualTwoRegularBlockTerminalDensity
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) (z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (Set.indicator Terminal (density rank t x.val) z)

/-- The actual block density is jointly Borel in the true closed
source and the ambient terminal pair, for each positive elapsed time. -/
theorem measurable_actualTwoRegularBlockTerminalDensity (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    Measurable (Function.uncurry
      (F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak rank t)) := by
  let f (x : Live) (z : Pair) : ℝ := Set.indicator Terminal (density rank t x.val) z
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
            univ.pi (Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => I)) := by
          apply mem_univ_pi.mpr
          intro i
          cases i with
          | inl i => exact x.property.2.2.1 i
          | inr i => exact x.property.2.2.2 i
        have hc := F.actualTwoRegularBlockDensity_continuousOn_start hlu hNull Lb hb R G hc rank t.property z.1 z.2 hz.2.2.1 hz.2.2.2
        simpa only [f,indicator_of_mem hz,g,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
          using hc.comp_continuous hg hInto
      · simpa only [f,indicator_of_notMem hz] using (continuous_const : Continuous (fun _ : Live => (0 : ℝ)))
    · intro x
      exact F.measurable_actualTwoRegularBlockDensity_terminal_indicator hlu hNull Lb hb R G hc weak hw rank t.property x.val.1 x.val.2 x.property.2.2.2
  exact hJ.ennreal_ofReal

/-- Ambient realization of the actual two-wall block against the physical
interior terminal volume. The positive-time kernel remains defined on
regular physical wall starts. -/
def actualTwoRegularAmbientBlockKernel (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    Kernel Live Pair := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  exact densityKernel (terminalInterlacingVolume weak I)
    (F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak rank t)

/-- Each ambient row is the literal determinant measure on the physical
reference volume, with no extra terminal constraint on its integrand. -/
theorem actualTwoRegularAmbientBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    F.actualTwoRegularAmbientBlockKernel hlu hNull Lb hb R G hc weak rank t x =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z)) := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  unfold actualTwoRegularAmbientBlockKernel
  rw [densityKernel_apply _ (F.measurable_actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak hw rank t)]
  apply withDensity_congr_ae
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  filter_upwards [hA] with z hz
  simp only [actualTwoRegularBlockTerminalDensity,indicator_of_mem hz]

/-- Actual regular transition kernel with the same closed type for
starts and target values. Its rows are supported on the physical interior. -/
def actualTwoRegularBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) : Kernel Live Live :=
  (F.actualTwoRegularAmbientBlockKernel hlu hNull Lb hb R G hc weak rank t).comapRight
    (MeasurableEmbedding.subtype_coe (measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u) weak hw))

/-- Re-embedding the carrier-valued transition gives exactly the original
ambient determinant measure. -/
theorem map_actualTwoRegularBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    Measure.map (Subtype.val : Live → Pair)
      (F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t x) =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z)) := by
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u) weak hw)
  rw [actualTwoRegularBlockKernel,Kernel.comapRight_apply,emb.map_comap,Subtype.range_coe,
    F.actualTwoRegularAmbientBlockKernel_apply hlu hNull Lb hb R G hc weak hw rank t x]
  apply Measure.restrict_eq_self_of_ae_mem
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  exact hA.mono fun z hz =>
    ⟨hz.1,hz.2.1,fun i => Ioo_subset_Icc_self (hz.2.2.1 i),hz.2.2.2⟩


/-- Every positive-time row is supported in the original physical
interior, including rows whose primal start is at the reflecting wall. -/
theorem actualTwoRegularBlockKernel_ae_terminalInterior (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    ∀ᵐ z ∂F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t x,
      Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m := by
  have hS := measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u) weak hw
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe hS
  let μ := F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t x
  let good (z : Pair) : Prop := Sum.elim z.1 z.2 ∘ r ∈ scalarInteriorProduct I m
  change ∀ᵐ z ∂μ, good z.val
  have hIff : (∀ᵐ z ∂μ.map (Subtype.val : Live → Pair), good z) ↔ (∀ᵐ z ∂μ, good z.val) :=
    emb.ae_map_iff
  refine hIff.mp ?_
  rw [show μ.map Subtype.val =
    (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z)) from
    F.map_actualTwoRegularBlockKernel_apply hlu hNull Lb hb R G hc weak hw rank t x]
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hA : ∀ᵐ z ∂terminalInterlacingVolume weak I, z ∈ Terminal := ae_restrict_mem hT
  filter_upwards [hA] with z hz j
  rcases hr : r j with i | i
  · simpa only [Function.comp_apply,hr,Sum.elim_inl] using hz.2.2.1 i
  · simpa only [Function.comp_apply,hr,Sum.elim_inr] using hz.2.2.2 i

/-- A row of the closed kernel acts on ranked compact tests by
integrating the original signed block when its density is integrable and
nonnegative on the physical terminal carrier. -/
theorem integral_rankedLiveCompactFunction_actualTwoRegularBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) (f : C_c((Fin m → ℝ), ℝ))
    (hInt : Integrable (density rank t x.val) (terminalInterlacingVolume weak I))
    (hNonneg : ∀ᵐ z ∂terminalInterlacingVolume weak I, 0 ≤ density rank t x.val z) :
    (∫ z : Live, rankedLiveCompactFunction r f z
      ∂F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t x) =
      ∫ z, density rank t x.val z * f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  let κ := F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t
  let e := rankedTerminalPairEquiv r
  let g (z : Pair) := f (e.symm z)
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u) weak hw)
  have he (z : Live) : e.symm z.val = Sum.elim z.val.1 z.val.2 ∘ r := by
    simpa only [e,MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm z.val)).symm
  calc
    _ = ∫ z : Live, g z.val ∂κ x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [g,he,rankedLiveCompactFunction_apply]
    _ = ∫ z, g z ∂(Measure.map (Subtype.val : Live → Pair) (κ x)) := (emb.integral_map g).symm
    _ = ∫ z, g z ∂(terminalInterlacingVolume weak I).withDensity
        (fun z => ENNReal.ofReal (density rank t x.val z)) := by
      rw [F.map_actualTwoRegularBlockKernel_apply hlu hNull Lb hb R G hc weak hw rank t x]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hInt.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hNonneg] with z hz
      simp only [ENNReal.toReal_ofReal hz,smul_eq_mul,g,e]

/-- An ambient row mass bound transports to the actual closed
transition kernel. This is applied to the checked collision-killed
terminal marginal. -/
theorem actualTwoRegularBlockKernel_isFinite_of_terminal_mass_le_one (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime)
    (hMass : ∀ x : Live,
      ((terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z))) univ ≤ 1) :
    IsFiniteKernel (F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t) := by
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  intro x
  have h := hMass x
  rw [← F.map_actualTwoRegularBlockKernel_apply hlu hNull Lb hb R G hc weak hw rank t x,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ] at h
  exact h

/-- The live carrier for the unequal-size kernel at two regular walls. -/
def twoRegularUnequalBlockLiveSet (l u : ℝ) (n : ℕ) :
    Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
  interlacingLiveSet {z | unequalInterlaces z.1 z.2} (Icc l u) (Ioo l u)

local notation "UnequalLive" => twoRegularUnequalBlockLiveSet l u
local notation "unequalRank" => fun i j => if i.val ≤ j.val then (1 : ℝ) else 0

/-- The source's unequal-size positive-time block kernel on the physical
live carrier with both primal reflecting endpoints. -/
def actualTwoRegularUnequalBlockKernel {n : ℕ} (t : ScalarPositiveTime) :
    Kernel (UnequalLive n) (UnequalLive n) :=
  F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc
    {z | unequalInterlaces z.1 z.2} (isClosed_unequalInterlacing n) unequalRank t

/-- The new live kernel, viewed in the ambient coordinates, has exactly
the displayed unequal-size density against terminal interlacing volume. -/
theorem map_actualTwoRegularUnequalBlockKernel_apply {n : ℕ}
    (t : ScalarPositiveTime) (x : UnequalLive n) :
    Measure.map (Subtype.val : UnequalLive n → (Fin (n+1) → ℝ) × (Fin n → ℝ))
      (F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc t x) =
      (terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I).withDensity
        (fun z => ENNReal.ofReal (BlockFormula.unequalDensity (p t.val) (Q t.val)
          (phat t.val) mhat x.val.1 z.1 x.val.2 z.2)) := by
  simpa only [actualTwoRegularUnequalBlockKernel, twoRegularUnequalBlockLiveSet,
    BlockFormula.unequalDensity_eq_diffusionBlockDensity]
    using F.map_actualTwoRegularBlockKernel_apply hlu hNull Lb hb R G hc _
      (isClosed_unequalInterlacing n) unequalRank t x

/-- Projecting the unequal-size block kernel reads out the actual dual
collision-killed Karlin–McGregor law. -/
theorem map_snd_actualTwoRegularUnequalBlockKernel_apply {n : ℕ}
    (t : ScalarPositiveTime) (x : UnequalLive n) :
    Measure.map (fun z : UnequalLive n => z.val.2)
      (F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc t x) =
      actualLifetimeRegularKMMeasure G Rd hNull hc hkhat t.val x.val.2 := by
  rw [show (fun z : UnequalLive n => z.val.2) = Prod.snd ∘ Subtype.val from rfl,
    ← Measure.map_map measurable_snd measurable_subtype_coe,
    F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc t x]
  exact (F.actualTwoRegularUnequalDensity_terminal_marginal hlu hNull Lb hb R G hc t.property
    x.val.1 x.val.2 x.property.2.2.1 x.property.2.2.2 x.property.1).1

/-- The actual unequal-size live kernel has mass at most one in every row. -/
theorem actualTwoRegularUnequalBlockKernel_apply_univ_le_one {n : ℕ}
    (t : ScalarPositiveTime) (x : UnequalLive n) :
    (F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc t x) univ ≤ 1 := by
  have hm := F.actualTwoRegularUnequalDensity_terminal_mass_le_one hlu hNull Lb hb R G hc t.property
    x.val.1 x.val.2 x.property.2.2.1 x.property.2.2.2 x.property.1
  rwa [← F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc t x,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hm

/-- The unequal-size determinant gives a uniformly finite live kernel. -/
theorem actualTwoRegularUnequalBlockKernel_isFinite {n : ℕ} (t : ScalarPositiveTime) :
    IsFiniteKernel (F.actualTwoRegularUnequalBlockKernel (n := n) hlu hNull Lb hb R G hc t) :=
  ⟨⟨1, ENNReal.one_lt_top,
    F.actualTwoRegularUnequalBlockKernel_apply_univ_le_one hlu hNull Lb hb R G hc t⟩⟩

/-- A ranked compact test of the unequal-size live kernel is the signed
determinant integral on terminal interlacing volume. -/
theorem integral_rankedLiveCompactFunction_actualTwoRegularUnequalBlockKernel
    {n m : ℕ} (t : ScalarPositiveTime) (x : UnequalLive n)
    (r : Fin m ≃ Fin (n+1) ⊕ Fin n) (f : C_c((Fin m → ℝ), ℝ)) :
    (∫ z : UnequalLive n, rankedLiveCompactFunction r f z
      ∂F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc t x) =
      ∫ z, BlockFormula.unequalDensity (p t.val) (Q t.val) (phat t.val) mhat
        x.val.1 z.1 x.val.2 z.2 * f ((rankedTerminalPairEquiv r).symm z)
          ∂terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I := by
  obtain ⟨_, hInt, hNonneg, _, _⟩ := F.actualTwoRegularUnequalDensity_terminal_marginal
    hlu hNull Lb hb R G hc t.property x.val.1 x.val.2 x.property.2.2.1 x.property.2.2.2 x.property.1
  simpa only [actualTwoRegularUnequalBlockKernel, twoRegularUnequalBlockLiveSet,
    BlockFormula.unequalDensity_eq_diffusionBlockDensity]
    using F.integral_rankedLiveCompactFunction_actualTwoRegularBlockKernel hlu hNull Lb hb R G hc _
      (isClosed_unequalInterlacing n) unequalRank t x r f
      (by simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hInt)
      (by simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hNonneg)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
