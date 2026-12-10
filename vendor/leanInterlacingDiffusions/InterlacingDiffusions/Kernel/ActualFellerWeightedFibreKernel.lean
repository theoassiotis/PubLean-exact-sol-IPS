module

public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.DiffusionBlockTerminalMass
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Measurable weighted fibre links into the literal live carrier. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InterlacingDiffusions

variable {nx ny : ℕ} {I : Set ℝ}
  {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
  (hI : IsOpen I) (hw : IsClosed weak)

local notation "X" => interiorStrictChamber I nx
local notation "S" => interlacingLiveSet weak I I

/-- Strict surviving Y coordinates at fixed x in the full live carrier. -/
def physicalLiveYFibre (x : X) : Set (Fin ny → ℝ) :=
  Prod.mk x.val ⁻¹' S

include hI hw in
theorem measurableSet_physicalLiveYFibre (x : X) : MeasurableSet (physicalLiveYFibre (weak := weak) x) :=
  (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed).preimage
    (measurable_const.prodMk measurable_id)

def physicalLiveYFibreDensity (w : ℝ → ℝ≥0∞) (x : X) (y : Fin ny → ℝ) : ℝ≥0∞ :=
  (physicalLiveYFibre (weak := weak) x).indicator (fun y => ∏ i, w (y i)) y

include hI hw in
private theorem measurable_physicalLiveYFibreDensity {w : ℝ → ℝ≥0∞} (hm : Measurable w) :
    Measurable (Function.uncurry (physicalLiveYFibreDensity (I := I) (weak := weak) w)) := by
  let A : Set (X × (Fin ny → ℝ)) := (fun p => (p.1.val,p.2)) ⁻¹' S
  have hmPair : Measurable (fun p : X × (Fin ny → ℝ) => (p.1.val,p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : MeasurableSet A :=
    (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed).preimage hmPair
  change Measurable (A.indicator (fun p => ∏ i, w (p.2 i)))
  exact (Finset.measurable_fun_prod _ (fun i _ => hm.comp ((measurable_pi_apply i).comp measurable_snd))).indicator hA

def physicalLiveYFibreKernel (w : ℝ → ℝ≥0∞) : Kernel X (Fin ny → ℝ) :=
  densityKernel volume (physicalLiveYFibreDensity (I := I) (weak := weak) w)

private theorem physicalLiveYFibreKernel_isSFinite (w : ℝ → ℝ≥0∞) (hf : ∀ y, w y ≠ ∞) :
    IsSFiniteKernel (physicalLiveYFibreKernel (I := I) (weak := weak) w) := by
  apply densityKernel_isSFinite
  intro x y
  by_cases hy : y ∈ physicalLiveYFibre (weak := weak) x
  · exact (indicator_of_mem hy _).trans_ne (ENNReal.prod_ne_top (fun i _ => hf (y i)))
  · simp [physicalLiveYFibreDensity, hy]

include hI hw in
private theorem physicalLiveYFibreKernel_apply {w : ℝ → ℝ≥0∞} (hm : Measurable w) (x : X) :
    physicalLiveYFibreKernel (I := I) (weak := weak) w x =
      ((volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)).withDensity
        (fun y => ∏ i, w (y i)) := by
  rw [physicalLiveYFibreKernel, densityKernel_apply _ (measurable_physicalLiveYFibreDensity hI hw hm)]
  exact withDensity_indicator (measurableSet_physicalLiveYFibre hI hw x) _

/-- The source link of (24) as a kernel into the full live pair, at any
finite pointwise nonnegative measurable speed weight. -/
def physicalWeightedFibreKernel (w : ℝ → ℝ≥0∞) : Kernel X S :=
  ((Kernel.deterministic (Subtype.val : X → (Fin nx → ℝ)) measurable_subtype_coe) ×ₖ
      (physicalLiveYFibreKernel (I := I) (weak := weak) w)).comapRight
    (MeasurableEmbedding.subtype_coe (interlacingLiveSet_measurableSet hw
      hI.isLocallyClosed hI.isLocallyClosed))

/-- Exact ambient row of the speed-weighted link. -/
theorem map_physicalWeightedFibreKernel {w : ℝ → ℝ≥0∞} (hm : Measurable w)
    (hf : ∀ y, w y ≠ ∞) (x : X) :
    Measure.map Subtype.val (physicalWeightedFibreKernel hI hw w x) =
      Measure.map (Prod.mk x.val) (((volume : Measure (Fin ny → ℝ)).restrict
        (physicalLiveYFibre (weak := weak) x)).withDensity (fun y => ∏ i, w (y i))) := by
  let K := physicalLiveYFibreKernel (I := I) (weak := weak) w
  let : IsSFiniteKernel K := physicalLiveYFibreKernel_isSFinite w hf
  let D := Kernel.deterministic (Subtype.val : X → (Fin nx → ℝ)) measurable_subtype_coe
  let emb : MeasurableEmbedding (Subtype.val : S → _) := MeasurableEmbedding.subtype_coe
    (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed)
  have hLift : Measurable (Prod.mk x.val : (Fin ny → ℝ) → _) := measurable_const.prodMk measurable_id
  have hProd : (D ×ₖ K) x = Measure.map (Prod.mk x.val) (K x) := by
    rw [Kernel.prod_apply,show D x = Measure.dirac x.val from rfl]
    ext A hA
    rw [Measure.prod_apply hA, lintegral_dirac _ _, Measure.map_apply hLift hA]
  rw [physicalWeightedFibreKernel, Kernel.comapRight_apply, emb.map_comap,
    Subtype.range_coe, show _ = Measure.map (Prod.mk x.val) (K x) from hProd,
    physicalLiveYFibreKernel_apply hI hw hm x]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff hLift.aemeasurable (p := fun z => z ∈ S)
    (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed)).mpr
  change ∀ᵐ y ∂((volume.restrict (physicalLiveYFibre (weak := weak) x)).withDensity
    (fun y => ∏ i, w (y i))), y ∈ physicalLiveYFibre (weak := weak) x
  exact (ae_restrict_mem (measurableSet_physicalLiveYFibre hI hw x)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

include hI hw in
theorem physicalWeightedFibreKernel_isSFinite {w : ℝ → ℝ≥0∞} (hf : ∀ y, w y ≠ ∞) :
    IsSFiniteKernel (physicalWeightedFibreKernel hI hw w) := by
  unfold physicalWeightedFibreKernel
  let := physicalLiveYFibreKernel_isSFinite (I := I) (weak := weak) w hf
  infer_instance

include hI hw in
/-- Terminal weighted linkage from the genuine upper density. A strict
upper chamber can be inserted in the terminal reference measure since
weak source interlacing already orders X and Lebesgue ties are null. -/
theorem map_weightedFibre_comp_of_upperDensity {A : Type*} [MeasurableSpace A]
    (w : ℝ → ℝ≥0∞) (hm : Measurable w) (hFin : ∀ y, w y ≠ ∞)
    (K : Kernel A X) (x : A) (d : (Fin nx → ℝ) → ℝ≥0∞) (hd : Measurable d)
    (hUpper : Measure.map Subtype.val (K x) = (volume.restrict X).withDensity d)
    (hMono : ∀ z ∈ weak, Monotone z.1) :
    Measure.map Subtype.val ((physicalWeightedFibreKernel hI hw w ∘ₖ K) x) =
      (terminalInterlacingVolume weak I).withDensity
        (fun z => (∏ i, w (z.2 i)) * d z.1) := by
  classical
  let L := physicalWeightedFibreKernel hI hw w
  let μx : Measure (Fin nx → ℝ) := volume
  let μy : Measure (Fin ny → ℝ) := volume
  have hS := interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  have hTo : (μx.prod μy).restrict (S ∩ Prod.fst ⁻¹' X) =
      terminalInterlacingVolume weak I := by
    unfold terminalInterlacingVolume
    rw [← volume_pi, ← volume_pi]
    apply Measure.restrict_congr_set
    have hInj : ∀ᵐ z ∂μx.prod μy, Function.Injective z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (by
        simpa only [μx,volume_pi] using ae_injective_tuple volume nx)
    filter_upwards [hInj] with z hz
    exact propext ⟨fun h => h.1,fun h => ⟨h,⟨(hMono z h.1).strictMono_of_injective hz,h.2.2.1⟩⟩⟩
  ext A hA
  let g : ((Fin nx → ℝ) × (Fin ny → ℝ)) → ℝ≥0∞ :=
    (S ∩ A).indicator (fun z => ∏ i, w (z.2 i))
  have hg : Measurable g :=
    (Finset.measurable_fun_prod _ (fun i _ => hm.comp ((measurable_pi_apply i).comp measurable_snd))).indicator
      (hS.inter hA)
  have hPush (xp : X) :
      (((volume.restrict (physicalLiveYFibre (weak := weak) xp)).withDensity
        (fun y => ∏ i, w (y i))) (Prod.mk xp.val ⁻¹' A)) =
        ∫⁻ y, g (xp.val,y) ∂μy := by
    have hLift : Measurable (Prod.mk xp.val : (Fin ny → ℝ) → _) :=
      measurable_const.prodMk measurable_id
    rw [withDensity_apply _ (hLift hA), Measure.restrict_restrict (hLift hA),
      ← lintegral_indicator ((hLift hA).inter (measurableSet_physicalLiveYFibre hI hw xp))]
    apply lintegral_congr
    intro y
    by_cases h : (xp.val,y) ∈ S ∩ A
    · have hj : y ∈ Prod.mk xp.val ⁻¹' A ∩ physicalLiveYFibre (weak := weak) xp := ⟨h.2,h.1⟩
      simp [g, h, hj]
    · have hj : y ∉ Prod.mk xp.val ⁻¹' A ∩ physicalLiveYFibre (weak := weak) xp := fun he => h ⟨he.2,he.1⟩
      simp [g, h, hj]
  have hLeft : (Measure.map Subtype.val ((L ∘ₖ K) x)) A =
      ∫⁻ xp, ∫⁻ y, g (xp,y) ∂μy ∂(volume.restrict X).withDensity d := by
    rw [Measure.map_apply measurable_subtype_coe hA, Kernel.comp_apply' _ _ _ (measurable_subtype_coe hA),
      ← hUpper, lintegral_map hg.lintegral_prod_right' measurable_subtype_coe]
    apply lintegral_congr
    intro xp
    have hLift : Measurable (Prod.mk xp.val : (Fin ny → ℝ) → _) :=
      measurable_const.prodMk measurable_id
    rw [← Measure.map_apply measurable_subtype_coe hA,
      map_physicalWeightedFibreKernel hI hw hm hFin,
      Measure.map_apply hLift hA, hPush]
  rw [hLeft, lintegral_withDensity_eq_lintegral_mul _ hd hg.lintegral_prod_right']
  have hi : ∀ xp, d xp * (∫⁻ y, g (xp,y) ∂μy) = ∫⁻ y, d xp * g (xp,y) ∂μy := by
    intro xp
    exact (lintegral_const_mul _ (hg.comp (measurable_const.prodMk measurable_id))).symm
  change (∫⁻ xp, d xp * (∫⁻ y, g (xp,y) ∂μy) ∂μx.restrict X) = _
  simp_rw [hi]
  rw [← lintegral_prod (fun z => d z.1 * g z) ((hd.comp measurable_fst).mul hg).aemeasurable,
    Measure.restrict_prod_eq_prod_univ, prod_univ, ← lintegral_indicator (measurable_fst ((isOpen_interiorStrictChamber hI nx).measurableSet)),
    withDensity_apply _ hA, ← hTo, Measure.restrict_restrict hA,
    ← lintegral_indicator (hA.inter (hS.inter (measurable_fst ((isOpen_interiorStrictChamber hI nx).measurableSet))))]
  apply lintegral_congr
  intro z
  by_cases h : z ∈ A ∩ (S ∩ Prod.fst ⁻¹' X)
  · simp [g,h,h.1,h.2.1,h.2.2,mul_comm]
  · have h' : z ∉ Prod.fst ⁻¹' X ∩ (S ∩ A) := fun he => h ⟨he.2.2,he.2.1,he.1⟩
    by_cases hz : z ∈ Prod.fst ⁻¹' X
    · have hSZ : z ∉ S ∩ A := fun he => h' ⟨hz,he⟩
      simp [g,h,hz,hSZ]
    · simp [h,hz]

/-- Tonelli for the other composition, with the source coordinate
retained deterministically by the weighted fibre link. -/
theorem map_comp_weightedFibre_of_blockDensity
    (w : ℝ → ℝ≥0∞) (hm : Measurable w) (hFin : ∀ y, w y ≠ ∞)
    (Q : Kernel S S)
    (q : ((Fin nx → ℝ) × (Fin ny → ℝ)) → ((Fin nx → ℝ) × (Fin ny → ℝ)) → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q))
    (hRows : ∀ z : S, Measure.map Subtype.val (Q z) =
      (terminalInterlacingVolume weak I).withDensity (q z.val))
    (x : X) :
    let μ := (volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)
    let ν := terminalInterlacingVolume weak I
    Measure.map Subtype.val ((Q ∘ₖ physicalWeightedFibreKernel hI hw w) x) =
      Measure.map Prod.snd ((μ.prod ν).withDensity
        (fun yz => (∏ i, w (yz.1 i)) * q (x.val,yz.1) yz.2)) := by
  intro μ ν
  ext A hA
  let : SFinite ν := by
    dsimp [ν,terminalInterlacingVolume]
    infer_instance
  let g : ((Fin nx → ℝ) × (Fin ny → ℝ)) → ℝ≥0∞ := fun z => ∫⁻ v in A, q z v ∂ν
  let wY (y : Fin ny → ℝ) : ℝ≥0∞ := ∏ i, w (y i)
  have hmW : Measurable wY :=
    Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  have hg : Measurable g := Measurable.lintegral_prod_right (ν := ν.restrict A) hq
  have hLift : Measurable (Prod.mk x.val : (Fin ny → ℝ) → _) :=
    measurable_const.prodMk measurable_id
  have hStep (z : S) : Q z (Subtype.val ⁻¹' A) = g z.val := by
    rw [← Measure.map_apply measurable_subtype_coe hA, hRows z, withDensity_apply _ hA]
  rw [Measure.map_apply measurable_subtype_coe hA, Kernel.comp_apply' _ _ _ (measurable_subtype_coe hA)]
  simp_rw [hStep]
  rw [← lintegral_map hg measurable_subtype_coe, map_physicalWeightedFibreKernel hI hw hm hFin,
    lintegral_map hg hLift]
  change (∫⁻ y, (g ∘ Prod.mk x.val) y ∂μ.withDensity wY) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hmW (hg.comp hLift),
    Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA)]
  have hF : Measurable (fun yz : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) =>
      wY yz.1 * q (x.val,yz.1) yz.2) :=
    (hmW.comp measurable_fst).mul
      (hq.comp ((hLift.comp measurable_fst).prodMk measurable_snd))
  have hR : (μ.prod ν).restrict (Prod.snd ⁻¹' A) = μ.prod (ν.restrict A) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, univ_prod]
    simp only [Measure.restrict_univ]
  rw [hR, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro y
  exact (lintegral_const_mul _ hq.of_uncurry_left).symm

end InterlacingDiffusions
