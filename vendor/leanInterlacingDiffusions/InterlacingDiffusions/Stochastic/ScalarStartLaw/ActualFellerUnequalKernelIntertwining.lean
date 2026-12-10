module

public import InterlacingDiffusions.Kernel.ActualFellerWeightedFibreKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel

/-! Initial speed-weighted kernels and Eq. (25) on actual nonregular
scalar and two-level transition kernels. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- The actual dual speed as a globally measurable nonnegative function
by zero extension from the scalar physical interval. -/
def actualPhysicalDualSpeed (I : Set ℝ) (a b : ℝ → ℝ) (c k : ℝ) : ℝ → ℝ≥0∞ :=
  I.indicator (fun z => ENNReal.ofReal (scalarScaleDensity a b c k z))

local notation "w" => actualPhysicalDualSpeed I a b c k

include R hc in
theorem measurable_actualPhysicalDualSpeed (k : ℝ) : Measurable (actualPhysicalDualSpeed I a b c k) := by
  classical
  have hm : Measurable (I.indicator (scalarScaleDensity a b c k)) := by
    convert (R.scaleDensity_continuousOn hc k).measurable_piecewise
      continuous_zero.continuousOn R.isOpen.measurableSet using 1
    funext z
    by_cases hz : z ∈ I <;> simp [hz]
  convert ENNReal.measurable_ofReal.comp hm using 1
  funext z
  by_cases hz : z ∈ I <;> simp [actualPhysicalDualSpeed,hz]

theorem actualPhysicalDualSpeed_ne_top (z : ℝ) : w z ≠ ∞ := by
  by_cases hz : z ∈ I <;> simp [actualPhysicalDualSpeed,hz]

include hk in
theorem prod_actualPhysicalDualSpeed {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, z i ∈ I) :
    (∏ i, w (z i)) = ENNReal.ofReal (∏ i, mhat (z i)) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (z i)).le)]
  simp only [actualPhysicalDualSpeed, indicator_of_mem (hz _)]

/-- The actual upper determinant row against Lebesgue measure on the
strict physical chamber, with its Borel density. -/
theorem actualFellerKMKernel_map_physicalDensity {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber I n) :
    let d := fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)
    Measurable d ∧ Measure.map Subtype.val (actualFellerKMKernel F R hNull hc hk t x) =
      (volume.restrict (interiorStrictChamber I n)).withDensity d := by
  intro d
  have hp (i : Fin n) : Measurable (p t (x.val i)) :=
    (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun z : ℝ => (((⟨x.val i,x.property.2 i⟩ : I), (⟨t,ht⟩ : ScalarPositiveTime)),z)))
  refine ⟨ENNReal.measurable_ofReal.comp ?_,?_⟩
  · change Measurable (fun z : Fin n → ℝ => (Matrix.of (fun i j => p t (x.val i) (z j))).det)
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    exact Finset.measurable_fun_sum _ (fun σ _ =>
      measurable_const.mul (Finset.measurable_fun_prod _ (fun i _ => (hp (σ i)).comp (measurable_pi_apply i))))
  · obtain ⟨_,hSupp⟩ := actualLifetimeRegularKMMeasure_properties F R hNull hc hk
      x.val x.property.2 x.property.1.monotone t ht
    have hI := measurableSet_scalarInteriorProduct R.isOpen.measurableSet n
    have hX : interiorStrictChamber I n = scalarInteriorProduct I n ∩ strictChamber n := inter_comm _ _
    have he := congrArg (fun S : Set (Fin n → ℝ) => (volume.restrict S).withDensity d) hX
    rw [actualFellerKMKernel_map F R hNull hc hk ht, he, ← Measure.restrict_restrict hI,
      ← restrict_withDensity hI, volume_pi]
    change actualLifetimeRegularKMMeasure F R hNull hc hk t x.val =
      (actualLifetimeRegularKMMeasure F R hNull hc hk t x.val).restrict (scalarInteriorProduct I n)
    exact (Measure.restrict_eq_self_of_ae_mem hSupp).symm

set_option maxHeartbeats 900000 in
/-- Source Eq. (25) for any orientation supplied with its checked actual
initial determinant projection. Both sides are genuine kernel composition. -/
theorem actualFellerWeightedKernel_intertwining_of_projection {nx ny : ℕ}
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (hMono : ∀ z ∈ weak, Monotone z.1)
    (hProj : ∀ x : interiorStrictChamber I nx,
      let μ := (volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)
      let ν := terminalInterlacingVolume weak I
      let q := fun yz => (∏ i, mhat (yz.1 i)) *
        diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat x.val yz.2.1 yz.1 yz.2.2
      Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
        ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x.val z.1))) :
    let Q := actualFellerBlockKernel F G R hNull hc hk weak rank hw t
    let K := actualFellerKMKernel (n := nx) F R hNull hc hk t
    let L := physicalWeightedFibreKernel R.isOpen hw w
    L ∘ₖ K = Q ∘ₖ L := by
  intro Q K L
  let S := interlacingLiveSet weak I I
  let ν := terminalInterlacingVolume weak I
  let : SFinite ν := by
    dsimp [ν,terminalInterlacingVolume]
    infer_instance
  have hS : MeasurableSet S := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let emb : MeasurableEmbedding (Subtype.val : S → _) := MeasurableEmbedding.subtype_coe hS
  have hV : ∀ᵐ z ∂ν, z ∈ S := ae_restrict_mem hS
  let dQ (z z' : S) := ENNReal.ofReal (actualFellerBlockDensity F G R hNull hc hk weak rank t z z')
  have hmQ : Measurable (Function.uncurry dQ) :=
    ENNReal.measurable_ofReal.comp
      (continuous_actualFellerBlockDensity F G R hNull hc hk weak rank hv hL hU ht).measurable
  obtain ⟨qbar,hbar,hAgree⟩ := (emb.prodMap emb).exists_measurable_extend hmQ
    (fun _ => ⟨0⟩)
  let q (z z' : (Fin nx → ℝ) × (Fin ny → ℝ)) := qbar (z,z')
  have hm : Measurable (Function.uncurry q) := by
    convert hbar using 1
    funext z
    rcases z with ⟨_,_⟩
    rfl
  have hq (z z' : S) : q z.val z'.val = dQ z z' := congrFun hAgree (z,z')
  have hRows (z : S) : Measure.map Subtype.val (Q z) = ν.withDensity (q z.val) := by
    change Measure.map Subtype.val (actualFellerBlockKernel F G R hNull hc hk weak rank hw t z) = _
    rw [actualFellerBlockKernel_apply F G R hNull hc hk weak rank hw hv hL hU ht z]
    have hRow : dQ z = fun z' : S => q z.val z'.val :=
      funext fun z' => (hq z z').symm
    change Measure.map Subtype.val ((interlacingLiveVolume weak I I).withDensity (dQ z)) = _
    rw [hRow]
    exact map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume hw R.isOpen (q z.val)
  apply Kernel.ext
  intro x
  apply emb.map_injective
  let μ := (volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)
  let d := fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)
  have hP := actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x
  have hmW := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  rw [map_weightedFibre_comp_of_upperDensity R.isOpen hw w hmW hFin K x d hP.1 hP.2 hMono,
    map_comp_weightedFibre_of_blockDensity R.isOpen hw w hmW hFin Q q hm hRows x]
  have hMult := fun (u : Fin ny → ℝ) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b c hk (u i)).le)
  have hDens : (fun yz => (∏ i, w (yz.1 i)) * q (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) *
        diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat x.val yz.2.1 yz.1 yz.2.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ physicalLiveYFibre (weak := weak) x ×ˢ S :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_physicalLiveYFibre R.isOpen hw x).prod hS)).mpr
        ((ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)).mono
          (fun y hy => hV.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : S := ⟨(x.val,yz.1),hyz.1⟩
    let z : S := ⟨yz.2,hyz.2⟩
    change (∏ i, w (yz.1 i)) * q y.val z.val = _
    rw [prod_actualPhysicalDualSpeed hk _ y.property.2.2.2, hq y z, ENNReal.ofReal_mul (hMult _)]
    rfl
  rw [withDensity_congr_ae hDens, hProj x]
  apply withDensity_congr_ae
  filter_upwards [hV] with z hz
  rw [prod_actualPhysicalDualSpeed hk _ hz.2.2.2, ENNReal.ofReal_mul (hMult _)]

include R in
/-- The exact unequal live fibre has the same Lebesgue reference as
the finite coordinate box in (24). -/
theorem restrict_physicalLiveYFibre_unequal_eq {n : ℕ} (x : interiorStrictChamber I (n+1)) :
    (volume : Measure (Fin n → ℝ)).restrict (physicalLiveYFibre
      (weak := {z | unequalInterlaces z.1 z.2}) x) = volume.restrict (fibre x.val) := by
  apply Measure.restrict_congr_set
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), Function.Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume n
  filter_upwards [hInj] with y hy
  apply propext
  constructor
  · intro h
    exact ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩
  · intro h
    have hW : unequalInterlaces x.val y := fun i => ⟨h.1 i,h.2 i⟩
    exact ⟨hW,(monotone_unequalInterlaces_Y hW).strictMono_of_injective hy,
      x.property.2,fun i => R.ordConnected.out (x.property.2 i.castSucc)
        (x.property.2 i.succ) (hW i)⟩

set_option maxHeartbeats 700000 in
/-- Genuine positive-kernel Eq. (25) on the unequal live carrier under
the nonregular endpoint cases of (6)–(7). -/
theorem actualFellerUnequalWeightedKernel_intertwining {n : ℕ}
    (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    let weak : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z | unequalInterlaces z.1 z.2}
    let rank : Matrix (Fin (n+1)) (Fin n) ℝ := fun i j => if i.val ≤ j.val then 1 else 0
    let Q := actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_unequalInterlacing n) t
    let K := actualFellerKMKernel (n := n+1) F R hNull hc hk t
    let L := physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) w
    L ∘ₖ K = Q ∘ₖ L := by
  intro weak rank Q K L
  by_cases ht : t = 0
  · subst t
    simp only [Q,K,actualFellerBlockKernel_zero,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  apply actualFellerWeightedKernel_intertwining_of_projection F G R hNull hc hk weak
    (isClosed_unequalInterlacing n) rank hv (Or.inl hL) hU (pos_iff_ne_zero.mpr ht)
  · intro z hz
    exact Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1.trans (hz i).2)
  · intro x
    rw [restrict_physicalLiveYFibre_unequal_eq R x]
    simpa only [weak,rank,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
      map_snd_actual_weightedUnequalDensity_terminalInterlacing F G R hNull hc hk hv hL hU
        (pos_iff_ne_zero.mpr ht) x.val x.property.2 x.property.1.monotone

end InterlacingDiffusions.Stochastic.ScalarStartLaw
