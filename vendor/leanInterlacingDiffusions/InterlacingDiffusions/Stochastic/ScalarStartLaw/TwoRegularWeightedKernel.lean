module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularWeightedAmbient
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Kernel.OneWallRegularWeightedFibreKernel

/-! Typed weighted fibre identities on the actual unequal two-wall live carriers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
set_option quotPrecheck false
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

local notation "Interior" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

variable {n : ℕ}
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "weakₙ" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)
local notation "U" => interiorStrictChamber J (n+1)
local notation "U₀" => interiorStrictChamber Interior (n+1)
local notation "S" => interlacingLiveSet weakₙ J Interior
local notation "S₀" => interlacingLiveSet weakₙ Interior Interior
local notation "Ψ" => liveYProjectionKernel weakₙ J Interior
local notation "w" => actualPhysicalDualSpeed Interior a b c 1
local notation "hw" => isClosed_unequalInterlacing n
local notation "hJ" => (show MeasurableSet (Icc l u) from isClosed_Icc.measurableSet)
local notation "Λ₀" => regularWeightedFibreKernel R.isOpen hJ hw w

/-- Lebesgue reference for the true two-wall live fibre, including when
the upper start lies at the reflecting physical endpoint. -/
theorem restrict_twoRegularLiveYFibre_unequal_eq (x : U) :
    (volume : Measure (Fin n → ℝ)).restrict (regularLiveYFibre (I := Interior) (weak := weakₙ) x) =
      volume.restrict (fibre x.val) := by
  have hLive : regularLiveYFibre (I := Interior) (weak := weakₙ) x ⊆ fibre x.val := by
    intro y hy
    exact ⟨fun i => (hy.1 i).1,fun i => (hy.1 i).2⟩
  have hEq : (regularLiveYFibre (I := Interior) (weak := weakₙ) x) =ᵐ[(volume : Measure (Fin n → ℝ)).restrict
      (fibre x.val)] fibre x.val := by
    filter_upwards [ae_strictInterior_twoRegular_fibre x.val x.property.2 x.property.1.monotone]
      with y hy
    exact propext ⟨fun he => hLive he,fun he => ⟨fun i => ⟨he.1 i,he.2 i⟩,hy.1,x.property.2,hy.2⟩⟩
  calc
    _ = (volume.restrict (fibre x.val)).restrict (regularLiveYFibre (I := Interior) (weak := weakₙ) x) := by
      rw [Measure.restrict_restrict (measurableSet_regularLiveYFibre isOpen_Ioo hJ hw x),
        inter_eq_left.mpr hLive]
    _ = (volume.restrict (fibre x.val)).restrict (fibre x.val) :=
      Measure.restrict_congr_set hEq
    _ = _ := by rw [Measure.restrict_restrict (show MeasurableSet (fibre x.val) from measurableSet_Icc),inter_self]

/-- The genuine upper determinant is measurable after restriction to
the interior reference chamber. This representative agrees with its
literal signed determinant in every interior terminal row. -/
theorem measurable_actualTwoRegularUpperDensity_indicator {t : ℝ≥0} (ht : 0 < t) (x : U) :
    Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator
      (fun z => ENNReal.ofReal (determinantKernel (p t) x.val z))) := by
  classical
  let d := fun z : Fin (n+1) → ℝ => determinantKernel (p t) x.val z
  have hS := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hd : ContinuousOn d (U₀ : Set (Fin (n+1) → ℝ)) := by
    let M := fun z : Fin (n+1) → ℝ => Matrix.of (fun i j => p t (x.val i) (z j))
    have hM : ContinuousOn M (U₀ : Set (Fin (n+1) → ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_matrix
      intro i j
      change Continuous (fun z : U₀ => p t (x.val i) (z.val j))
      have h := F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R
      have he : Continuous (fun z : U₀ => ((t : ℝ),x.val i,z.val j)) :=
        continuous_const.prodMk (continuous_const.prodMk ((continuous_apply j).comp continuous_subtype_val))
      simpa only [Function.comp_def,Real.toNNReal_coe] using h.comp_continuous he
        (fun z => ⟨NNReal.coe_pos.mpr ht,mem_univ _,z.property.2 j⟩)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hm : Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator d) := by
    convert hd.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz]
  convert ENNReal.measurable_ofReal.comp hm using 1
  funext z
  by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz,d]

/-- Equation (25) at positive time for any upper kernel with the actual
Karlin–McGregor rows. Both sides are kernels into the full live pair. -/
theorem actualTwoRegularUnequalWeightedKernel_intertwining_pos
    {t : ℝ≥0} (ht : 0 < t) (K : Kernel U U)
    (hUpper : ∀ x : U, Measure.map Subtype.val (K x) =
      (volume.restrict (U₀ : Set (Fin (n+1) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t) x.val z))) :
    Λ₀ ∘ₖ K =
      F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc ⟨t,ht⟩ ∘ₖ Λ₀ := by
  let ν := terminalInterlacingVolume weakₙ Interior
  let : SFinite ν := by
    dsimp [ν,terminalInterlacingVolume]
    infer_instance
  let Kjoint : Kernel S S :=
    F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weakₙ hw rank ⟨t,ht⟩
  have hS : MeasurableSet S := measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet hJ (IsClosed.measurableSet hw)
  have hS₀ := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hV₀ : ∀ᵐ z ∂ν, z ∈ (S₀ : Set Pair) := ae_restrict_mem hS₀
  let emb : MeasurableEmbedding (Subtype.val : S → Pair) := MeasurableEmbedding.subtype_coe hS
  let dQ := F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weakₙ rank ⟨t,ht⟩
  have hmQ := F.measurable_actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weakₙ hw rank ⟨t,ht⟩
  let em : S × Pair → Pair × Pair := fun z => (z.1.val,z.2)
  have hEm : MeasurableEmbedding em := emb.prodMap MeasurableEmbedding.id
  obtain ⟨qbar,hbar,hAgree⟩ := hEm.exists_measurable_extend hmQ (fun _ => ⟨0⟩)
  let q (z z' : Pair) := qbar (z,z')
  have hm : Measurable (Function.uncurry q) := by
    convert hbar using 1
    funext z
    rcases z with ⟨_,_⟩
    rfl
  have hq (z : S) (z' : Pair) : q z.val z' = dQ z z' := congrFun hAgree (z,z')
  let dBlock (z z' : Pair) :=
    diffusionBlockDensity rank (p t) (Q t) (phat t) mhat
      z.1 z'.1 z.2 z'.2
  have hLit (z : S) (z' : Pair) (hz' : z' ∈ (S₀ : Set Pair)) :
      q z.val z' = ENNReal.ofReal (dBlock z.val z') := by
    rw [hq]
    simp only [dQ,actualTwoRegularBlockTerminalDensity,indicator_of_mem hz',dBlock]
  have hRows (z : S) : Measure.map Subtype.val (Kjoint z) = ν.withDensity (q z.val) := by
    unfold Kjoint
    erw [F.map_actualTwoRegularBlockKernel_apply hlu hNull Lb hb R G hc weakₙ hw rank ⟨t,ht⟩ z]
    apply withDensity_congr_ae
    filter_upwards [hV₀] with z' hz'
    exact (hLit z z' hz').symm
  change Λ₀ ∘ₖ K = Kjoint ∘ₖ Λ₀
  apply Kernel.ext
  intro x
  apply emb.map_injective
  let μ := (volume : Measure (Fin n → ℝ)).restrict (regularLiveYFibre (I := Interior) (weak := weakₙ) x)
  let d₀ := fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)
  let d := (U₀ : Set (Fin (n+1) → ℝ)).indicator d₀
  have hX₀ := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hmD := F.measurable_actualTwoRegularUpperDensity_indicator hlu hNull Lb hb R ht x
  have hd (z : Fin (n+1) → ℝ) (hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ))) : d z = d₀ z :=
    indicator_of_mem hz d₀
  have hP : Measure.map Subtype.val (K x) =
      (volume.restrict (U₀ : Set (Fin (n+1) → ℝ))).withDensity d := by
    rw [hUpper]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hX₀] with z hz
    exact (hd z hz).symm
  have hmW := measurable_actualPhysicalDualSpeed R hc 1
  have hFin := actualPhysicalDualSpeed_ne_top (I := Interior) (a := a) (b := b) (c := c) (k := 1)
  have hOrder (z : Pair) (hz : z ∈ weakₙ) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1.trans (hz i).2)
  change Measure.map Subtype.val ((Λ₀ ∘ₖ K) x) = Measure.map Subtype.val ((Kjoint ∘ₖ Λ₀) x)
  rw [map_regularWeightedFibre_comp_of_upperDensity R.isOpen hJ hw w hmW hFin K x d hmD
      hP Ioo_subset_Icc_self hOrder,
    map_comp_regularWeightedFibre_of_blockDensity R.isOpen hJ hw w hmW hFin Kjoint q hm hRows x]
  have hMult := fun (u : Fin n → ℝ) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b c one_pos (u i)).le)
  have hDens : (fun yz => (∏ i, w (yz.1 i)) * q (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ regularLiveYFibre (I := Interior) (weak := weakₙ) x ×ˢ (S₀ : Set Pair) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_regularLiveYFibre isOpen_Ioo hJ hw x).prod hS₀)).mpr
        ((ae_restrict_mem (measurableSet_regularLiveYFibre isOpen_Ioo hJ hw x)).mono
          (fun y hy => hV₀.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : S := ⟨(x.val,yz.1),hyz.1⟩
    change (∏ i, w (yz.1 i)) * q y.val yz.2 = _
    rw [prod_actualPhysicalDualSpeed one_pos _ y.property.2.2.2, hLit y yz.2 hyz.2, ENNReal.ofReal_mul (hMult _)]
  have hProj := F.map_snd_actualTwoRegular_weightedUnequalDensity_terminalInterlacing hlu hNull Lb hb R G hc ht x.val x.property.2 x.property.1.monotone
  rw [withDensity_congr_ae hDens]
  have hμ : μ = volume.restrict (fibre x.val) :=
    restrict_twoRegularLiveYFibre_unequal_eq x
  change ν.withDensity (fun z => (∏ i, w (z.2 i)) * d z.1) =
    Measure.map Prod.snd ((μ.prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)))
  rw [hμ]
  simp only [dBlock,← BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  rw [hProj]
  apply withDensity_congr_ae
  filter_upwards [hV₀,ae_terminalInterlacingVolume_strictUpper R.isOpen hw hOrder] with z hz hx
  rw [hd z.1 hx,prod_actualPhysicalDualSpeed one_pos _ hz.2.2.2, ENNReal.ofReal_mul (hMult _)]

section AllTimes

variable {m : ℕ}
local notation "weakₘ" => {z : (Fin (m+2) → ℝ) × (Fin (m+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Xw" => interiorStrictChamber J (m+2)
local notation "Xi" => interiorStrictChamber Interior (m+2)
local notation "Y" => interiorStrictChamber Interior (m+1)
local notation "Lw" => regularWeightedFibreKernel R.isOpen hJ (isClosed_unequalInterlacing (m+1)) w
local notation "Π" => liveYProjectionKernel weakₘ J Interior
local notation "Qw" => F.actualTwoRegularUnequalSemigroupKernel (n := m+1)
  hlu hNull Lb hb R G hc
local notation "Khat" => actualFellerKMKernel (n := m+1) G Rd hNull hc hkhat

/-- Equation (25) on the closed carriers, including the zero-time identities.
The exact positive rows are the interface to the independent upper process. -/
theorem actualTwoRegularUnequalWeightedKernel_intertwining
    (K : ℝ≥0 → Kernel Xw Xw) (hK₀ : K 0 = Kernel.id)
    (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
      (volume.restrict (Xi : Set (Fin (m+2) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)))
    (t : ℝ≥0) :
    Lw ∘ₖ K t = Qw t ∘ₖ Lw := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [hK₀,actualTwoRegularUnequalSemigroupKernel_zero,
      Kernel.comp_id,Kernel.id_comp]
  rw [F.actualTwoRegularUnequalSemigroupKernel_pos
    hlu hNull Lb hb R G hc t ht]
  exact F.actualTwoRegularUnequalWeightedKernel_intertwining_pos hlu hNull Lb hb R G hc ht (K t) (hUpper t ht)

/-- Equation (26), with the actual product of the lower speed weights
and the actual dual Karlin–McGregor transition. -/
theorem actualTwoRegularUnequalWeightedY_intertwining
    (K : ℝ≥0 → Kernel Xw Xw) (hK₀ : K 0 = Kernel.id)
    (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
      (volume.restrict (Xi : Set (Fin (m+2) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)))
    (t : ℝ≥0) :
    (Π ∘ₖ Lw) ∘ₖ K t = Khat t ∘ₖ (Π ∘ₖ Lw) := by
  have hLink := F.actualTwoRegularUnequalWeightedKernel_intertwining hlu hNull Lb hb R G hc K hK₀ hUpper t
  have hProj := F.actualTwoRegularUnequalSemigroupKernel_project_y (n := m+1) hlu hNull Lb hb R G hc t
  calc
    _ = Π ∘ₖ (Lw ∘ₖ K t) := by rw [Kernel.comp_assoc]
    _ = (Π ∘ₖ Qw t) ∘ₖ Lw := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

/-- The actual positive-time joint transition has strict interior upper
observations, while its initial carrier keeps the reflecting walls. -/
theorem actualTwoRegularUnequalSemigroupKernel_ae_upper_strictInterior
    {t : ℝ≥0} (ht : 0 < t) (z : interlacingLiveSet weakₘ J Interior) :
    ∀ᵐ z' ∂Qw t z, z'.val.1 ∈ (Xi : Set (Fin (m+2) → ℝ)) := by
  let Live := interlacingLiveSet weakₘ J Interior
  let e : Live → (Fin (m+2) → ℝ) × (Fin (m+1) → ℝ) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe
    (measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet hJ
      (isClosed_unequalInterlacing (m+1)).measurableSet)
  have hMap : (∀ᵐ y ∂Measure.map e (Qw t z), y.1 ∈ (Xi : Set (Fin (m+2) → ℝ))) ↔
      ∀ᵐ y ∂Qw t z, y.val.1 ∈ (Xi : Set (Fin (m+2) → ℝ)) := he.ae_map_iff
  apply hMap.mp
  change ∀ᵐ y ∂Measure.map Subtype.val (Qw t z), y.1 ∈ (Xi : Set (Fin (m+2) → ℝ))
  rw [F.actualTwoRegularUnequalSemigroupKernel_pos
    hlu hNull Lb hb R G hc t ht]
  rw [F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc ⟨t,ht⟩ z]
  apply (ae_terminalInterlacingVolume_strictUpper R.isOpen (isClosed_unequalInterlacing (m+1)) ?_).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le
  intro z hz
  exact Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1.trans (hz i).2)

end AllTimes

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
