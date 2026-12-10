module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularWeightedInitialProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTypedYProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Kernel.OneWallRegularWeightedFibreKernel

/-! Equations (24)–(26) on the actual half-closed one-wall carriers.
The positive-row interface for the upper kernel uses the literal
Karlin–McGregor determinant of the continued primal density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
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
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
    else scalarFellerLowerSigma a b I c k q₀ = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "weakₙ" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)
local notation "U" => interiorStrictChamber (insert wall I) (n+1)
local notation "U₀" => interiorStrictChamber I (n+1)
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "S₀" => interlacingLiveSet weakₙ I I
local notation "Ψ" => liveYProjectionKernel weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "hw" => isClosed_unequalInterlacing n
local notation "hJ" => R.isOpen.measurableSet.insert wall
local notation "Λ₀" => regularWeightedFibreKernel R.isOpen hJ hw w
local notation "hEnd" => Or.inl hSigma

include W R D in
/-- Lebesgue reference for the true one-wall live fibre, including when
the upper start lies at the reflecting physical endpoint. -/
theorem restrict_regularLiveYFibre_unequal_eq (x : U) :
    (volume : Measure (Fin n → ℝ)).restrict (regularLiveYFibre (I := I) (weak := weakₙ) x) =
      volume.restrict (fibre x.val) := by
  have hLive : regularLiveYFibre (I := I) (weak := weakₙ) x ⊆ fibre x.val := by
    intro y hy
    exact ⟨fun i => (hy.1 i).1,fun i => (hy.1 i).2⟩
  have hEq : (regularLiveYFibre (I := I) (weak := weakₙ) x) =ᵐ[(volume : Measure (Fin n → ℝ)).restrict
      (fibre x.val)] fibre x.val := by
    filter_upwards [ae_strictInterior_oneWall_fibre (W := W) R D x.val x.property.2 x.property.1.monotone]
      with y hy
    exact propext ⟨fun he => hLive he,fun he => ⟨fun i => ⟨he.1 i,he.2 i⟩,hy.1,x.property.2,hy.2⟩⟩
  calc
    _ = (volume.restrict (fibre x.val)).restrict (regularLiveYFibre (I := I) (weak := weakₙ) x) := by
      rw [Measure.restrict_restrict (measurableSet_regularLiveYFibre R.isOpen hJ hw x),
        inter_eq_left.mpr hLive]
    _ = (volume.restrict (fibre x.val)).restrict (fibre x.val) :=
      Measure.restrict_congr_set hEq
    _ = _ := by rw [Measure.restrict_restrict (show MeasurableSet (fibre x.val) from measurableSet_Icc),inter_self]

include q₀ huv hSigma in
/-- The genuine upper determinant is measurable after restriction to
the interior reference chamber. This representative agrees with its
literal signed determinant in every interior terminal row. -/
theorem measurable_actualOneWallUpperDensity_indicator {t : ℝ≥0} (ht : 0 < t) (x : U) :
    Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z))) := by
  classical
  let d := fun z : Fin (n+1) → ℝ => determinantKernel (p t u v) x.val z
  have hS := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hd : ContinuousOn d (U₀ : Set (Fin (n+1) → ℝ)) := by
    let M := fun z : Fin (n+1) → ℝ => Matrix.of (fun i j => p t u v (x.val i) (z j))
    have hM : ContinuousOn M (U₀ : Set (Fin (n+1) → ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_matrix
      intro i j
      change Continuous (fun z : U₀ => p t u v (x.val i) (z.val j))
      exact (F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht (x.property.2 i)).comp_continuous
        ((continuous_apply j).comp continuous_subtype_val) (fun z => z.property.2 j)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hm : Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator d) := by
    convert hd.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz]
  convert ENNReal.measurable_ofReal.comp hm using 1
  funext z
  by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz,d]

include q₀ huv hSigma in
/-- Equation (25) at positive time for any upper kernel with the actual
Karlin–McGregor rows. Both sides are kernels into the full live pair. -/
theorem actualOneWallUnequalWeightedKernel_intertwining_pos
    {t : ℝ≥0} (ht : 0 < t) (K : Kernel U U)
    (hUpper : ∀ x : U, Measure.map Subtype.val (K x) =
      (volume.restrict (U₀ : Set (Fin (n+1) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z))) :
    Λ₀ ∘ₖ K =
      F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weakₙ hw rank ⟨t,ht⟩ ∘ₖ Λ₀ := by
  let ν := terminalInterlacingVolume weakₙ I
  let : SFinite ν := by
    dsimp [ν,terminalInterlacingVolume]
    infer_instance
  let Q := F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weakₙ hw rank ⟨t,ht⟩
  have hS := measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet hJ (IsClosed.measurableSet hw)
  have hS₀ := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hV₀ : ∀ᵐ z ∂ν, z ∈ (S₀ : Set Pair) := ae_restrict_mem hS₀
  let emb : MeasurableEmbedding (Subtype.val : S → Pair) := MeasurableEmbedding.subtype_coe hS
  let dQ := F.actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise u v weakₙ rank ⟨t,ht⟩
  have hmQ := F.measurable_actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd weakₙ hw rank ⟨t,ht⟩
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
    diffusionBlockDensity rank (p t u v) (F.absorbedRealCDF t) (phat t) mhat
      z.1 z'.1 z.2 z'.2
  have hLit (z : S) (z' : Pair) (hz' : z' ∈ (S₀ : Set Pair)) :
      q z.val z' = ENNReal.ofReal (dBlock z.val z') := by
    rw [hq]
    simp only [dQ,actualOneWallBlockTerminalDensity,indicator_of_mem hz',dBlock]
  have hRows (z : S) : Measure.map Subtype.val (Q z) = ν.withDensity (q z.val) := by
    rw [F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd weakₙ hw rank ⟨t,ht⟩ z]
    apply withDensity_congr_ae
    filter_upwards [hV₀] with z' hz'
    exact (hLit z z' hz').symm
  apply Kernel.ext
  intro x
  apply emb.map_injective
  let μ := (volume : Measure (Fin n → ℝ)).restrict (regularLiveYFibre (I := I) (weak := weakₙ) x)
  let d₀ := fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)
  let d := (U₀ : Set (Fin (n+1) → ℝ)).indicator d₀
  have hX₀ := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hmD := F.measurable_actualOneWallUpperDensity_indicator G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma ht x
  have hd (z : Fin (n+1) → ℝ) (hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ))) : d z = d₀ z :=
    indicator_of_mem hz d₀
  have hP : Measure.map Subtype.val (K x) =
      (volume.restrict (U₀ : Set (Fin (n+1) → ℝ))).withDensity d := by
    rw [hUpper]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hX₀] with z hz
    exact (hd z hz).symm
  have hmW := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  have hOrder (z : Pair) (hz : z ∈ weakₙ) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1.trans (hz i).2)
  change Measure.map Subtype.val ((Λ₀ ∘ₖ K) x) = Measure.map Subtype.val ((Q ∘ₖ Λ₀) x)
  rw [map_regularWeightedFibre_comp_of_upperDensity R.isOpen hJ hw w hmW hFin K x d hmD
      hP (subset_insert wall I) hOrder,
    map_comp_regularWeightedFibre_of_blockDensity R.isOpen hJ hw w hmW hFin Q q hm hRows x]
  have hMult := fun (u : Fin n → ℝ) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b c hk (u i)).le)
  have hDens : (fun yz => (∏ i, w (yz.1 i)) * q (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ regularLiveYFibre (I := I) (weak := weakₙ) x ×ˢ (S₀ : Set Pair) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_regularLiveYFibre R.isOpen hJ hw x).prod hS₀)).mpr
        ((ae_restrict_mem (measurableSet_regularLiveYFibre R.isOpen hJ hw x)).mono
          (fun y hy => hV₀.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : S := ⟨(x.val,yz.1),hyz.1⟩
    change (∏ i, w (yz.1 i)) * q y.val yz.2 = _
    rw [prod_actualPhysicalDualSpeed hk _ y.property.2.2.2, hLit y yz.2 hyz.2, ENNReal.ofReal_mul (hMult _)]
  have hProj := F.map_snd_actualOneWall_weightedUnequalDensity_terminalInterlacing G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht x.val x.property.2 x.property.1.monotone
  rw [withDensity_congr_ae hDens]
  have hμ : μ = volume.restrict (fibre x.val) :=
    restrict_regularLiveYFibre_unequal_eq (W := W) R D x
  change ν.withDensity (fun z => (∏ i, w (z.2 i)) * d z.1) =
    Measure.map Prod.snd ((μ.prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)))
  rw [hμ]
  simp only [dBlock,← BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  rw [hProj]
  apply withDensity_congr_ae
  filter_upwards [hV₀,ae_terminalInterlacingVolume_strictUpper R.isOpen hw hOrder] with z hz hx
  rw [hd z.1 hx,prod_actualPhysicalDualSpeed hk _ hz.2.2.2, ENNReal.ofReal_mul (hMult _)]

section AllTimes

variable {m : ℕ}
local notation "weakₘ" => {z : (Fin (m+2) → ℝ) × (Fin (m+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Xw" => interiorStrictChamber (insert wall I) (m+2)
local notation "Xi" => interiorStrictChamber I (m+2)
local notation "Y" => interiorStrictChamber I (m+1)
local notation "Lw" => regularWeightedFibreKernel R.isOpen hJ (isClosed_unequalInterlacing (m+1)) w
local notation "Π" => liveYProjectionKernel weakₘ (insert wall I) I
local notation "Qw" => OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel (n := m)
  F G R D hNull hc hk L hb hρ hNoise u v
local notation "Khat" => actualFellerKMKernel (n := m+1) G R.dual hNull hc hkhat

include q₀ huv hSigma in
/-- Equation (25) on the half-closed carriers, including the zero-time identities.
The exact positive rows are the interface to the independent upper process. -/
theorem actualOneWallUnequalWeightedKernel_intertwining
    (K : ℝ≥0 → Kernel Xw Xw) (hK₀ : K 0 = Kernel.id)
    (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
      (volume.restrict (Xi : Set (Fin (m+2) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (t : ℝ≥0) :
    Lw ∘ₖ K t = Qw t ∘ₖ Lw := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [hK₀,OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_zero,
      Kernel.comp_id,Kernel.id_comp]
  rw [OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht]
  exact F.actualOneWallUnequalWeightedKernel_intertwining_pos G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma ht (K t) (hUpper t ht)

include q₀ huv hSigma in
/-- Equation (26), with the actual product of the lower speed weights
and the actual dual Karlin–McGregor transition. -/
theorem actualOneWallUnequalWeightedY_intertwining
    (K : ℝ≥0 → Kernel Xw Xw) (hK₀ : K 0 = Kernel.id)
    (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
      (volume.restrict (Xi : Set (Fin (m+2) → ℝ))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (t : ℝ≥0) :
    (Π ∘ₖ Lw) ∘ₖ K t = Khat t ∘ₖ (Π ∘ₖ Lw) := by
  have hLink := F.actualOneWallUnequalWeightedKernel_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma K hK₀ hUpper t
  have hProj := F.actualOneWallUnequalSemigroupKernel_project_y (m := m) G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hSigma t
  calc
    _ = Π ∘ₖ (Lw ∘ₖ K t) := by rw [Kernel.comp_assoc]
    _ = (Π ∘ₖ Qw t) ∘ₖ Lw := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include q₀ huv hSigma in
/-- The actual positive-time joint transition has strict interior upper
observations, while its initial carrier keeps the reflecting wall. -/
theorem actualOneWallUnequalSemigroupKernel_ae_upper_strictInterior
    {t : ℝ≥0} (ht : 0 < t) (z : interlacingLiveSet weakₘ (insert wall I) I) :
    ∀ᵐ z' ∂Qw t z, z'.val.1 ∈ (Xi : Set (Fin (m+2) → ℝ)) := by
  let Live := interlacingLiveSet weakₘ (insert wall I) I
  let e : Live → (Fin (m+2) → ℝ) × (Fin (m+1) → ℝ) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe
    (measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet hJ
      (isClosed_unequalInterlacing (m+1)).measurableSet)
  have hMap : (∀ᵐ y ∂Measure.map e (Qw t z), y.1 ∈ (Xi : Set (Fin (m+2) → ℝ))) ↔
      ∀ᵐ y ∂Qw t z, y.val.1 ∈ (Xi : Set (Fin (m+2) → ℝ)) := he.ae_map_iff
  apply hMap.mp
  change ∀ᵐ y ∂Measure.map Subtype.val (Qw t z), y.1 ∈ (Xi : Set (Fin (m+2) → ℝ))
  rw [OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht]
  rw [F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd weakₘ (isClosed_unequalInterlacing (m+1)) rank ⟨t,ht⟩ z]
  apply (ae_terminalInterlacingVolume_strictUpper R.isOpen (isClosed_unequalInterlacing (m+1)) ?_).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le
  intro z hz
  exact Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1.trans (hz i).2)

end AllTimes

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
