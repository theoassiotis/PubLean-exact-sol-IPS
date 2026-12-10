module

public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMKernel

/-! The literal Borel block for one regular absorbing primal right wall
in the greater-Y orientation, in ambient sum coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The weakly interlaced physical starts may touch the right wall.
Strict lower order specifies the positive-lifetime starting state. -/
def greaterYOneRegularRightLiveState (n : ℕ) (I : Set ℝ) (wall : ℝ) :
    Set ((Fin n ⊕ Fin (n+1)) → ℝ) :=
  {w | greaterYInterlaces (fun i => w (.inl i)) (fun j => w (.inr j)) ∧
    StrictMono (fun j => w (.inr j)) ∧ ∀ i, w i ∈ insert wall I}

theorem measurableSet_greaterYOneRegularRightLiveState (n : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) (wall : ℝ) : MeasurableSet (greaterYOneRegularRightLiveState n I wall) := by
  let X (w : (Fin n ⊕ Fin (n+1)) → ℝ) (i : Fin n) := w (.inl i)
  let Y (w : (Fin n ⊕ Fin (n+1)) → ℝ) (j : Fin (n+1)) := w (.inr j)
  have hX : Continuous X := continuous_pi (fun i => continuous_apply (Sum.inl i : Fin n ⊕ Fin (n+1)))
  have hY : Continuous Y := continuous_pi (fun i => continuous_apply (Sum.inr i : Fin n ⊕ Fin (n+1)))
  have hInter := (isClosed_greaterYInterlacing n).measurableSet.preimage (hX.prodMk hY).measurable
  have hStrict := (isOpen_strictChamber (n+1)).measurableSet.preimage hY.measurable
  have hCoords : MeasurableSet (univ.pi (fun _ : Fin n ⊕ Fin (n+1) => insert wall I)) :=
    MeasurableSet.univ_pi (fun _ => hI.insert wall)
  convert hInter.inter (hStrict.inter hCoords) using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => mem_univ_pi.symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v (greaterYRankStep n)

/-- The genuine density on strict interior terminals with the actual wall
continuation in the starting coordinates. It is extended by zero on
illegal starts or off the strict terminal chamber. -/
def actualGreaterYOneRegularRightAmbientBlockWeight (t : ScalarPositiveTime) (w z : Idx → ℝ) : ℝ≥0∞ :=
  (Live ×ˢ O).indicator (fun p => ENNReal.ofReal (raw t.val p.1 p.2)) (w,z)

local notation "weight" => actualGreaterYOneRegularRightAmbientBlockWeight (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- The literal density is jointly Borel in positive time, physical
starts, and strict terminal coordinates. -/
theorem measurable_actualGreaterYOneRegularRightAmbientBlockWeight_joint :
    Measurable (fun p : ScalarPositiveTime × (Idx → ℝ) × (Idx → ℝ) => weight p.1 p.2.1 p.2.2) := by
  let A := ScalarPositiveTime × (Idx → ℝ) × (Idx → ℝ)
  let S : Set A := univ ×ˢ (Live ×ˢ O)
  have hS : MeasurableSet S := (MeasurableSet.univ : MeasurableSet (univ : Set ScalarPositiveTime)).prod
    ((measurableSet_greaterYOneRegularRightLiveState n R.isOpen.measurableSet wall).prod
      (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet)
  let t (p : S) : ℝ := (p.val.1.val : ℝ)
  let w (p : S) := p.val.2.1
  let z (p : S) (i : Idx) : I :=
    ⟨p.val.2.2 i, rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) p.property.2.2 i⟩
  have ht : Continuous t := NNReal.continuous_coe.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hw : Continuous w := continuous_snd.fst.comp continuous_subtype_val
  have hz : Continuous z := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_snd.snd).comp continuous_subtype_val).subtype_mk _
  have hD := continuous_absorbingRightBlockDensity_comp X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd (greaterYRankStep n) t w z ht hw hz
    (fun p => NNReal.coe_pos.mpr p.val.1.property) (fun p => p.property.2.1.2.2)
  apply measurable_of_restrict_of_restrict_compl hS
  · have hEq : S.domRestrict (fun p : A => weight p.1 p.2.1 p.2.2) =
        fun p : S => ENNReal.ofReal (raw (t p) (w p) (fun i => (z p i).val)) := by
      funext p
      change weight p.val.1 p.val.2.1 p.val.2.2 = _
      rw [actualGreaterYOneRegularRightAmbientBlockWeight,indicator_of_mem p.property.2]
    rw [hEq]
    exact hD.measurable.ennreal_ofReal
  · have hEq : Sᶜ.domRestrict (fun p : A => weight p.1 p.2.1 p.2.2) = fun _ => (0 : ℝ≥0∞) := by
      funext p
      change weight p.val.1 p.val.2.1 p.val.2.2 = 0
      rw [actualGreaterYOneRegularRightAmbientBlockWeight,indicator_of_notMem (fun h => p.property ⟨mem_univ _,h⟩)]
    rw [hEq]
    exact measurable_const

include D hd q₀ huv hEnd in
set_option backward.isDefEq.respectTransparency true in
theorem measurable_actualGreaterYOneRegularRightAmbientBlockWeight (t : ScalarPositiveTime) :
    Measurable (fun p : (Idx → ℝ) × (Idx → ℝ) => weight t p.1 p.2) := by
  exact Measurable.of_uncurry_left (f := fun r (p : (Idx → ℝ) × (Idx → ℝ)) => weight r p.1 p.2)
    (measurable_actualGreaterYOneRegularRightAmbientBlockWeight_joint (n := n) X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd)

/-- The ambient source kernel uses the actual positive-time block and
the identity at time zero. -/
def actualGreaterYOneRegularRightAmbientBlockKernel (t : ℝ≥0) : Kernel (Idx → ℝ) (Idx → ℝ) :=
  if ht : 0 < t then densityKernel (volume.restrict O) (weight ⟨t,ht⟩) else Kernel.id

local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

@[simp] theorem actualGreaterYOneRegularRightAmbientBlockKernel_zero : K 0 = Kernel.id :=
  dite_eq_right (lt_irrefl _)

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightAmbientBlockKernel_apply {t : ℝ≥0} (ht : 0 < t)
    {w : Idx → ℝ} (hw : w ∈ Live) :
    K t w = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (raw t w z)) := by
  rw [actualGreaterYOneRegularRightAmbientBlockKernel,dite_eq_left ht,
    densityKernel_apply _ (measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n)
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ⟨t,ht⟩)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet] with z hz
  exact indicator_of_mem (s := Live ×ˢ O) (show (w,z) ∈ Live ×ˢ O from ⟨hw,hz⟩) _

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightAmbientBlockKernel_apply_of_notMem {t : ℝ≥0} (ht : 0 < t)
    {w : Idx → ℝ} (hw : w ∉ Live) : K t w = 0 := by
  rw [actualGreaterYOneRegularRightAmbientBlockKernel,dite_eq_left ht,
    densityKernel_apply _ (measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n)
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ⟨t,ht⟩)]
  have hzero : weight ⟨t,ht⟩ w = 0 := funext fun z => indicator_of_notMem (fun h => hw h.1) _
  rw [hzero,withDensity_zero]

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightAmbientBlockKernel_apply_terminalCompl {t : ℝ≥0} (ht : 0 < t)
    (w : Idx → ℝ) : K t w Oᶜ = 0 := by
  by_cases hw : w ∈ Live
  · rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hw]
    have hm := (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet
    rw [withDensity_apply _ hm.compl,Measure.restrict_restrict hm.compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  · rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply_of_notMem X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hw]
    rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
