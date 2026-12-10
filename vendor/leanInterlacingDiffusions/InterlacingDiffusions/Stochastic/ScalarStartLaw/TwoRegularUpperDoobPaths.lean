module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedUpperPaths
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov

/-! The continuous physical upper process with the two-wall Doob law
is strictly ordered at all times. A physical reflecting wall is allowed
on the path; the deterministic observations use the interior carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {n : ℕ}
  {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀}
  {ℱ₀ : Filtration ℝ≥0 mΩ₀} {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "X" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Xw" => interiorStrictChamber (Icc l u) (n+2)
local notation "Kw" => F.actualTwoRegularUpperKernel (m := n+2) hlu hNull₀ L hb R
local notation "Ka" => F.actualTwoRegularUpperAmbientKernel (m := n+2) hlu hNull₀ L hb R
local notation "Ki" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ L hb R
local notation "incl" => twoRegularInteriorUpperInclusion (l := l) (u := u) (n := n)
local notation "incl_m" => measurableEmbedding_twoRegularInteriorUpperInclusion
  (l := l) (u := u) (n := n)

/-- Mapping an interior upper observation back to the real coordinates
recovers the same positive-time determinant as the closed-boundary row. -/
theorem map_actualTwoRegularInteriorUpperKernel_eq_ambient
    {t : ℝ≥0} (ht : 0 < t) (y : Xi) :
    Measure.map Subtype.val (Ki t y) = Ka t y.val := by
  have hSupp : ∀ᵐ z ∂Kw t (incl y), z ∈ range incl := by
    rw [range_twoRegularInteriorUpperInclusion]
    exact F.actualTwoRegularUpperKernel_ae_terminalInterior hlu hNull₀ L hb R ht (incl y)
  change Measure.map ((Subtype.val : Xw → X) ∘ incl)
    (kernelOnEmbeddedCarrier incl_m (Kw t) y) = _
  rw [← Measure.map_map measurable_subtype_coe (incl_m).measurable,
    map_kernelOnEmbeddedCarrier incl_m (Kw t) y hSupp]
  exact F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull₀ L hb R ht (incl y)

/-- Any continuous physical version of the actual upper Doob law lies
simultaneously in the strict chamber with both reflecting walls included.
At each fixed time its physical state lies in the open scalar interval. -/
theorem ae_twoRegularUpperDoob_path_strict_closed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Xi)
    (H : Xi → ℝ≥0∞) (hH : Measurable H) (hPosFin : ∀ z, 0 < H z ∧ H z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t z, ∫⁻ y, H y ∂Ki t z = η t * H z)
    (Z : ℝ≥0 → Ω → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hMK : ∀ s t, letI := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ L hb R (t-s)
      M.kernel s t = hTransform (Ki (t-s)) (η (t-s)) H)
    (hInit : P.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω → X) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    (∀ᵐ ω ∂P, ∀ t, raw t ω ∈ Xw) ∧ (∀ t, ∀ᵐ ω ∂P, raw t ω ∈ Xi) := by
  classical
  let Q := constructedBrownianDriverMeasure (Fin (n+2))
  let B' := constructedBrownianDriver (Fin (n+2))
  let ℱ' := constructedBrownianDriverFiltration (Fin (n+2))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hB',hBa',hind',_,_,hNull'⟩ := constructedBrownianDrivers_contract (Fin (n+2))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+2))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+2))
  let V (i : Fin (n+2)) : ScalarTwoRegularSiegmundFamily Q (B' i) (hB' i) ℱ' (hBa' i) (hind' i) E :=
    Classical.choice (exists_scalarTwoRegularSiegmundFamily (hB' i) ℱ' (hBa' i) (hind' i)
      (fun N _ hn => hNull' N hn) E hlu)
  let xw := incl x
  let z (i : Fin (n+2)) : Icc l u := ⟨xw.val i,xw.property.2 i⟩
  let U := twoRegularUpperPath V z
  let τ := reflectedFirstCollisionTime U
  let alive (t : ℝ≥0) := (collisionEvent U t)ᶜ
  have hUa := twoRegularUpperPath_adapted V z
  have hUc := (ae_twoRegularUpperPath_continuous_mem V z hlu).mono fun _ hω => hω.1
  have hU0 (ω) : U 0 ω = x.val := twoRegularUpperPath_initial V z ω
  have hτstop := reflectedFirstCollisionTime_isStoppingTime U hUa hUc hNull'
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ'.le t _ (hτstop.measurableSet_gt t)
  have hAlive := ae_lt_reflectedFirstCollisionTime_iff U hUc
  have hEv (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[Q] alive t :=
    hAlive.mono fun ω hω => propext (hω t)
  have hXm (t : ℝ≥0) : Measurable (U t) := ((hUa t).mono (ℱ'.le t)).measurable
  have hXi : MeasurableSet (Xi : Set X) :=
    (isOpen_interiorStrictChamber (I := Ioo l u) isOpen_Ioo (n+2)).measurableSet
  have hXw : MeasurableSet (Xw : Set X) := measurableSet_twoRegularUpperState
  have hXa (t : ℝ≥0) : Measurable[ℱ' t] (liveCarrierPath x U t) :=
    @liveCarrierPath_measurable_at _ X (ℱ' t) _ Xi hXi x U t (hUa t).measurable
  have hInitAlive : ∀ᵐ ω ∂Q, 0 < τ ω := by
    filter_upwards [hEv 0] with ω hω
    rw [← WithTop.coe_zero]
    apply (Iff.of_eq hω).mpr
    rintro ⟨t,ht,htc⟩
    have he : t = 0 := le_antisymm ht bot_le
    change ¬Function.Injective (U t ω) at htc
    rw [he,hU0] at htc
    exact htc x.property.1.injective
  have hLive (T : ℝ≥0) : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω →
      Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ strictChamber (n+2) := by
    filter_upwards [hEv T,ae_twoRegularUpperSurvival_continuous_strict V hlu xw T]
      with ω he hω hT
    have hNoCollision : ω ∈ alive T := he ▸ hT
    obtain ⟨huc,hstate⟩ := hω hNoCollision
    exact ⟨huc.comp (continuous_id.min continuous_const),fun t ht => (hstate t ht).1⟩
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂Q, (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact ae_of_all _ fun ω _ => hU0 ω ▸ x.property
    · apply (ae_restrict_iff' (hτ t)).mp
      apply (ae_map_iff (hXm t).aemeasurable hXi).mp
      rw [Measure.restrict_congr_set (hEv t)]
      change ∀ᵐ y ∂twoRegularUpperCollisionKilledLaw V z t, y ∈ (Xi : Set X)
      rw [← F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNull₀ L hb R
        hNull' hPaths hVector V ht xw,
        F.map_actualTwoRegularUpperKernel_pos hlu hNull₀ L hb R ht xw]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hXi)
  have hMObs (t : ℝ≥0) : Measurable (liveCarrierPath x U t) :=
    (hXa t).mono (ℱ'.le t) le_rfl
  have hCaught (A : Set _) (t : ℝ≥0) :
      (nnrealKilledCarrierMeasure (Q.restrict A) x U τ t).map Subtype.val =
        Measure.map (U t) (Q.restrict (A ∩ alive t)) := by
    rw [nnrealKilledCarrierMeasure,Measure.map_map measurable_subtype_coe (hMObs t),
      Real.toNNReal_coe]
    have hEvents : A ∩ {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[Q] A ∩ alive t :=
      (hEv t).mono fun ω he => propext (and_congr_right' (Iff.of_eq he))
    rw [Measure.restrict_restrict (hτ t),inter_comm,Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    have hObsEq : ∀ᵐ ω ∂Q.restrict (A ∩ alive t), (t : WithTop ℝ≥0) < τ ω ∧ U t ω ∈ Xi := by
      rw [← Measure.restrict_congr_set hEvents,inter_comm,← Measure.restrict_restrict (hτ t)]
      filter_upwards [ae_restrict_mem (hτ t),ae_restrict_of_ae (ae_restrict_of_ae (hAt t))]
        with ω ht ho using ⟨ht,ho ht⟩
    exact hObsEq.mono fun ω hω => by
      simpa only [Function.comp_apply,Real.toNNReal_coe] using
        liveCarrierPath_coe_of_mem x U t ω (by simpa only [Real.toNNReal_coe] using hω.2)
  have hStep (s t : ℝ≥0) (hst : s < t) (A : Set _) (hA : MeasurableSet[ℱ' s] A) :
      nnrealKilledCarrierMeasure (Q.restrict A) x U τ t =
        (nnrealKilledCarrierMeasure (Q.restrict A) x U τ s).bind (Ki (t-s)) := by
    let J := (Xw : Set X).piecewise (Ka (t-s)) (fun _ => 0)
    have hJ : Measurable J := (Ka (t-s)).measurable.piecewise hXw measurable_const
    apply (MeasurableEmbedding.subtype_coe hXi).map_injective
    rw [hCaught A t,Measure.map_comp _ _ measurable_subtype_coe]
    have hRestart := F.twoRegularUpperCollisionKilledLaw_eq_bind V hlu hNull₀ L hb R
      hNull' hPaths hVector xw s (tsub_pos_of_lt hst) A hA
    change Measure.map (U (s+(t-s))) (Q.restrict (A ∩ alive (s+(t-s)))) =
      (Measure.map (U s) (Q.restrict (A ∩ alive s))).bind J at hRestart
    rw [add_tsub_cancel_of_le hst.le,← hCaught A s,
      Measure.bind_map measurable_subtype_coe.aemeasurable hJ.aemeasurable] at hRestart
    rw [hRestart]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => by
      rw [Kernel.map_apply _ measurable_subtype_coe]
      change J y.val = Measure.map (Subtype.val : Xi → X) (Ki (t-s) y)
      rw [F.map_actualTwoRegularInteriorUpperKernel_eq_ambient hlu hNull₀ L hb R (tsub_pos_of_lt hst)]
      exact piecewise_eq_of_mem _ _ _ (incl y).property
  have hRefInit := nnrealKilledCarrierMeasure_zero_eq_dirac Q x U τ (ae_of_all _ hU0) hInitAlive
  let _ (t : ℝ≥0) : IsFiniteKernel (Ki t) :=
    F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ L hb R t
  have hStrict := ae_openState_of_killedDoob_comparison (isOpen_strictChamber (n+2)) P Q x
    Z hZ M hM hInit raw hRaw hObs hCont U hXm τ ℱ' hτ hXa hAt hLive Ki
    (F.actualTwoRegularInteriorUpperKernel_zero (n := n) hlu hNull₀ L hb R)
    (F.actualTwoRegularInteriorUpperKernel_add (n := n) hlu hNull₀ L hb R)
    H hH hPosFin η hη₀ hη hηAdd hEigen hMK hStep hRefInit
  have hAtRaw (t : ℝ≥0) : ∀ᵐ ω ∂P, raw t ω ∈ Xi :=
    (hObs t).mono fun ω hw => hw ▸ (Z t ω).property
  refine ⟨?_,hAtRaw⟩
  let closed := scalarInteriorProduct (Icc l u) (n+2)
  have hClosed : IsClosed closed := by
    change IsClosed {y : X | ∀ i, y i ∈ Icc l u}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  obtain ⟨d,hd⟩ := exists_dense_seq ℝ≥0
  filter_upwards [hStrict,hCont,ae_all_iff.mpr (fun k => hAtRaw (d k))] with ω hs hc hDense t
  have hRange : range d ⊆ (fun r => raw r ω) ⁻¹' closed := by
    rintro _ ⟨k,rfl⟩
    exact fun i => Ioo_subset_Icc_self ((hDense k).2 i)
  exact ⟨hs t,closure_minimal hRange (hClosed.preimage hc) (hd t)⟩

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u)

local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "Khat" =>
  actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc hkhat

/-- The upper Doob law of the two-wall unequal coupling is strictly
ordered on the original physical paths. The actual fibre normalizer
is assumed finite and positive on its prescribed interior domain. -/
theorem ae_actualTwoRegularUnequalUpperDoob_path_strict_closed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Xi)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ z, 0 < H h z ∧ H h z < ∞)
    (Z : ℝ≥0 → Ω → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hMK : ∀ s t, letI := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ L hb R (t-s)
      M.kernel s t = hTransform (Ki (t-s)) (fellerDoobEigenvalue rate (t-s)) (H h))
    (hInit : P.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω → X) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    (∀ᵐ ω ∂P, ∀ t, raw t ω ∈ Xw) ∧ (∀ t, ∀ᵐ ω ∂P, raw t ω ∈ Xi) :=
  F.ae_twoRegularUpperDoob_path_strict_closed hlu hNull₀ L hb R P x (H h)
    (measurable_kernelNormalizer (actualTwoRegularInteriorWeightedFibreKernel a b l u c n)
      (hh.comp measurable_liveYProjection)) hH
    (fellerDoobEigenvalue rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
    (F.actualTwoRegularUnequalNormalizer_eigen hlu hNull₀ L hb R G hc rate h hh hEigen)
    Z hZ M hM hMK hInit raw hRaw hObs hCont

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
