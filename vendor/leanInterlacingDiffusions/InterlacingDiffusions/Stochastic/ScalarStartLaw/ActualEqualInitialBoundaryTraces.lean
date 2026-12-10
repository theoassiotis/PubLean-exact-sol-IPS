module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFEndpointTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerNonregularSiegmund

/-! The physical left boundary terms for the equal initial-Y fibre.
At a nonregular source left end with N=∞, the actual primal row tends
to zero and the inclusive absorbed cumulative tends to one. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Interior lower cutoffs exhaust the open upper half-line in EReal. -/
theorem tailMeasureReal_lower_cutoff_tendsto
    {I : Set ℝ} {d : ℝ} (J : ScalarInteriorExhaustion I d) (hI : IsOpen I)
    (μ : Measure EReal) [IsFiniteMeasure μ] :
    Tendsto (fun j => μ.real (Ici (J.lower j : EReal))) atTop
      (𝓝 (μ.real (Ioi (scalarAbsorbingLower I)))) := by
  have hL (j : ℕ) : J.lower j ∈ I :=
    J.inside j (left_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
  have hUnion : (⋃ j, Ici (J.lower j : EReal)) = Ioi (scalarAbsorbingLower I) := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact (scalarAbsorbingLower_lt_coe hI (hL j)).trans_le hj
    · intro hv
      change sInf (Real.toEReal '' I) < v at hv
      obtain ⟨_,⟨w,hw,rfl⟩,hWV⟩ := sInf_lt_iff.mp hv
      obtain ⟨j,hj⟩ := J.covers w hw
      exact ⟨j,(EReal.coe_le_coe hj.1.le).trans hWV.le⟩
  have hMono : Monotone (fun j => Ici (J.lower j : EReal)) :=
    fun _ _ h => Ici_subset_Ici.mpr (EReal.coe_le_coe (J.lower_antitone h))
  have h := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hUnion] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

set_option maxHeartbeats 2500000 in
/-- Initial-Y C-column primitive has left value zero, using the
actual primal starting-density trace at a nonentrance physical end. -/
theorem actualDensity_lowerExhaustion_tendsto_zero_of_primalN
    (v y : I) (hN : scalarFellerLowerN a b I c k v.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun j => actualLifetimeRegularDensity F R hNull hc hk t (J.lower j) y.val)
      atTop (𝓝 0) := by
  have h := F.actualDensity_tendsto_zero_physLower R hNull hc hk v y hN ht
  simpa only [Function.comp_def] using h.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter J)

set_option maxHeartbeats 2500000 in
include G R hNull hc hk in
/-- Initial-Y D-column cumulative has left value one. The exact absorbed
Siegmund identity transports it to the actual dual upper tail, whose
left endpoint is inaccessible by the primal Feller N condition. -/
theorem absorbedRealCDF_startLowerExhaustion_tendsto_one_of_nonregularBC
    (v y : I) (hN : scalarFellerLowerN a b I c k v.val = ⊤)
    (hSigmaU : scalarFellerUpperSigma a b I c k v.val = ⊤)
    (t : ℝ≥0) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun j => F.absorbedRealCDF t (J.lower j) y.val) atTop (𝓝 1) := by
  let μ : Measure EReal := (G.interior y).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior y).absorbedLaw_probability t
  let hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N _ hN => hNull N hN
  have hSigmaD : scalarFellerLowerSigma a (fun z => deriv a z - b z) I c
      (1 / (a c * k)) v.val = ⊤ :=
    (R.dual_fellerLowerSigma_eq_lowerN hc hk v.property).trans hN
  have hAtom : μ {scalarAbsorbingLower I} = 0 :=
    (G.interior y).absorbedLaw_lower_atom_eq_zero_of_fellerSigma_eq_top R.dual
      hnull hc kd_pos v.property hSigmaD t
  have hIic : μ (Iic (scalarAbsorbingLower I)) = 0 :=
    ((G.interior y).absorbedLaw_Iic_lower_eq_singleton R.dual hnull t).trans hAtom
  have hFull : μ.real (Ioi (scalarAbsorbingLower I)) = 1 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      measureReal_def, hIic, ENNReal.toReal_zero, sub_zero]
  have hTrace := tailMeasureReal_lower_cutoff_tendsto J R.isOpen μ
  rw [hFull] at hTrace
  apply hTrace.congr
  intro j
  have hx : J.lower j ∈ I :=
    J.inside j (left_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
  have hSieg := lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc hnull hk
    v.property (Or.inr hN) (Or.inl hSigmaU) (⟨J.lower j,hx⟩ : I) y t
  exact ((F.absorbedRealCDF_apply hx t y.val).trans hSieg).symm

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
