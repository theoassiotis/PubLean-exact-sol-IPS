module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJointJets

/-! Compact-parameter endpoint traces for the actual killed dual density
and its normalized terminal derivative at two regular absorbing walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 550000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u : ℝ}

theorem physicalAbsorbingEndpoints_eq (hlu : l < u) :
    scalarAbsorbingLower (Ioo l u) = (l : EReal) ∧ scalarAbsorbingUpper (Ioo l u) = (u : EReal) := by
  have hCl (e : ℝ) (he : e ∈ Icc l u) :
      (e : EReal) ∈ closure (Real.toEReal '' Ioo l u) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt (by rwa [closure_Ioo hlu.ne])
  have hBnd : closure (Real.toEReal '' Ioo l u) ⊆
      Icc (scalarAbsorbingLower (Ioo l u)) (scalarAbsorbingUpper (Ioo l u)) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  refine ⟨le_antisymm (hBnd (hCl l ⟨le_rfl,hlu.le⟩)).1 (le_sInf ?_),
    le_antisymm (sSup_le ?_) (hBnd (hCl u ⟨hlu.le,le_rfl⟩)).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.1.le
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.2.le

private theorem lintegral_ofReal_lt_top_on_subinterval (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc l u)) {A : Set ℝ} (hA : A ⊆ Icc l u) :
    (∫⁻ z in A, ENNReal.ofReal (f z)) < ⊤ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (lintegral_mono_set hA).trans_lt
  have hB : ∀ᵐ z ∂volume.restrict (Icc l u), ENNReal.ofReal (f z) ≤ ENNReal.ofReal M :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz))
  apply (lintegral_mono_ae hB).trans_lt
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Both dual physical endpoints are finite-scale accessible under the
two regular primal coefficient traces. The test uses the actual open interval. -/
theorem dual_fellerSigma_finite_at_both_ends (E : ScalarTwoRegularExtension a b l u)
    {c k : ℝ} (hk : 0 < k) (q : Ioo l u) :
    scalarFellerLowerSigma E.diffusion E.dualDrift (Ioo l u) c k q.val < ⊤ ∧
      scalarFellerUpperSigma E.diffusion E.dualDrift (Ioo l u) c k q.val < ⊤ := by
  let R₀ : ScalarDiffusionRegularOn E.diffusion E.dualDrift univ := E.regular.dual
  have hS : ContinuousOn (scalarSpeedPrimitive E.diffusion E.dualDrift c k) (Icc l u) :=
    fun z _ => (R₀.hasDerivAt_speedPrimitive (mem_univ c) (mem_univ z) hk).continuousAt.continuousWithinAt
  have hD := (R₀.scaleDensity_continuousOn (mem_univ c) k).mono (subset_univ (Icc l u))
  have hl : Ioo l u ∩ Iic q.val ⊆ Icc l u := inter_subset_left.trans Ioo_subset_Icc_self
  have hu : Ioo l u ∩ Ici q.val ⊆ Icc l u := inter_subset_left.trans Ioo_subset_Icc_self
  constructor
  · unfold scalarFellerLowerSigma scalarFellerSigma
    exact lintegral_ofReal_lt_top_on_subinterval _ (continuousOn_const.sub hS |>.mul hD) hl
  · unfold scalarFellerUpperSigma
    exact lintegral_ofReal_lt_top_on_subinterval _
      ((R₀.fellerIntegrand_contDiffOn (mem_univ c) hk).continuousOn.mono (subset_univ _)) hu

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarTwoRegularExtension a b l u}
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "R" => (dualInteriorRegular (E := E))
local notation "p" => actualLifetimeRegularDensity G R hNull hc hk
local notation "m" => scalarSpeedDensity E.diffusion E.dualDrift c k

/-- Both actual killed dual entries used in C and D admit zero absorbing
start traces, uniformly on bounded positive times and compact terminal sets. -/
theorem eventually_actualDualCD_abs_lt_compact_at_physical_end
    (hlu : l < u) (lower : Bool)
    {KC KD : Set ℝ} (hKC : IsCompact KC) (hKCI : KC ⊆ Ioo l u)
    (hKD : IsCompact KD) (hKDI : KD ⊆ Ioo l u)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : Ioo l u in scalarEndpointStartFilter (Ioo l u) ((if lower then l else u : ℝ) : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KC, |deriv (fun v => p t y.val v / m v) z| < ε) ∧
        (∀ z ∈ KD, |p t y.val z| < ε) := by
  let q : Ioo l u := ⟨c,hc⟩
  obtain ⟨hL,hU⟩ := physicalAbsorbingEndpoints_eq hlu
  obtain ⟨hSigmaₗ,hSigmaᵤ⟩ := dual_fellerSigma_finite_at_both_ends E hk q
  cases lower
  · simp only [Bool.false_eq_true,ite_false,← hU]
    filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperSigma_lt_top
      R hNull hc hk hKC hKCI q hSigmaᵤ T hε,
      G.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top R hNull hc hk hKD hKDI q hSigmaᵤ T hε]
      with y hC hD t ht htT
    exact ⟨hC t ht htT,hD t ht htT⟩
  · simp only [ite_true,← hL]
    filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerSigma_lt_top
      R hNull hc hk hKC hKCI q hSigmaₗ T hε,
      G.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top R hNull hc hk hKD hKDI q hSigmaₗ T hε]
      with y hC hD t ht htT
    exact ⟨hC t ht htT,hD t ht htT⟩

/-- The normalized terminal derivative can be evaluated from the genuine
interior derivative of the reversed start row by speed symmetry. -/
theorem actualNormalizedDual_terminalDeriv_eq_reversed_start
    {t : ℝ≥0} (ht : 0 < t) (y z : Ioo l u) :
    deriv (fun v => p t y.val v / m v) z.val =
      deriv (fun v => p t v y.val) z.val / m y.val := by
  have hz : (fun v => p t y.val v / m v) =ᶠ[𝓝 z.val] fun v => p t v y.val / m y.val := by
    filter_upwards [isOpen_Ioo.mem_nhds z.property] with v hv
    apply (div_eq_div_iff ((dualInteriorRegular (E := E)).speedDensity_pos (c := c) hk hv).ne'
      ((dualInteriorRegular (E := E)).speedDensity_pos (c := c) hk y.property).ne').mpr
    simpa only [mul_comm] using (actualLifetimeRegularDensity_properties G R hNull hc hk ht).2.2.2 y ⟨v,hv⟩
  exact (Filter.EventuallyEq.deriv_eq hz).trans
    ((actualLifetimeRegularDensity_differentiableAt_start G R hNull hc hk ht z.property y).hasDerivAt.div_const _).deriv

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
