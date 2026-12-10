module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonUniformLocalization
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonClampMarkov
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! The whole continuous path law of the terminal Vandermonde tilt of
the Gaussian Karlin–McGregor killed reference. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

/-- The normalized reference obtained by the terminal Vandermonde tilt
of the original surviving paths. -/
def gaussianDysonTerminalTilt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (y : StrictY n) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) : Measure Ω :=
  nnrealKilledRandomInitialDoobMeasure P y X τ (chamberVandermonde n) (fun _ => 1) T

/-- At a fixed strict start the terminal change of measure is the literal
survival indicator times the Vandermonde ratio of the original positions. -/
theorem gaussianDysonTerminalTilt_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (y : StrictY n) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hStart : ∀ᵐ ω ∂P, X 0 ω = y.val)
    (hLive : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → StrictMono (X T ω)) :
    gaussianDysonTerminalTilt P y X τ T = P.withDensity
      ({ω | (T : WithTop ℝ≥0) < τ ω}.indicator (fun ω =>
        ENNReal.ofReal (vandermonde (X T ω) / vandermonde y.val))) := by
  unfold gaussianDysonTerminalTilt nnrealKilledRandomInitialDoobMeasure
  apply withDensity_congr_ae
  filter_upwards [hStart,hLive] with ω h0 hT
  by_cases hω : ω ∈ {ω | (T : WithTop ℝ≥0) < τ ω}
  · have h₀ : X (0 : ℝ).toNNReal ω ∈ strictChamber n := by
      rw [Real.toNNReal_zero,h0]
      exact y.property
    have ht : X (T : ℝ).toNNReal ω ∈ strictChamber n := by
      rw [Real.toNNReal_coe]
      exact hT hω
    simp only [indicator_of_mem hω, inv_one, chamberVandermonde,
      liveCarrierPath_coe_of_mem y X 0 ω h₀, liveCarrierPath_coe_of_mem y X T ω ht,
      Real.toNNReal_zero, Real.toNNReal_coe,h0,ENNReal.ofReal_div_of_pos (vandermonde_pos y.property)]
    rw [one_div,div_eq_mul_inv,mul_comm]
  · simp only [indicator_of_notMem hω]

set_option backward.isDefEq.respectTransparency false in
/-- The terminal tilt has the actual Dyson path law through the chosen
horizon whenever the original killed trajectories have the Gaussian
Karlin–McGregor transition on every earlier event. -/
theorem gaussianDysonTerminalTilt_top_path_law
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (x : GTInteriorRow (univ : Set ℝ) N)
    (G : BrownianGTCanonicalArray (Measure.dirac x))
    (X : ℝ≥0 → Ω → Fin (N+1) → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hX : ∀ t : ℝ≥0, Measurable[ℱ t] (X t)) (hCont : ∀ ω, Continuous (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → StrictMono (X t ω))
    (hStart : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      let y := fullLineBrownianChamberEquiv (N+1) x
      nnrealKilledCarrierMeasure (P.restrict A) y X τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) y X τ s).bind (gaussianKM (N+1) (t-s)))
    (T : ℝ≥0) :
    let Q := gaussianDysonTerminalTilt P (fullLineBrownianChamberEquiv (N+1) x) X τ T
    let F (ω : Ω) : C(Iic T, Fin (N+1) → ℝ) :=
      ⟨fun t => X t.val ω,(hCont ω).comp continuous_subtype_val⟩
    IsProbabilityMeasure Q ∧
      Q.map F = (brownianGTCanonicalMeasure (Measure.dirac x)).map
        (fun p => ((G.ref N).continuousPath p).restrict (Iic T)) ∧
      ∀ c r, Q (brownianDysonPrefixTube X c r T) =
        (brownianGTCanonicalMeasure (Measure.dirac x)) (brownianDysonPrefixTube (G.ref N).path c r T) := by
  intro Q F
  let n := N+1
  let e := fullLineBrownianChamberEquiv n
  let y := e x
  let V := chamberVandermonde n
  let hObs (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath y X t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ (strictChamber n)
      (isOpen_strictChamber n).measurableSet y X t (hX t)
  obtain ⟨hQ,hInit,M,hZ,hM,hMarkov⟩ := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov P y X τ ℱ
    hτ hObs (gaussianKM n) (gaussianKM_zero n) (gaussianKM_add n)
    V (measurable_chamberVandermonde n) (chamberVandermonde_pos_finite n) (fun _ => 1)
    rfl (fun _ => by simp) (fun _ _ => by simp)
    (fun t z => by simpa only [one_mul] using gaussianKM_vandermonde_eigen n t z) hStep hAlive T
  let Z (t : ℝ≥0) (ω : Ω) := liveCarrierPath y X (min t T : ℝ≥0) ω
  let : IsProbabilityMeasure Q := hQ
  let P' := brownianGTCanonicalMeasure (Measure.dirac x)
  let Y (t : ℝ≥0) := gtObserve brownianGTPoint G.ref.raw N t
  obtain ⟨hY,hYInit,hYMarkov,hYRead⟩ := brownianGTCanonical_top_typed_law G
  let Y' (t : ℝ≥0) := e ∘ Y t
  have hY' (t : ℝ≥0) : StronglyMeasurable (Y' t) := (e.measurable.comp (hY t).measurable).stronglyMeasurable
  have hY'M : HasNaturalMarkovProperty P' Y' hY' (gaussianDysonTransitions n) := by
    apply HasNaturalMarkovProperty.project P' Y hY (brownianGTTransitions N) hYMarkov e e.measurable
    intro s t _
    rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
    ext1 z
    rw [Kernel.map_apply _ e.measurable,Kernel.comap_apply]
    exact brownianGTTransitions_kernel N s t z
  have hInit' : Q.map (Z 0) = P'.map (Y' 0) := by
    have h0 : liveCarrierPath y X 0 =ᵐ[P] fun _ => y := by
      filter_upwards [hStart] with ω hω
      apply Subtype.ext
      have hz : X (0 : ℝ).toNNReal ω ∈ strictChamber n := by
        rw [Real.toNNReal_zero,hω]
        exact x.property.1
      rw [liveCarrierPath_coe_of_mem y X 0 ω hz,Real.toNNReal_zero,hω]
      rfl
    change Q.map (Z 0) = P'.map (e ∘ Y 0)
    rw [show Q.map (Z 0) = P.map (liveCarrierPath y X 0) from hInit,
      Measure.map_congr h0,Measure.map_const,measure_univ,one_smul,
      ← Measure.map_map e.measurable (hY 0).measurable,hYInit,Measure.map_dirac' e.measurable x]
  let F' (p : BrownianGTCanonicalSample (Measure.dirac x)) :=
    ((G.ref N).continuousPath p).restrict (Iic T)
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  have hFm : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun u => (hX u.val).mono (ℱ.le _) le_rfl
  have hF'm : Measurable F' := ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval u.val).comp (G.ref N).continuousPath_measurable
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) < τ ω :=
    ae_survives_under_nnrealKilledRandomInitialDoobMeasure P y X τ V (fun _ => 1) T (hτ T)
  have hRead (t : Iic T) : (fun ω => (Z t.val ω).val) =ᵐ[Q] (fun ω => F ω t) := by
    filter_upwards [hSurv,hQabs.ae_le hLive] with ω hω hL
    have ht : (t : ℝ≥0) ≤ T := t.property
    have hmem : X (t.val : ℝ).toNNReal ω ∈ strictChamber n := by
      rw [Real.toNNReal_coe]
      change StrictMono (X t.val ω)
      exact hL t.val (hω t.val ht)
    change (liveCarrierPath y X (min t.val T : ℝ≥0) ω).val = X t.val ω
    rw [min_eq_left ht,liveCarrierPath_coe_of_mem y X t.val ω hmem,Real.toNNReal_coe]
  have hRead' (t : Iic T) : (fun p => (Y' t.val p).val) =ᵐ[P'] (fun p => F' p t) := by
    filter_upwards [hYRead t.val,(G.ref N).continuousPath_eq] with p hp hc
    change (e (Y t.val p)).val = (G.ref N).continuousPath p t.val
    rw [fullLineBrownianChamberEquiv_val,hp,hc]
  have hLaw : Q.map F = P'.map F' := by
    apply map_continuousSegment_eq_of_common_markov_through Q P' T F F' hFm hF'm
      Z hZ Y' hY' Subtype.val measurable_subtype_coe hRead hRead' hInit' hMarkov hY'M
    intro s t hst ht
    rw [hM s t,min_eq_left ht,min_eq_left (hst.trans ht)]
    rfl
  refine ⟨hQ,hLaw,fun c r => ?_⟩
  have hSet : brownianDysonPrefixTube X c r T = {ω | ∀ s : Iic T,
      F ω s ∈ Metric.ball (fun _ => c) r} := by
    ext ω
    exact ⟨fun h s => h s.val s.property,fun h s hs => h ⟨s,hs⟩⟩
  rw [hSet]
  exact brownianDyson_tube_probability_eq_of_top_path_law G Q T F hFm hLaw c r

end InterlacingDiffusions.Stochastic.ScalarStartLaw
