module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGaussianKilledEarlier
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonTerminalTiltPath
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Analysis.BrownianEntranceLimit

/-! The actual Brownian terminal reference for the common-start entrance
normalization. The sample space and every coordinate driver are canonical. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation:max "ΩB" n:max => ConstructedBrownianDriverSpace (Fin n)
local notation:max "PB" n:max => constructedBrownianDriverMeasure (Fin n)
local notation:max "BB" n:max => constructedBrownianDriver (Fin n)
local notation:max "ℱB" n:max => constructedBrownianDriverFiltration (Fin n)

/-- Independent Brownian motion started at the given strict vector, with
the literal rate-one coordinate drivers. -/
def canonicalBrownianDysonRawPath {n : ℕ} (y : StrictY n)
    (t : ℝ≥0) (ω : ΩB n) (i : Fin n) : ℝ :=
  y.val i + BB n i t ω

theorem canonicalBrownianDysonRawPath_adapted {n : ℕ} (y : StrictY n) (t : ℝ≥0) :
    Measurable[ℱB n t] (canonicalBrownianDysonRawPath y t) := by
  let : MeasurableSpace (ΩB n) := (ℱB n) t
  exact Measurable.of_eval fun i => ((constructedBrownianDrivers_contract (Fin n)).2.1 i t).measurable.const_add _

theorem canonicalBrownianDysonRawPath_measurable {n : ℕ} (y : StrictY n) (t : ℝ≥0) :
    Measurable (canonicalBrownianDysonRawPath y t) :=
  (canonicalBrownianDysonRawPath_adapted y t).mono ((ℱB n).le t) le_rfl

theorem ae_canonicalBrownianDysonRawPath_initial {n : ℕ} (y : StrictY n) :
    ∀ᵐ ω ∂PB n, canonicalBrownianDysonRawPath y 0 ω = y.val := by
  filter_upwards [ae_all_iff.mpr (fun i => ((constructedBrownianDrivers_contract (Fin n)).1 i).eval_zero_ae_eq_zero)]
    with ω hω
  exact funext fun i => by simp only [canonicalBrownianDysonRawPath,hω,add_zero]

theorem ae_canonicalBrownianDysonRawPath_continuous {n : ℕ} (y : StrictY n) :
    ∀ᵐ ω ∂PB n, Continuous (fun t => canonicalBrownianDysonRawPath y t ω) := by
  filter_upwards [ae_all_iff.mpr (fun i => ((constructedBrownianDrivers_contract (Fin n)).1 i).cont)] with ω hω
  exact continuous_pi fun i => continuous_const.add (hω i)

/-- Survival means strict ordering throughout the closed observation prefix. -/
def canonicalBrownianDysonSurvival {n : ℕ} (y : StrictY n) (T : ℝ≥0) : Set (ΩB n) :=
  openPathSurvival (strictChamber n) (canonicalBrownianDysonRawPath y) T

/-- The literal terminal Vandermonde weight on the no-collision event. -/
def canonicalBrownianDysonTerminalWeight {n : ℕ} (y : StrictY n) (T : ℝ≥0)
    (ω : ΩB n) : ℝ≥0∞ :=
  (canonicalBrownianDysonSurvival y T).indicator
    (fun ω => ENNReal.ofReal (vandermonde (canonicalBrownianDysonRawPath y T ω) / vandermonde y.val)) ω

/-- The finite-horizon Brownian reference on the original Brownian space. -/
def canonicalBrownianDysonTerminalReference {n : ℕ} (y : StrictY n) (T : ℝ≥0) : Measure (ΩB n) :=
  (PB n).withDensity (canonicalBrownianDysonTerminalWeight y T)

private theorem killedCarrierMeasure_congr_path {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E} (P : Measure Ω) (x : S)
    {X Y : ℝ≥0 → Ω → E} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (hEq : ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω) :
    nnrealKilledCarrierMeasure P x X τ t = nnrealKilledCarrierMeasure P x Y τ t := by
  classical
  unfold nnrealKilledCarrierMeasure
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae hEq] with ω hω
  exact congrArg (fun z : E => if hz : z ∈ S then (⟨z,hz⟩ : S) else x) (hω _)

/-- The actual Gaussian killed transition on every earlier event, with
one collision clock used at all observation times. -/
theorem exists_canonicalBrownianDysonCollisionClock {N : ℕ} (y : StrictY (N+1)) :
    ∃ τ : ΩB (N+1) → WithTop ℝ≥0,
      IsStoppingTime (ℱB (N+1)) τ ∧ (∀ᵐ ω ∂PB (N+1), 0 < τ ω) ∧
      (∀ᵐ ω ∂PB (N+1), ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) < τ ω ↔ ω ∈ canonicalBrownianDysonSurvival y t) ∧
      ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱB (N+1) s] A →
        nnrealKilledCarrierMeasure ((PB (N+1)).restrict A) y (canonicalBrownianDysonRawPath y) τ t =
          (nnrealKilledCarrierMeasure ((PB (N+1)).restrict A) y (canonicalBrownianDysonRawPath y) τ s).bind
            (gaussianKM (N+1) (t-s)) := by
  let n := N+1
  let P := PB n
  let B := BB n
  let ℱ := ℱB n
  let : P.IsComplete := constructedBrownianDriverMeasure_complete _
  obtain ⟨hB,hBa,hInd,_,_,hNull⟩ := constructedBrownianDrivers_contract (Fin n)
  let R := fullLineBrownianR
  have hc : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨F₀⟩ := exists_lifetimeScalarKernelFamily_of_regular (hB 0) ℱ (hBa 0) (hInd 0)
    (fun A _ hA => hNull A hA) R hc E
  let x := (fullLineBrownianChamberEquiv n).symm y
  let ξ (i : Fin n) : (univ : Set ℝ) := ⟨x.val i,x.property.2 i⟩
  let F (i : Fin n) := (exists_regular_family_for_exhaustion (hB i) ℱ (hBa i) (hInd i)
    (fun A _ hA => hNull A hA) R (exhaustionAtStart E (startingStage E (ξ i))
      (mem_startingStage E (ξ i)))).some
  let δ (j : ℕ) := RandomInitialWalls.gapParameter (fun _ : Unit => x.val) j ()
  have hδ (j : ℕ) : 0 < δ j := RandomInitialWalls.gapParameter_pos x.property.1 j
  have hδ₀ : Tendsto δ atTop (𝓝 0) := RandomInitialWalls.gapParameter_tendsto (fun _ : Unit => x.val) ()
  have hGap (j : ℕ) (i : Fin N) : 2*δ j ≤ x.val i.succ - x.val i.castSucc :=
    RandomInitialWalls.two_mul_gapParameter_le_gap x.property.1 j i
  let τ := DualInterlacingClock.lifetime F δ
  refine ⟨τ,DualInterlacingClock.lifetime_isStoppingTime F δ,
    Eventually.of_forall (DualInterlacingClock.lifetime_pos F δ (hδ 0) (hGap 0)),?_,?_⟩
  · have hClock := DualInterlacingClock.lt_lifetime_iff_no_collision F δ hδ hδ₀ hGap
    have hEq (i : Fin n) := ScalarInteriorFamily.ae_fullLineBrownian_path_eq (F i)
    filter_upwards [hClock,ae_all_iff.mpr hEq,ae_canonicalBrownianDysonRawPath_initial y,
      ae_canonicalBrownianDysonRawPath_continuous y] with ω hC hF h0 hCont t
    have hRaw (r : ℝ≥0) : DualInterlacingClock.path F r ω = canonicalBrownianDysonRawPath y r ω :=
      funext fun i => (hF i).2 r
    constructor
    · intro ht r hr
      change StrictMono (canonicalBrownianDysonRawPath y r ω)
      apply strictMono_of_no_collision _ hCont
      · rw [h0]
        exact y.property
      · intro u hu
        by_contra h
        apply (hC t |>.mp ht).1
        refine ⟨u,hu.trans hr,?_⟩
        rw [hRaw u]
        exact h
    · intro ht
      refine (hC t).mpr ⟨?_,fun i => (hF i).1 ▸ WithTop.coe_lt_top t⟩
      rintro ⟨r,hr,hBad⟩
      apply hBad
      rw [hRaw r]
      exact (ht r hr).injective
  · have hStep := brownianGaussianKilled_earlier_event F₀ hNull
      (constructedBrownianDrivers_iIndepFun_paths (Fin n))
      (constructedBrownianDrivers_vector_increment_indep (Fin n)) x F δ hδ hδ₀ hGap
    have he : (fullLineBrownianChamberEquiv (N+1)) x = y :=
      (fullLineBrownianChamberEquiv n).apply_symm_apply y
    have hX : (fun t ω i => x.val i + BB n i t ω) = canonicalBrownianDysonRawPath y := rfl
    intro s t hst A hA
    have h := hStep s t hst A hA
    change nnrealKilledCarrierMeasure (P.restrict A) ((fullLineBrownianChamberEquiv (N+1)) x)
      (fun t ω i => x.val i + BB n i t ω) τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) ((fullLineBrownianChamberEquiv (N+1)) x)
          (fun t ω i => x.val i + BB n i t ω) τ s).bind (gaussianKM (N+1) (t-s)) at h
    rw [he,hX] at h
    exact h

private theorem exists_canonicalBrownianDysonContinuousVersion {n : ℕ} (y : StrictY n) :
    ∃ X : ℝ≥0 → ΩB n → Fin n → ℝ,
      (∀ t, Measurable[(ℱB n) t] (X t)) ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      ∀ᵐ ω ∂PB n, ∀ t, X t ω = canonicalBrownianDysonRawPath y t ω := by
  classical
  let X := canonicalBrownianDysonRawPath y
  let A : Set (ΩB n) := {ω | Continuous (fun t => X t ω)}
  have hA : ∀ᵐ ω ∂PB n, ω ∈ A := ae_canonicalBrownianDysonRawPath_continuous y
  have hNull : (PB n) Aᶜ = 0 := ae_iff.mp hA
  have hAM : MeasurableSet[(ℱB n) 0] A := by
    have h := ((constructedBrownianDrivers_contract (Fin n)).2.2.2.2.2 Aᶜ hNull).compl
    simpa only [compl_compl] using h
  let Y (t : ℝ≥0) : ΩB n → Fin n → ℝ := A.piecewise (X t) (fun _ => y.val)
  refine ⟨Y,?_,?_,?_⟩
  · intro t
    let : MeasurableSpace (ΩB n) := (ℱB n) t
    exact (canonicalBrownianDysonRawPath_adapted y t).piecewise
      ((ℱB n).mono bot_le _ hAM) measurable_const
  · intro ω
    by_cases hω : ω ∈ A
    · have h := show Continuous (fun t => X t ω) from hω
      simpa only [Y,Set.piecewise_eq_of_mem A _ _ hω] using h
    · simpa only [Y,Set.piecewise_eq_of_notMem A _ _ hω] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => y.val))
  · filter_upwards [hA] with ω hω t
    exact Set.piecewise_eq_of_mem A _ _ hω

private theorem canonicalBrownianDyson_openPathSurvival_measurable {n : ℕ} (y : StrictY n)
    {S : Set (Fin n → ℝ)} (hS : IsOpen S) (T : ℝ≥0) :
    MeasurableSet (openPathSurvival S (canonicalBrownianDysonRawPath y) T) := by
  let : (PB n).IsComplete := constructedBrownianDriverMeasure_complete _
  obtain ⟨X,hXm,hXc,hEq⟩ := exists_canonicalBrownianDysonContinuousVersion y
  have hm := measurableSet_openPathSurvival hS X T (fun t _ => (hXm t).mono ((ℱB n).le t) le_rfl) hXc
  have he : openPathSurvival S X T =ᵐ[PB n]
      openPathSurvival S (canonicalBrownianDysonRawPath y) T := by
    filter_upwards [hEq] with ω hω
    simp only [openPathSurvival,mem_ofPred_eq,hω]
  exact (hm.nullMeasurableSet.congr he).measurable_of_complete

theorem measurableSet_canonicalBrownianDysonSurvival {n : ℕ} (y : StrictY n) (T : ℝ≥0) :
    MeasurableSet (canonicalBrownianDysonSurvival y T) :=
  canonicalBrownianDyson_openPathSurvival_measurable y (isOpen_strictChamber n) T

theorem measurableSet_canonicalBrownianDysonPrefixTube {N : ℕ} (y : StrictY (N+1))
    (c r : ℝ) (T : ℝ≥0) :
    MeasurableSet (brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T) :=
  canonicalBrownianDyson_openPathSurvival_measurable y Metric.isOpen_ball T

theorem measurable_canonicalBrownianDysonTerminalWeight {n : ℕ} (y : StrictY n) (T : ℝ≥0) :
    Measurable (canonicalBrownianDysonTerminalWeight y T) := by
  have h := (continuous_vandermonde.measurable.comp
    (canonicalBrownianDysonRawPath_measurable y T)).div_const (vandermonde y.val)
  exact h.ennreal_ofReal.indicator (measurableSet_canonicalBrownianDysonSurvival y T)

/-- The literal tilt of independent Brownian motion has the same prefix
tube probabilities as the actual strict-start Brownian Dyson row. -/
theorem canonicalBrownianDysonTerminalReference_tube_law {N : ℕ} (y : StrictY (N+1))
    (G : BrownianGTCanonicalArray (Measure.dirac ((fullLineBrownianChamberEquiv (N+1)).symm y)))
    (T : ℝ≥0) :
    IsProbabilityMeasure (canonicalBrownianDysonTerminalReference y T) ∧
      ∀ c r, (canonicalBrownianDysonTerminalReference y T)
          (brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T) =
        (brownianGTCanonicalMeasure (Measure.dirac ((fullLineBrownianChamberEquiv (N+1)).symm y)))
          (brownianDysonPrefixTube (G.ref N).path c r T) := by
  let P := PB (N+1)
  let ℱ := ℱB (N+1)
  let x := (fullLineBrownianChamberEquiv (N+1)).symm y
  let Y := canonicalBrownianDysonRawPath y
  let Q := canonicalBrownianDysonTerminalReference y T
  have hx : x.val = y.val := rfl
  have he : (fullLineBrownianChamberEquiv (N+1)) x = y :=
    (fullLineBrownianChamberEquiv (N+1)).apply_symm_apply y
  obtain ⟨τ,hτ,hAlive,hSurv,hStep⟩ := exists_canonicalBrownianDysonCollisionClock y
  obtain ⟨X,hXm,hXc,hEq⟩ := exists_canonicalBrownianDysonContinuousVersion y
  have hτm (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hτ.measurableSet_gt t)
  have hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → StrictMono (X t ω) := by
    filter_upwards [hSurv,hEq] with ω hω hX t ht
    rw [hX t]
    exact ((hω t).mp ht) t le_rfl
  have hStart : ∀ᵐ ω ∂P, X 0 ω = x.val := by
    filter_upwards [hEq,ae_canonicalBrownianDysonRawPath_initial y] with ω hω h0
    rw [hω 0,h0,hx]
  have hStep' : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) ((fullLineBrownianChamberEquiv (N+1)) x) X τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) ((fullLineBrownianChamberEquiv (N+1)) x) X τ s).bind
          (gaussianKM (N+1) (t-s)) := by
    intro s t hst A hA
    rw [he,killedCarrierMeasure_congr_path (P.restrict A) y τ t (ae_restrict_of_ae hEq),
      killedCarrierMeasure_congr_path (P.restrict A) y τ s (ae_restrict_of_ae hEq)]
    exact hStep s t hst A hA
  obtain ⟨hQ,_,hTube⟩ := gaussianDysonTerminalTilt_top_path_law P x G X ℱ hXm hXc
    τ hτm hAlive hLive hStart hStep' T
  have hDensity : gaussianDysonTerminalTilt P y X τ T = Q := by
    rw [gaussianDysonTerminalTilt_eq_withDensity P y X τ T
      (hStart.mono fun _ h => h.trans hx) (hLive.mono fun _ h => h T)]
    unfold Q canonicalBrownianDysonTerminalReference canonicalBrownianDysonTerminalWeight
    apply withDensity_congr_ae
    filter_upwards [hSurv,hEq] with ω hω hX
    by_cases hb : ω ∈ canonicalBrownianDysonSurvival y T
    · have hA : ω ∈ {ω | (T : WithTop ℝ≥0) < τ ω} := (hω T).mpr hb
      rw [indicator_of_mem hA,indicator_of_mem hb,hX T]
    · have hA : ω ∉ {ω | (T : WithTop ℝ≥0) < τ ω} := fun ha => hb ((hω T).mp ha)
      rw [indicator_of_notMem hA,indicator_of_notMem hb]
  rw [he,hDensity] at hQ hTube
  refine ⟨hQ,fun c r => ?_⟩
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hE : brownianDysonPrefixTube Y c r T =ᵐ[Q] brownianDysonPrefixTube X c r T :=
    hQabs.ae_le (by
      filter_upwards [hEq] with ω hω
      simp only [brownianDysonPrefixTube,openPathSurvival,mem_ofPred_eq,hω,Y])
  exact (measure_congr hE).trans (hTube c r)

/-- Every strict start sufficiently close to the common point has the
specified literal Brownian tube mass on one common short horizon. -/
theorem exists_canonicalBrownianDysonTerminalReference_tube_probability_gt (N : ℕ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞} (hq : q < 1) :
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ (y : StrictY (N+1)), (∀ i, |y.val i - c| ≤ δ) → ∀ t ≤ T,
        q < (canonicalBrownianDysonTerminalReference y t)
          (brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r t) := by
  obtain ⟨δ,hδ,T,hT,hLocal⟩ := exists_brownianDyson_tube_probability_gt N c hr hq
  refine ⟨δ,hδ,T,hT,?_⟩
  intro y hy t ht
  let x := (fullLineBrownianChamberEquiv (N+1)).symm y
  obtain ⟨G⟩ := exists_brownianGTCanonicalArray (Measure.dirac x)
  rw [(canonicalBrownianDysonTerminalReference_tube_law y G t).2 c r]
  exact hLocal x (show ∀ i, |x.val i - c| ≤ δ from hy) G t ht

private theorem canonicalBrownianDyson_killedTerminal {N : ℕ} (y : StrictY (N+1)) (T : ℝ≥0) :
    (((PB (N+1)).restrict (canonicalBrownianDysonSurvival y T)).map
      (liveCarrierPath y (canonicalBrownianDysonRawPath y) T)) = gaussianKM (N+1) T y := by
  let P := PB (N+1)
  let X := canonicalBrownianDysonRawPath y
  obtain ⟨τ,hτ,hAlive,hSurv,hStep⟩ := exists_canonicalBrownianDysonCollisionClock y
  have hSet : {ω | (T : WithTop ℝ≥0) < τ ω} =ᵐ[P] canonicalBrownianDysonSurvival y T :=
    hSurv.mono fun ω hω => propext (hω T)
  have hR : P.restrict {ω | (T : WithTop ℝ≥0) < τ ω} = P.restrict (canonicalBrownianDysonSurvival y T) :=
    Measure.restrict_congr_set hSet
  have h0 : liveCarrierPath y X 0 =ᵐ[P] fun _ => y := by
    filter_upwards [ae_canonicalBrownianDysonRawPath_initial y] with p h₀
    apply Subtype.ext
    have hp : X (0 : ℝ).toNNReal p ∈ strictChamber (N+1) := by
      rw [Real.toNNReal_zero,show X 0 p = y.val from h₀]
      exact y.property
    rw [liveCarrierPath_coe_of_mem y X 0 p hp,Real.toNNReal_zero]
    exact h₀
  have hf : nnrealKilledCarrierMeasure P y X τ (0 : ℝ) = Measure.dirac y := by
    have hl : ∀ᵐ ω ∂P, ω ∈ {ω | (0 : WithTop ℝ≥0) < τ ω} := hAlive
    have hh : P.restrict {ω | (0 : WithTop ℝ≥0) < τ ω} = P := Measure.restrict_eq_self_of_ae_mem hl
    unfold nnrealKilledCarrierMeasure
    simp only [Real.toNNReal_zero,WithTop.coe_zero]
    rw [hh,Measure.map_congr h0,
      Measure.map_const,measure_univ,one_smul]
  have hLaw : nnrealKilledCarrierMeasure P y X τ T = gaussianKM (N+1) T y := by
    by_cases ht : T = 0
    · subst ht
      simpa only [NNReal.coe_zero,gaussianKM_zero,Kernel.id_apply] using hf
    · have h := hStep 0 T (pos_iff_ne_zero.mpr ht) univ MeasurableSet.univ
      rw [Measure.restrict_univ,NNReal.coe_zero,tsub_zero] at h
      change nnrealKilledCarrierMeasure P y X τ T =
        (nnrealKilledCarrierMeasure P y X τ 0).bind (gaussianKM (N+1) T) at h
      rw [hf,Measure.dirac_bind (Kernel.measurable _)] at h
      exact h
  unfold nnrealKilledCarrierMeasure at hLaw
  rw [Real.toNNReal_coe,hR] at hLaw
  exact hLaw

/-- Under the literal terminal tilt, the observed numerical terminal row
has precisely the Gaussian Dyson transition law in ambient coordinates. -/
theorem canonicalBrownianDysonTerminalReference_terminalMeasure {N : ℕ} (y : StrictY (N+1)) (T : ℝ≥0) :
    (canonicalBrownianDysonTerminalReference y T).map (canonicalBrownianDysonRawPath y T) =
      (gaussianDyson (N+1) T y).map Subtype.val := by
  let n := N+1
  let P := PB n
  let X := canonicalBrownianDysonRawPath y
  let D := canonicalBrownianDysonSurvival y T
  let U := liveCarrierPath y X T
  let V (z : StrictY n) := chamberVandermonde n z / chamberVandermonde n y
  let w (ω : ΩB n) := ENNReal.ofReal (vandermonde (X T ω) / vandermonde y.val)
  let Q := canonicalBrownianDysonTerminalReference y T
  have hD : MeasurableSet D := measurableSet_canonicalBrownianDysonSurvival y T
  have hm : Measurable U := liveCarrierPath_measurable_at (isOpen_strictChamber n).measurableSet y X T
    (canonicalBrownianDysonRawPath_measurable y T)
  have hV : Measurable V := (measurable_chamberVandermonde n).div_const _
  have hRead : (fun ω => (U ω).val) =ᵐ[P.restrict D] X T := by
    filter_upwards [ae_restrict_mem hD] with ω hω
    have hs : X T ω ∈ strictChamber n := hω T le_rfl
    change (liveCarrierPath y X T ω).val = X T ω
    rw [liveCarrierPath_coe_of_mem y X T ω (by rwa [Real.toNNReal_coe]),Real.toNNReal_coe]
  have hQ : Q = (P.restrict D).withDensity (V ∘ U) := by
    change P.withDensity (D.indicator w) = _
    rw [withDensity_indicator hD]
    apply withDensity_congr_ae
    filter_upwards [hRead] with ω hw
    change ENNReal.ofReal (vandermonde (X T ω) / vandermonde y.val) =
      ENNReal.ofReal (vandermonde (U ω).val) / ENNReal.ofReal (vandermonde y.val)
    rw [ENNReal.ofReal_div_of_pos (vandermonde_pos y.property),hw]
  have hDyson : (gaussianKM n T y).withDensity V = gaussianDyson n T y := by
    unfold gaussianDyson hTransform weightedKernel
    rw [inv_one,Kernel.withDensity_apply _ (measurable_weight
      (measurable_chamberVandermonde n) (measurable_chamberVandermonde n) 1)]
    simp only [one_mul,V]
  have hAbs : Q ≪ P.restrict D := hQ.symm ▸ withDensity_absolutelyContinuous _ _
  change Q.map (X T) = _
  rw [← Measure.map_congr (hAbs.ae_eq hRead)]
  change Q.map (Subtype.val ∘ U) = _
  rw [← Measure.map_map measurable_subtype_coe hm,hQ,map_withDensity_observable _ U V hm hV]
  rw [show (P.restrict D).map U = gaussianKM n T y from canonicalBrownianDyson_killedTerminal y T,hDyson]

theorem canonicalBrownianDysonTerminalReference_properties {N : ℕ} (y : StrictY (N+1)) (T : ℝ≥0) :
    IsProbabilityMeasure (canonicalBrownianDysonTerminalReference y T) ∧
      (canonicalBrownianDysonTerminalReference y T).map (canonicalBrownianDysonRawPath y T) =
        (gaussianDyson (N+1) T y).map Subtype.val := by
  let x := (fullLineBrownianChamberEquiv (N+1)).symm y
  obtain ⟨G⟩ := exists_brownianGTCanonicalArray (Measure.dirac x)
  exact ⟨(canonicalBrownianDysonTerminalReference_tube_law y G T).1,
    canonicalBrownianDysonTerminalReference_terminalMeasure y T⟩

/-- The ambient numerical terminal readout is the exact Dyson determinant
density with the strict-chamber Lebesgue restriction. -/
theorem canonicalBrownianDysonTerminalReference_terminalDensity {N : ℕ} (y : StrictY (N+1))
    (T : PositiveBrownianTime) :
    (canonicalBrownianDysonTerminalReference y T.val).map (canonicalBrownianDysonRawPath y T.val) =
      (volume.restrict (strictChamber (N+1))).withDensity
        (fun z => ENNReal.ofReal (gaussianDysonDensity T.val y.val z)) := by
  let w (z : Fin (N+1) → ℝ) := ENNReal.ofReal (gaussianDysonDensity T.val y.val z)
  have hm : Measurable w := by
    apply Measurable.ennreal_ofReal
    unfold gaussianDysonDensity determinantKernel
    exact (continuous_id.matrix_det.comp (by
      apply continuous_matrix
      intro i j
      have hg : Continuous (gaussianPDFReal (y.val i) T.val) := by
        unfold gaussianPDFReal
        fun_prop
      exact hg.comp (continuous_apply j))).measurable.mul
        continuous_vandermonde.measurable |>.div_const _
  rw [canonicalBrownianDysonTerminalReference_terminalMeasure,gaussianDyson_eq_withDensity]
  change ((chamberVolume (N+1)).withDensity (w ∘ Subtype.val)).map Subtype.val = _
  rw [map_withDensity_observable _ _ w measurable_subtype_coe hm,chamberVolume_map]

/-- The ambient terminal law retained by the open prefix tube. -/
def canonicalBrownianDysonTubeTerminalMeasure {N : ℕ} (y : StrictY (N+1)) (c r : ℝ)
    (T : ℝ≥0) : Measure (Fin (N+1) → ℝ) :=
  ((canonicalBrownianDysonTerminalReference y T).restrict
    (brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T)).map
      (canonicalBrownianDysonRawPath y T)

theorem canonicalBrownianDysonTubeTerminalMeasure_apply {N : ℕ} (y : StrictY (N+1)) (c r : ℝ)
    (T : ℝ≥0) {A : Set (Fin (N+1) → ℝ)} (hA : MeasurableSet A) :
    canonicalBrownianDysonTubeTerminalMeasure y c r T A =
      ∫⁻ ω in (canonicalBrownianDysonRawPath y T ⁻¹' A) ∩
        brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T,
        canonicalBrownianDysonTerminalWeight y T ω ∂PB (N+1) := by
  let X := canonicalBrownianDysonRawPath y
  let D := brownianDysonPrefixTube X c r T
  let P := PB (N+1)
  let w := canonicalBrownianDysonTerminalWeight y T
  have hX := canonicalBrownianDysonRawPath_measurable y T
  have hD : MeasurableSet D := measurableSet_canonicalBrownianDysonPrefixTube y c r T
  change ((P.withDensity w).restrict D).map (X T) A = _
  rw [Measure.map_apply hX hA,Measure.restrict_apply (hX hA),withDensity_apply _ ((hX hA).inter hD)]

theorem canonicalBrownianDysonTubeTerminalMeasure_univ {N : ℕ} (y : StrictY (N+1)) (c r : ℝ)
    (T : ℝ≥0) :
    canonicalBrownianDysonTubeTerminalMeasure y c r T univ =
      (canonicalBrownianDysonTerminalReference y T)
        (brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T) := by
  unfold canonicalBrownianDysonTubeTerminalMeasure
  rw [Measure.map_apply (canonicalBrownianDysonRawPath_measurable y T) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

/-- Every retained terminal state lies in the same numerical tube. -/
theorem canonicalBrownianDysonTubeTerminalMeasure_le_restrict {N : ℕ}
    (y : StrictY (N+1)) (c r : ℝ) (T : ℝ≥0) :
    canonicalBrownianDysonTubeTerminalMeasure y c r T ≤
      ((gaussianDyson (N+1) T y).map Subtype.val).restrict (Metric.ball (fun _ => c) r) := by
  let X := canonicalBrownianDysonRawPath y
  let D := brownianDysonPrefixTube X c r T
  let S := Metric.ball (fun _ : Fin (N+1) => c) r
  let Q := canonicalBrownianDysonTerminalReference y T
  have hX := canonicalBrownianDysonRawPath_measurable y T
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hsub : D ⊆ X T ⁻¹' S := fun _ hw => hw T le_rfl
  rw [← canonicalBrownianDysonTerminalReference_terminalMeasure y T,Measure.restrict_map hX hS]
  exact Measure.map_mono (Measure.restrict_mono hsub le_rfl) hX

/-- Discarding paths which leave the tube loses at most their omitted
probability, uniformly over measurable terminal events. -/
theorem canonicalBrownianDysonTubeTerminalMeasure_add_deficit {N : ℕ} (y : StrictY (N+1))
    (c r : ℝ) (T : ℝ≥0) {q : ℝ≥0∞}
    (hq : q ≤ canonicalBrownianDysonTubeTerminalMeasure y c r T univ)
    {A : Set (Fin (N+1) → ℝ)} (hA : MeasurableSet A) :
    ((gaussianDyson (N+1) T y).map Subtype.val) A ≤
      canonicalBrownianDysonTubeTerminalMeasure y c r T A + (1-q) := by
  let Q := canonicalBrownianDysonTerminalReference y T
  let X := canonicalBrownianDysonRawPath y T
  let D := brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T
  let : IsProbabilityMeasure Q := (canonicalBrownianDysonTerminalReference_properties y T).1
  have hD : MeasurableSet D := measurableSet_canonicalBrownianDysonPrefixTube y c r T
  have hX : Measurable X := canonicalBrownianDysonRawPath_measurable y T
  have hq' : q ≤ Q D := (canonicalBrownianDysonTubeTerminalMeasure_univ y c r T) ▸ hq
  have hComp : Q Dᶜ ≤ 1-q := by
    rw [measure_compl hD (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left hq' _
  have hSplit := congrArg (fun μ : Measure (ΩB (N+1)) => μ (X ⁻¹' A))
    (Measure.restrict_add_restrict_compl (μ := Q) hD)
  change (Q.restrict D + Q.restrict Dᶜ) (X ⁻¹' A) = Q (X ⁻¹' A) at hSplit
  rw [Measure.add_apply] at hSplit
  rw [← canonicalBrownianDysonTerminalReference_terminalMeasure y T]
  change Q.map X A ≤ ((Q.restrict D).map X) A + (1-q)
  rw [Measure.map_apply hX hA,Measure.map_apply hX hA,← hSplit]
  have hRest : (Q.restrict Dᶜ) (X ⁻¹' A) ≤ 1-q := by
    apply (measure_mono (subset_univ _)).trans
    rwa [Measure.restrict_apply_univ]
  gcongr

/-- Along one common short horizon, the retained terminal measure has mass
above the prescribed threshold and a uniform additive deficit bound. -/
theorem exists_canonicalBrownianDysonTubeTerminalMeasure_comparison (N : ℕ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞} (hq : q < 1) :
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ (y : StrictY (N+1)), (∀ i, |y.val i-c| ≤ δ) → ∀ t ≤ T,
        q < canonicalBrownianDysonTubeTerminalMeasure y c r t univ ∧
        ∀ A, MeasurableSet A → ((gaussianDyson (N+1) t y).map Subtype.val) A ≤
          canonicalBrownianDysonTubeTerminalMeasure y c r t A + (1-q) := by
  obtain ⟨δ,hδ,T,hT,hNear⟩ := exists_canonicalBrownianDysonTerminalReference_tube_probability_gt N c hr hq
  refine ⟨δ,hδ,T,hT,fun y hy t ht => ?_⟩
  have hMass : q < canonicalBrownianDysonTubeTerminalMeasure y c r t univ := by
    rw [canonicalBrownianDysonTubeTerminalMeasure_univ]
    exact hNear y hy t ht
  exact ⟨hMass,fun _ hA => canonicalBrownianDysonTubeTerminalMeasure_add_deficit y c r t hMass.le hA⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
