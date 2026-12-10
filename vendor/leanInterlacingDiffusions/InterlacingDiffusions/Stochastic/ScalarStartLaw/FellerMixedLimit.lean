module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedCutoff
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! Compact mixed observations take the true closed cutoff values once
the reflecting physical endpoint is inaccessible. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section CDFConvergence

variable [IsFiniteMeasure P]

/-- CDF convergence remains valid for almost-everywhere measurable
observation versions. -/
theorem cdfMeasureReal_Iic_tendsto_of_aemeasurable
    {Y : ℕ → Ω → EReal} {X : Ω → EReal} (hY : ∀ n, AEMeasurable (Y n) P) (hX : Measurable X)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (v : EReal) (hv : Measure.map X P {v} = 0) :
    Tendsto (fun n => (Measure.map (Y n) P).real (Iic v)) atTop (𝓝 ((Measure.map X P).real (Iic v))) := by
  let Z (n : ℕ) := (hY n).mk (Y n)
  have hZ : ∀ n, Measurable (Z n) := fun n => (hY n).measurable_mk
  have hYZ := ae_all_iff.mpr (fun n => (hY n).ae_eq_mk)
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (X ω)) := by
    filter_upwards [h, hYZ] with ω hω he
    exact hω.congr he
  have he (n : ℕ) : Measure.map (Y n) P = Measure.map (Z n) P :=
    Measure.map_congr ((hY n).ae_eq_mk)
  simpa only [he] using cdfMeasureReal_tendsto_of_ae hZ hX hLim v hv

/-- The upper closed tail has the same convergence property. -/
theorem cdfMeasureReal_Ici_tendsto_of_aemeasurable
    {Y : ℕ → Ω → EReal} {X : Ω → EReal} (hY : ∀ n, AEMeasurable (Y n) P) (hX : Measurable X)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (v : EReal) (hv : Measure.map X P {v} = 0) :
    Tendsto (fun n => (Measure.map (Y n) P).real (Ici v)) atTop (𝓝 ((Measure.map X P).real (Ici v))) := by
  have hSwap (Z : Ω → EReal) (hZ : AEMeasurable Z P) :
      (Measure.map (-Z) P).real (Iic (-v)) = (Measure.map Z P).real (Ici v) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hZ.neg measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hZ measurableSet_Ici]
    apply congrArg ENNReal.toReal
    apply congrArg P
    ext ω
    exact EReal.neg_le_neg_iff
  have hAt : Measure.map (-X) P {-v} = 0 := by
    rw [Measure.map_apply hX.neg (measurableSet_singleton _),
      Measure.map_apply hX (measurableSet_singleton _)] at *
    rw [← hv]
    apply congrArg P
    ext ω
    change -X ω = -v ↔ X ω = v
    constructor
    · intro he
      simpa only [neg_neg] using congrArg (fun z : EReal => -z) he
    · exact congrArg (fun z : EReal => -z)
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun n => -(Y n ω)) atTop (𝓝 (-X ω)) := by
    filter_upwards [h] with ω hω
    exact hω.neg
  have hh := cdfMeasureReal_Iic_tendsto_of_aemeasurable
    (Y := fun n => -(Y n)) (fun n => (hY n).neg) hX.neg hLim (-v) hAt
  simpa only [hSwap X hX.aemeasurable, hSwap (Y _) (hY _)] using hh

end CDFConvergence

variable [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- One genuine cofinal stage has the same mixed observation as the
start-specific stopped observation on the event that there has been no
earlier contact or the contact is on the absorbing side. -/
theorem mixedPath_eq_actual_compactAbsorbedObservation
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {n : ℕ} (hn : startingStage E x ≤ n)
    {A C : ℝ} (hAl : A < E.lower n) (huC : E.upper n < C) (hSeg : Icc A C ⊆ I)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A
      (E.lower n) x.val (E.upper n) C c)
    (reflectLower : Bool) (t : ℝ≥0) (ht : t ≤ scalarInteriorHorizon n) :
    let K := F.interior x
    ∀ᵐ ω ∂P,
      (t ≤ K.clock n ω ∨ K.path (K.clock n ω) ω = if reflectLower then E.upper n else E.lower n) →
      G.mixedPath reflectLower t ω = K.compactAbsorbedObservation n t ω := by
  let K := F.interior x
  let U := K.prefix_data n
  have hLow : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).lower n =
      E.lower n := congrArg E.lower (max_eq_left hn)
  have hHigh : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).upper n =
      E.upper n := congrArg E.upper (max_eq_left hn)
  obtain ⟨V,hVU,hNoise⟩ : ∃ V : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun y => Real.sqrt (2 * a y)) b (E.lower n) (E.upper n) x.val (scalarInteriorHorizon n),
      V.path = U.path ∧ V.noise = U.noise := by
    generalize hd : E.lower n = ell at hLow
    generalize hu : E.upper n = up at hHigh
    rw [← hLow, ← hHigh]
    exact ⟨U,rfl,rfl⟩
  have hBound : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (K.noise_cap n : ℝ) := by
    rw [hNoise]
    exact K.noise_bound n
  have hClock (ω : Ω) : scalarInteriorExit V.path (E.lower n) (E.upper n)
      (scalarInteriorHorizon n) ω = K.clock n ω := by
    rw [hVU, ← hLow, ← hHigh]
    rfl
  have hx := stage_inside hn (mem_startingStage E x)
  have hAgree := G.mixedPath_eq_compactStopped_of_first_absorbing R hc hAl hx.1 hx.2 huC hSeg
    hnull (scalarInteriorHorizon_pos n) V (K.noise_cap n) hBound reflectLower
  filter_upwards [hAgree, K.path_prefix] with ω hAgree hPrefix hCase
  specialize hAgree t ht
  rw [hClock ω, hVU] at hAgree
  exact hAgree (hCase.imp id fun h => (hPrefix n (K.clock n ω) le_rfl).symm.trans h)

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
