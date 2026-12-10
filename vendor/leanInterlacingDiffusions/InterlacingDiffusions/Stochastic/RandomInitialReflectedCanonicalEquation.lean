module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalDrivers
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalGeometry
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedHorizonCarrier
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowEquation

/-! A coherent family of actual finite-horizon reflected couplings supplies
the original-coefficient SDER and actual regulators on the canonical
continuous all-time probability space. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E ι κ : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [Fintype κ] [LT κ]
  {Q : Measure C(ℝ≥0,E)} [IsProbabilityMeasure Q]
  (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
  (Z : ℝ≥0 → Ω → E) (W : (n : ℕ) → Ω → Segment E n)
  (hW : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t : Iic (n : ℝ≥0), W n ω t = Z t.val ω)
  (hLaw : ∀ (n : ℕ), IdentDistrib (W n) (restrict n) (P n) Q)
  {ℱ : Filtration ℝ≥0 mΩ} (hZ : StronglyAdapted ℱ Z)
  {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (w : InterlacingWallIndices ι κ)
  (pair : C(E,(ι → ℝ) × (κ → ℝ))) (lpush upush : C(E,ι → ℝ))
  {B : ι → ℝ≥0 → Ω → ℝ}
  (hB : ∀ (n : ℕ) i, IsBrownianReal (B i) (P n))
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ (n : ℕ) i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (P n))
  (H : ∀ n : ℕ, ReflectedCouplingHorizon (P n) (hB n) ℱ hBa (hind n)
    a b w (fun t ω => pair (Z t ω)) (n : ℝ≥0))

include W hW hLaw hZ R in
/-- The actual coefficient, driver, and individual Stieltjes contact
conditions on the canonical all-time law. The original drift is used
along the physical X path. -/
theorem canonical_reflected_equation_of_windows (i : ι) (driver : C(E,ℝ))
    (hDriver : ∀ t ω, driver (Z t ω) = B i t ω)
    (hPush : ∀ (n : ℕ) t ω,
      lpush (Z t ω) i = (H n).lowerPush t ω i ∧ upush (Z t ω) i = (H n).upperPush t ω i)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0), (pair (Z t ω)).1 i ∈ I) :
    let X (t : ℝ≥0) (f : C(ℝ≥0,E)) := (pair (f t)).1 i
    let K (t : ℝ≥0) (f : C(ℝ≥0,E)) := interiorCoefficient I (fun r => Real.sqrt (2*a r)) (X t f)
    let D (t : ℝ≥0) (f : C(ℝ≥0,E)) := driver (f t)
    let L : C(E,ℝ) := ⟨fun e => lpush e i,(continuous_apply i).comp lpush.continuous⟩
    let U : C(E,ℝ) := ⟨fun e => upush e i,(continuous_apply i).comp upush.continuous⟩
    ∃ (hD : IsBrownianReal D Q)
      (hindD : ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun f => D t f-D s f) inferInstance)
        (canonicalFiltration (E := E) s) Q)
      (hKa : StronglyAdapted (canonicalFiltration (E := E)) K)
      (hKc : ∀ᵐ f ∂Q, Continuous (fun t => K t f)),
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, X t f ∈ I ∧ K t f = Real.sqrt (2*a (X t f))) ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
        (L (f t)-U (f t)) =
          continuousLocalIto hD canonicalFiltration (canonicalFiltration_adapted driver)
            hindD K hKa hKc t f) ∧
      (∀ᵐ f ∂Q, Monotone (fun t => L (f t)) ∧ L (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L f).measure,
          ∃ k, w.lower i = some k ∧ X t f = (pair (f t)).2 k) ∧
      (∀ᵐ f ∂Q, Monotone (fun t => U (f t)) ∧ U (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U f).measure,
          ∃ k, w.upper i = some k ∧ X t f = (pair (f t)).2 k) := by
  intro X K D L U
  let xp : C(E,ℝ) := ⟨fun z => (pair z).1 i,
    ((continuous_apply i).comp continuous_fst).comp pair.continuous⟩
  let S (t : ℝ≥0) (ω : Ω) := pair (Z t ω)
  let V : ℝ → ℝ := interiorCoefficient I (fun r => Real.sqrt (2*a r))
  let bI : ℝ → ℝ := interiorCoefficient I b
  have hSA : StronglyAdapted ℱ S := fun t => pair.continuous.comp_stronglyMeasurable (hZ t)
  have hV0 : ContinuousOn (fun r => Real.sqrt (2*a r)) I :=
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  have hVm := measurable_interiorCoefficient R.isOpen.measurableSet hV0
  have hbm := measurable_interiorCoefficient R.isOpen.measurableSet R.drift
  have hD : IsBrownianReal D Q :=
    isBrownianReal_coordinate_of_windows P Z W hW hLaw driver (fun n => by
      have he : (fun t ω => driver (Z t ω)) = B i := funext fun t => funext (hDriver t)
      rw [he]
      exact hB n i)
  have hindD : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun f => D t f-D s f) inferInstance) (canonicalFiltration (E := E) s) Q :=
    coordinate_increment_indep_canonicalFiltration_of_windows P Z W hW hLaw driver ℱ hZ
      (fun n s t hst => by simpa only [hDriver] using hind n i s t hst)
  have hXQa : StronglyAdapted (canonicalFiltration (E := E)) X := canonicalFiltration_adapted xp
  have hKa : StronglyAdapted (canonicalFiltration (E := E)) K :=
    fun t => (hVm.comp (hXQa t).measurable).stronglyMeasurable
  have hXI := ae_all_time_in_open_of_windows P Z W hW hLaw xp R.isOpen hX
  have hKc : ∀ᵐ f ∂Q, Continuous (fun t => K t f) := by
    filter_upwards [hXI] with f h
    exact (continuousOn_interiorCoefficient hV0).comp_continuous
      (xp.continuous.comp f.continuous) h
  have hbC : ∀ᵐ f ∂Q, Continuous (fun t => bI (X t f)) := by
    filter_upwards [hXI] with f h
    exact (continuousOn_interiorCoefficient R.drift).comp_continuous
      (xp.continuous.comp f.continuous) h
  refine ⟨hD,hindD,hKa,hKc,hXI.mono (fun _ hf t => ⟨hf t,interiorCoefficient_eq_of_mem _ (hf t)⟩),?_,?_,?_⟩
  · have hEq (n : ℕ) : ∀ᵐ f ∂Q, ∀ t ≤ (n : ℝ≥0),
        X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), bI (X r.toNNReal f)) -
        (L (f t)-U (f t)) =
          continuousLocalIto hD canonicalFiltration (canonicalFiltration_adapted driver)
            hindD K hKa hKc t f := by
      have hXC : ∀ᵐ ω ∂P n, ContinuousOn (fun t => (S t ω).1 i) (Iic (n : ℝ≥0)) := by
        filter_upwards [hW n] with ω hw
        apply continuousOn_iff_continuous_domRestrict.mpr
        convert xp.continuous.comp (W n ω).continuous using 1
        funext t
        exact (congrArg xp (hw t)).symm
      have hnoiseC := ReflectedCouplingHorizon.observedNoise_continuous (Z := S)
        (T := (n : ℝ≥0)) R i hXC (hX n)
      have hnoiseA := ReflectedCouplingHorizon.observedNoise_adapted (Z := S)
        (T := (n : ℝ≥0)) R hSA i
      have hObs := (H n).observed_equation R hSA i hXC (hX n)
      have hP : ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0),
          windowCoordinate xp n t (W n ω) = (S t ω).1 i ∧
          windowCoordinate driver n t (W n ω) = B i t ω ∧
          windowCoordinate L n t (W n ω) = (H n).lowerPush t ω i ∧
          windowCoordinate U n t (W n ω) = (H n).upperPush t ω i ∧
          ReflectedCouplingHorizon.observedNoise (Z := S) (T := (n : ℝ≥0)) (a := a) I i t ω =
            V ((S t ω).1 i) := by
        filter_upwards [hW n] with ω hw t ht
        refine ⟨?_,?_,?_,?_,?_⟩
        · rw [windowCoordinate_of_le _ ht,hw ⟨t,ht⟩]
          rfl
        · rw [windowCoordinate_of_le _ ht,hw ⟨t,ht⟩,hDriver]
        · rw [windowCoordinate_of_le _ ht,hw ⟨t,ht⟩]
          exact (hPush n t ω).1
        · rw [windowCoordinate_of_le _ ht,hw ⟨t,ht⟩]
          exact (hPush n t ω).2
        · simp only [ReflectedCouplingHorizon.observedNoise,min_eq_left ht,V]
      exact ae_reflected_equation_of_window_identDistrib (W n) id xp driver L U hVm hbm
        (hLaw n) (hB n i) hD ℱ canonicalFiltration (hBa i) (canonicalFiltration_adapted driver)
        (hind n i) hindD hnoiseA hnoiseC hXQa hKc hbC hP (hObs.mono (fun _ h t ht => (h t ht).2))
    filter_upwards [ae_all_iff.mpr hEq,hXI] with f hf hi t
    have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), bI (X r.toNNReal f)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f) := by
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ => interiorCoefficient_eq_of_mem b (hi r.toNNReal)
    exact hDrift ▸ (hf ⌈t⌉₊ t (Nat.le_ceil t))
  · let gap : C(E,ℝ) := ⟨fun e => w.lowerContactGap i (pair e),
      (w.continuous_lowerContactGap i).comp pair.continuous⟩
    have hSource (n : ℕ) : ∀ᵐ ω ∂P n, L (Z 0 ω) = 0 ∧
        MonotoneOn (fun t => L (Z t ω)) (Iic (n : ℝ≥0)) ∧
        ∀ s t, s ≤ t → t ≤ (n : ℝ≥0) → (∀ r ∈ Icc s t, gap (Z r ω) ≠ 0) →
          L (Z s ω) = L (Z t ω) := by
      filter_upwards [(H n).ae_regulator_geometry i] with ω h
      refine ⟨(hPush n 0 ω).1.trans h.1,?_,?_⟩
      · intro s hs t ht hst
        exact (hPush n s ω).1.le.trans ((h.2.2.1 hs ht hst).trans (hPush n t ω).1.symm.le)
      · intro s t hst ht hNo
        exact ((hPush n s ω).1.trans (h.2.2.2.2.1 s t hst ht hNo)).trans (hPush n t ω).1.symm
    have hp := ae_regulator_support_of_windows P Z W hW hLaw L gap hSource
    filter_upwards [hp] with f hf
    refine ⟨hf.1,hf.2.1,hf.2.2.mono fun t ht => ?_⟩
    change w.lowerContactGap i (pair (f t)) = 0 at ht
    cases h : w.lower i with
    | none => simp [InterlacingWallIndices.lowerContactGap,h] at ht
    | some k =>
        exact ⟨k,rfl,sub_eq_zero.mp (by simpa only [InterlacingWallIndices.lowerContactGap,h] using ht)⟩
  · let gap : C(E,ℝ) := ⟨fun e => w.upperContactGap i (pair e),
      (w.continuous_upperContactGap i).comp pair.continuous⟩
    have hSource (n : ℕ) : ∀ᵐ ω ∂P n, U (Z 0 ω) = 0 ∧
        MonotoneOn (fun t => U (Z t ω)) (Iic (n : ℝ≥0)) ∧
        ∀ s t, s ≤ t → t ≤ (n : ℝ≥0) → (∀ r ∈ Icc s t, gap (Z r ω) ≠ 0) →
          U (Z s ω) = U (Z t ω) := by
      filter_upwards [(H n).ae_regulator_geometry i] with ω h
      refine ⟨(hPush n 0 ω).2.trans h.2.1,?_,?_⟩
      · intro s hs t ht hst
        exact (hPush n s ω).2.le.trans ((h.2.2.2.1 hs ht hst).trans (hPush n t ω).2.symm.le)
      · intro s t hst ht hNo
        exact ((hPush n s ω).2.trans (h.2.2.2.2.2 s t hst ht hNo)).trans (hPush n t ω).2.symm
    have hp := ae_regulator_support_of_windows P Z W hW hLaw U gap hSource
    filter_upwards [hp] with f hf
    refine ⟨hf.1,hf.2.1,hf.2.2.mono fun t ht => ?_⟩
    change w.upperContactGap i (pair (f t)) = 0 at ht
    cases h : w.upper i with
    | none => simp [InterlacingWallIndices.upperContactGap,h] at ht
    | some k =>
        exact ⟨k,rfl,(sub_eq_zero.mp (by simpa only [InterlacingWallIndices.upperContactGap,h] using ht)).symm⟩

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
