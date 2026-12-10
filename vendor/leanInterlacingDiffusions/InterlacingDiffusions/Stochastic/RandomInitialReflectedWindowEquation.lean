module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedItoLawTransport
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod

/-! The upper SDER is a measurable assertion of the continuous window
law of the position, Brownian driver, and two individual regulators. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private instance windowTimeCompact (T : ℝ≥0) : CompactSpace (Iic T) := by
  rw [← isCompact_iff_compactSpace]
  simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥ : ℝ≥0) T))

/-- Evaluate a continuous segment at the designated time, keeping the last
value after its window. -/
def windowCoordinate {E : Type*} [TopologicalSpace E]
    (p : C(E,ℝ)) (T t : ℝ≥0) (z : C(Iic T,E)) : ℝ :=
  p (z ⟨min t T,min_le_right _ _⟩)

theorem windowCoordinate_of_le {E : Type*} [TopologicalSpace E]
    (p : C(E,ℝ)) {T t : ℝ≥0} (ht : t ≤ T) (z : C(Iic T,E)) :
    windowCoordinate p T t z = p (z ⟨t,ht⟩) := by
  simp only [windowCoordinate,min_eq_left ht]

theorem continuous_windowCoordinate {E : Type*} [TopologicalSpace E]
    (p : C(E,ℝ)) (T : ℝ≥0) :
    Continuous (fun q : C(Iic T,E) × ℝ≥0 => windowCoordinate p T q.2 q.1) := by
  let f (q : C(Iic T,E) × ℝ≥0) : C(Iic T,E) × Iic T :=
    (q.1,⟨min q.2 T,min_le_right _ _⟩)
  have hf : Continuous f := continuous_fst.prodMk ((continuous_snd.min continuous_const).subtype_mk _)
  exact p.continuous.comp (continuous_eval.comp hf)

theorem measurable_windowCoordinate {E : Type*} [TopologicalSpace E]
    (p : C(E,ℝ)) (T t : ℝ≥0) : Measurable (windowCoordinate p T t) :=
  ((continuous_windowCoordinate p T).comp (continuous_id.prodMk continuous_const)).measurable

/-- The complete finite-variation part of one scalar reflected equation,
read solely from the continuous path and two regulator observations. -/
def reflectedWindowResidual {E : Type*} [TopologicalSpace E]
    (xp lp up : C(E,ℝ)) (b : ℝ → ℝ) (T t : ℝ≥0) (z : C(Iic T,E)) : ℝ :=
  windowCoordinate xp T t z - windowCoordinate xp T 0 z -
    (∫ r in Ioc (0 : ℝ) (t : ℝ), b (windowCoordinate xp T r.toNNReal z)) -
    (windowCoordinate lp T t z - windowCoordinate up T t z)

theorem measurable_reflectedWindowResidual {E : Type*} [TopologicalSpace E]
    (xp lp up : C(E,ℝ)) {b : ℝ → ℝ} (hb : Measurable b) (T t : ℝ≥0) :
    Measurable (reflectedWindowResidual xp lp up b T t) := by
  have hcont : Continuous (fun q : C(Iic T,E) × ℝ => windowCoordinate xp T q.2.toNNReal q.1) :=
    (continuous_windowCoordinate xp T).comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hi : Measurable (fun z : C(Iic T,E) =>
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (windowCoordinate xp T r.toNNReal z)) :=
    ((hb.comp hcont.measurable).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))).measurable
  exact (((measurable_windowCoordinate xp T t).sub (measurable_windowCoordinate xp T 0)).sub hi).sub
    ((measurable_windowCoordinate lp T t).sub (measurable_windowCoordinate up T t))

/-- Extend an all-fixed-times AE equality to one event on a closed
continuous observation horizon. -/
theorem ae_eq_at_all_continuousOn_horizon
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [T2Space E]
    {P : Measure Ω} (T : ℝ≥0) {f g : ℝ≥0 → Ω → E}
    (hf : ∀ᵐ ω ∂P, ContinuousOn (fun t => f t ω) (Iic T))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun t => g t ω) (Iic T))
    (h : ∀ t ≤ T, f t =ᵐ[P] g t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f t ω = g t ω := by
  haveI : Nonempty (Iic T) := ⟨⟨0,mem_Iic.mpr zero_le⟩⟩
  let s := TopologicalSpace.denseSeq (Iic T)
  have hs : DenseRange s := TopologicalSpace.denseRange_denseSeq _
  have hd (j : ℕ) := h (s j).val (s j).property
  filter_upwards [hf,hg,ae_all_iff.mpr hd] with ω hfc hgc he t ht
  have ha : Continuous (fun x : Iic T => f x.val ω) :=
    continuousOn_iff_continuous_domRestrict.mp hfc
  have hb : Continuous (fun x : Iic T => g x.val ω) :=
    continuousOn_iff_continuous_domRestrict.mp hgc
  exact congrFun (hs.equalizer ha hb (funext he)) ⟨t,ht⟩

/-- The canonical coordinate SDER is transported through the equality of
continuous window laws, with its actual Brownian driver and two actual
regulator paths. Both Brownian proofs refer to the respective filtrations. -/
theorem ae_reflected_equation_of_window_identDistrib
    {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [TopologicalSpace E] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {BP XP LP UP KP : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (zP : Ω → C(Iic T,E)) (zQ : Ω' → C(ℝ≥0,E))
    (xp bp lp up : C(E,ℝ)) {σ b : ℝ → ℝ} (hσ : Measurable σ) (hb : Measurable b)
    (hZ : IdentDistrib zP (fun ω => (zQ ω).restrict (Iic T)) P Q)
    (hBP : IsBrownianReal BP P)
    (hBQ : IsBrownianReal (fun t ω => bp (zQ ω t)) Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBPa : StronglyAdapted ℱ BP)
    (hBQa : StronglyAdapted 𝒢 (fun t ω => bp (zQ ω t)))
    (hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => BP t ω-BP s ω) inferInstance) (ℱ s) P)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => bp (zQ ω t)-bp (zQ ω s)) inferInstance) (𝒢 s) Q)
    (hKPa : StronglyAdapted ℱ KP)
    (hKPc : ∀ᵐ ω ∂P, Continuous (fun t => KP t ω))
    (hXQa : StronglyAdapted 𝒢 (fun t ω => xp (zQ ω t)))
    (hKQc : ∀ᵐ ω ∂Q, Continuous (fun t => σ (xp (zQ ω t))))
    (hD : ∀ᵐ ω ∂Q, Continuous (fun t => b (xp (zQ ω t))))
    (hP : ∀ᵐ ω ∂P, ∀ t ≤ T,
      windowCoordinate xp T t (zP ω) = XP t ω ∧
      windowCoordinate bp T t (zP ω) = BP t ω ∧
      windowCoordinate lp T t (zP ω) = LP t ω ∧
      windowCoordinate up T t (zP ω) = UP t ω ∧ KP t ω = σ (XP t ω))
    (hEq : ∀ᵐ ω ∂P, ∀ t ≤ T, XP t ω - XP 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (XP r.toNNReal ω)) - (LP t ω - UP t ω) =
        continuousLocalIto hBP ℱ hBPa hindP KP hKPa hKPc t ω) :
    let KQ (t : ℝ≥0) (ω : Ω') := σ (xp (zQ ω t))
    let hKQa : StronglyAdapted 𝒢 KQ := fun t =>
      (hσ.comp (hXQa t).measurable).stronglyMeasurable
    ∀ᵐ ω ∂Q, ∀ t ≤ T, xp (zQ ω t) - xp (zQ ω 0) -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (xp (zQ ω r.toNNReal))) -
      (lp (zQ ω t) - up (zQ ω t)) =
        continuousLocalIto hBQ 𝒢 hBQa hindQ KQ hKQa hKQc t ω := by
  intro KQ hKQa
  let BQ (t : ℝ≥0) (ω : Ω') := bp (zQ ω t)
  let winQ (ω : Ω') := (zQ ω).restrict (Iic T)
  let driftQ (t : ℝ≥0) (ω : Ω') := b (xp (zQ ω t))
  let stored (t : ℝ≥0) (ω : Ω') := xp (zQ ω t) - xp (zQ ω 0) -
    (∫ r in Ioc (0 : ℝ) (t : ℝ), driftQ r.toNNReal ω) -
    (lp (zQ ω t) - up (zQ ω t))
  let IQ := continuousLocalIto hBQ 𝒢 hBQa hindQ KQ hKQa hKQc
  have hWinQ (ω) (t : ℝ≥0) (ht : t ≤ T) (p : C(E,ℝ)) :
      windowCoordinate p T t (winQ ω) = p (zQ ω t) := by
    rw [windowCoordinate_of_le p ht]
    rfl
  have hAt (t : ℝ≥0) (ht : t ≤ T) : stored t =ᵐ[Q] IQ t := by
    let d := reflectedWindowResidual xp lp up b T t
    have hObsP : ∀ᵐ ω ∂P, ∀ s ≤ t, windowCoordinate bp T s (zP ω) = BP s ω ∧
        σ (windowCoordinate xp T s (zP ω)) = KP s ω := by
      filter_upwards [hP] with ω he s hs
      have h := he s (hs.trans ht)
      exact ⟨h.2.1,(congrArg σ h.1).trans h.2.2.2.2.symm⟩
    have hObsQ : ∀ᵐ ω ∂Q, ∀ s ≤ t, windowCoordinate bp T s (winQ ω) = BQ s ω ∧
        σ (windowCoordinate xp T s (winQ ω)) = KQ s ω :=
      Eventually.of_forall fun ω s hs => ⟨hWinQ ω s (hs.trans ht) bp,
        congrArg σ (hWinQ ω s (hs.trans ht) xp)⟩
    have hResP : (d ∘ zP) =ᵐ[P] continuousLocalIto hBP ℱ hBPa hindP KP hKPa hKPc t := by
      filter_upwards [hP,hEq] with ω h he
      have hdI : (∫ r in Ioc (0 : ℝ) (t : ℝ), b (windowCoordinate xp T r.toNNReal (zP ω))) =
          ∫ r in Ioc (0 : ℝ) (t : ℝ), b (XP r.toNNReal ω) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        exact congrArg b (h _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)).1
      have ht' := h t ht
      simpa only [Function.comp_apply,d,reflectedWindowResidual,ht'.1,(h 0 bot_le).1,
        hdI,ht'.2.2.1,ht'.2.2.2.1] using he t ht
    have hr := continuousLocalIto_eq_of_window_identDistrib hBP hBQ ℱ 𝒢 hBPa hBQa
      hindP hindQ hKPa hKQa hKPc hKQc zP winQ hZ (windowCoordinate bp T)
      (fun s ω => σ (windowCoordinate xp T s ω)) (measurable_windowCoordinate bp T)
      (fun s => hσ.comp (measurable_windowCoordinate xp T s)) t d
      (measurable_reflectedWindowResidual xp lp up hb T t) hObsP hObsQ hResP
    filter_upwards [hr] with ω he
    have hdI : (∫ r in Ioc (0 : ℝ) (t : ℝ), b (windowCoordinate xp T r.toNNReal (winQ ω))) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), driftQ r.toNNReal ω := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact congrArg b (hWinQ ω _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht) xp)
    simpa only [Function.comp_apply,d,reflectedWindowResidual,hWinQ ω t ht,
      hWinQ ω 0 bot_le,hdI,stored,IQ] using he
  have hSc : ∀ᵐ ω ∂Q, ContinuousOn (fun t => stored t ω) (Iic T) := by
    filter_upwards [(adaptedTimePrimitive_spec Q driftQ hD).1,
      (adaptedTimePrimitive_spec Q driftQ hD).2] with ω hA hAc
    have he : (fun t => stored t ω) = fun t => xp (zQ ω t) - xp (zQ ω 0) -
        adaptedTimePrimitive driftQ t ω - (lp (zQ ω t) - up (zQ ω t)) :=
      funext fun t => by simp only [stored,hA]
    rw [he]
    exact ((((xp.continuous.comp (zQ ω).continuous).sub continuous_const).sub hAc).sub
      ((lp.continuous.comp (zQ ω).continuous).sub (up.continuous.comp (zQ ω).continuous))).continuousOn
  have hIc : ∀ᵐ ω ∂Q, ContinuousOn (fun t => IQ t ω) (Iic T) :=
    ((continuousLocalIto_spec hBQ 𝒢 hBQa hindQ KQ hKQa hKQc).2.1).mono
      fun _ h => h.continuousOn
  exact ae_eq_at_all_continuousOn_horizon T hSc hIc hAt

end InterlacingDiffusions.Stochastic
