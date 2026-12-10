module

public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
public import InterlacingDiffusions.Kernel.KilledConditionalInitialWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The actual finite-horizon Doob measure with a random live start.
The denominator uses the observed initial state of each path. -/
def nnrealKilledRandomInitialDoobMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (fallback : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : Measure Ω :=
  P.withDensity ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator (fun ω =>
    ((η t)⁻¹ / h (liveCarrierPath fallback Z 0 ω)) * h (liveCarrierPath fallback Z t ω)))

/-- The random denominator is a time-zero reweighting of the original law. -/
theorem nnrealKilledRandomInitialDoobMeasure_eq_earlier_weight {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (fallback : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (h₀ : Measurable (liveCarrierPath fallback Z 0))
    (ht : Measurable (liveCarrierPath fallback Z t)) :
    nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η t =
      nnrealKilledDoobMeasure
        (P.withDensity (fun ω => h fallback / h (liveCarrierPath fallback Z 0 ω)))
        fallback Z τ h η t := by
  let g (ω : Ω) := h fallback / h (liveCarrierPath fallback Z 0 ω)
  let w (ω : Ω) := {ω | (t : WithTop ℝ≥0) < τ ω}.indicator
    (fun ω => ((η t)⁻¹ / h fallback) * h (liveCarrierPath fallback Z t ω)) ω
  have hg : Measurable g := measurable_const.div (hh.comp h₀)
  have hw : Measurable w := (measurable_const.mul (hh.comp ht)).indicator hτ
  change nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η t = (P.withDensity g).withDensity w
  rw [← withDensity_mul P hg hw]
  unfold nnrealKilledRandomInitialDoobMeasure
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro ω
  by_cases hω : ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω}
  · simp only [g,w,Pi.mul_apply,indicator_of_mem hω,div_eq_mul_inv]
    calc
      _ = ((η t)⁻¹ * (h (liveCarrierPath fallback Z 0 ω))⁻¹ *
          h (liveCarrierPath fallback Z t ω)) * (h fallback * (h fallback)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (hPosFin fallback).1.ne' (hPosFin fallback).2.ne,mul_one]
      _ = _ := by ring
  · simp only [w,Pi.mul_apply,indicator_of_notMem hω,mul_zero]

theorem nnrealKilledRandomInitialDoobMeasure_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (fallback : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) :
    nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η 0 = P := by
  unfold nnrealKilledRandomInitialDoobMeasure
  conv_rhs => rw [← withDensity_one (μ := P)]
  apply withDensity_congr_ae
  filter_upwards [hAlive] with ω hω
  have hmem : ω ∈ {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
    simpa only [mem_ofPred_eq,WithTop.coe_zero] using hω
  simp only [indicator_of_mem hmem,NNReal.coe_zero,hη₀,inv_one,one_div,Pi.one_apply,
    ENNReal.inv_mul_cancel (hPosFin (liveCarrierPath fallback Z 0 ω)).1.ne'
      (hPosFin (liveCarrierPath fallback Z 0 ω)).2.ne]

/-- For a process with any initial law and the actual killed transition,
the literal random-start Doob reweighting is a probability and has the
transformed finite-dimensional laws at every finite horizon. -/
theorem nnrealKilledRandomInitialDoobMeasure_finite_laws {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) [IsProbabilityMeasure P] (fallback : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath fallback Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) fallback Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) fallback Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) (T : ℝ≥0) :
    let Q (d : ℝ≥0) := hTransform (K d) (η d) h
    let H := hTransform_semigroup K η hh hPosFin hη hη₀ hηAdd hK₀ hKAdd heigen
    let μ := nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η T
    let Obs (t : ℝ≥0) := liveCarrierPath fallback Z (min t T : ℝ≥0)
    IsProbabilityMeasure μ ∧
      HasMarkovFiniteDimensionalLaws μ Obs (P.map (liveCarrierPath fallback Z 0))
        (MarkovTransitionFamily.ofStoppedSemigroup Q H.2.1 H.1 H.2.2 T) := by
  intro Q H μ Obs
  let g (ω : Ω) := h fallback / h (liveCarrierPath fallback Z 0 ω)
  let P₀ := P.withDensity g
  have hZ (u : ℝ≥0) : Measurable (liveCarrierPath fallback Z u) := (hAdapt u).mono (ℱ.le u) le_rfl
  have hg : Measurable[ℱ 0] g := measurable_const.div (hh.comp (hAdapt 0))
  have hWeight (u : ℝ≥0) :
      nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η u =
        nnrealKilledDoobMeasure P₀ fallback Z τ h η u :=
    nnrealKilledRandomInitialDoobMeasure_eq_earlier_weight P fallback Z τ h hh hPosFin η u (hτ u) (hZ 0) (hZ u)
  have hZero : nnrealKilledDoobMeasure P₀ fallback Z τ h η 0 = P := by
    rw [← hWeight 0]
    exact nnrealKilledRandomInitialDoobMeasure_zero P fallback Z τ h hPosFin η hη₀ hAlive
  have hTransition₀ (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P₀.restrict A) fallback Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) fallback Z τ s).bind (K (t-s)) :=
    nnrealKilledCarrierMeasure_eq_bind_under_earlier_weight P fallback Z τ s t ℱ hτ hZ (K (t-s))
      (hTransition s t hst) g (hg.mono (ℱ.mono (show (0 : ℝ≥0) ≤ s from bot_le)) le_rfl) A hA
  have hCons := nnrealKilledDoobMeasure_consistent P₀ fallback Z τ ℱ hτ hZ K h hh η hη hηAdd heigen hTransition₀
  have hTilt : μ = nnrealKilledDoobMeasure P₀ fallback Z τ h η T := hWeight T
  refine ⟨⟨?_⟩,?_⟩
  · rw [hTilt,hCons 0 T bot_le univ MeasurableSet.univ,hZero]
    exact measure_univ
  have hInitT : μ.map (Obs 0) = P.map (liveCarrierPath fallback Z 0) := by
    have he := map_restrict_nnrealKilledDoobMeasure_eq_same_horizon P₀ fallback Z τ ℱ h η hτ hAdapt hCons
      (s := 0) (t := 0) (T := T) le_rfl bot_le univ MeasurableSet.univ
    simp only [Measure.restrict_univ,NNReal.coe_zero] at he
    change μ.map (liveCarrierPath fallback Z (min 0 T : ℝ≥0)) = _
    rw [hTilt,min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le),NNReal.coe_zero,he,hZero,
      nnrealKilledCarrierMeasure,Real.toNNReal_zero,WithTop.coe_zero]
    have hRestr : P.restrict {ω | 0 < τ ω} = P :=
      Measure.restrict_eq_self_of_ae_mem (s := {ω | 0 < τ ω}) hAlive
    rw [hRestr]
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ _ ℱ Obs
    (fun u => (hAdapt (min u T)).mono (ℱ.mono (min_le_left _ _)) le_rfl) hInitT
  intro s t hst A hA
  by_cases hsT : s ≤ T
  · have hsmin : s ≤ min t T := le_min hst hsT
    have hStep := nnrealKilledDoobMeasure_conditional_transition P₀ fallback Z τ ℱ hτ hAdapt K hK₀
      h hh hPosFin η hη₀ hη hηAdd heigen hTransition₀ hsmin (min_le_right t T) A hA
    rw [hTilt]
    simpa only [Obs,MarkovTransitionFamily.ofStoppedSemigroup,min_eq_left hsT,Q] using hStep
  · have hsT' := le_of_not_ge hsT
    have hQ0 : Q 0 = Kernel.id := H.1
    simp only [Obs,MarkovTransitionFamily.ofStoppedSemigroup,min_eq_right hsT',
      min_eq_right (hsT'.trans hst),tsub_self,hQ0,Measure.id_comp]

end InterlacingDiffusions
