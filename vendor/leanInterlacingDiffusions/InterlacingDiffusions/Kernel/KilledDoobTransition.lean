module

public import InterlacingDiffusions.Kernel.KilledConditionalTransition
public import InterlacingDiffusions.Kernel.HTransform
public import InterlacingDiffusions.Kernel.IndependentTilt
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

theorem withDensity_bind_eq_bind_hTransform_of_positive
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (K : Kernel E E) [IsSFiniteKernel K]
    {h : E → ℝ≥0∞} (hh : Measurable h) (hposfin : ∀ x, 0 < h x ∧ h x < ∞)
    (η C : ℝ≥0∞) :
    ((μ.bind K).withDensity (fun y => (C*η⁻¹)*h y)) =
      (μ.withDensity (fun x => C*h x)).bind (hTransform K η h) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hC : Measurable (fun x => C*h x) := measurable_const.mul hh
  have hD : Measurable (fun y => (C*η⁻¹)*h y) := measurable_const.mul hh
  calc
    _ = ∫⁻ x, ∫⁻ y, (C*η⁻¹)*h y*g y ∂K x ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hD hg,Measure.lintegral_bind
        (Kernel.aemeasurable _) ((hD.mul hg).aemeasurable)]
      rfl
    _ = ∫⁻ x, (C*h x)*∫⁻ y, (η⁻¹*h y/h x)*g y ∂K x ∂μ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul _
        (show Measurable (fun y => (η⁻¹*h y/h x)*g y) from
          ((measurable_const.mul hh).div_const _).mul hg)]
      apply lintegral_congr
      intro y
      rw [div_eq_mul_inv]
      calc
        _ = ((C*η⁻¹)*h y*g y)*(h x*(h x)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (hposfin x).1.ne' (hposfin x).2.ne, mul_one]
        _ = _ := by ac_rfl
    _ = ∫⁻ x, ∫⁻ y, g y ∂(hTransform K η h) x ∂(μ.withDensity (fun x => C*h x)) := by
      have hInner : Measurable (fun x => ∫⁻ y, g y ∂(hTransform K η h) x) :=
        hg.lintegral_kernel
      rw [lintegral_withDensity_eq_lintegral_mul _ hC hInner]
      apply lintegral_congr
      intro x
      change _ = (C*h x) * ∫⁻ y, g y ∂(weightedKernel K η⁻¹ h h) x
      rw [lintegral_weightedKernel _ _ hh hh _ hg]
    _ = _ := (Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable).symm

/-- The same-horizon tilted measure is concentrated on the genuine
surviving configurations. Its killed row is the original row with the
terminal density. -/
theorem withDensity_nnrealKilledCarrierMeasure_at_horizon
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hZ : Measurable (liveCarrierPath z₀ Z t))
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    let V := {ω | (t : WithTop ℝ≥0) < τ ω}
    let w := V.indicator (g ∘ liveCarrierPath z₀ Z t)
    nnrealKilledCarrierMeasure (P.withDensity w) z₀ Z τ t =
      (nnrealKilledCarrierMeasure P z₀ Z τ t).withDensity g := by
  intro V w
  simp only [nnrealKilledCarrierMeasure,Real.toNNReal_coe]
  change (Measure.map (liveCarrierPath z₀ Z t) ((P.withDensity w).restrict V)) =
    (Measure.map (liveCarrierPath z₀ Z t) (P.restrict V)).withDensity g
  rw [restrict_withDensity hτ]
  have hw : w =ᵐ[P.restrict V] (g ∘ liveCarrierPath z₀ Z t) := by
    filter_upwards [ae_restrict_mem hτ] with ω hω
    exact indicator_of_mem hω _
  rw [withDensity_congr_ae hw]
  exact map_withDensity_observable _ _ _ hZ hg

/-- On a measurable event, the survival-gated path density integrates
to the same density against the restricted killed observation law. -/
theorem withDensity_killedTerminalWeight_apply
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hZ : Measurable (liveCarrierPath z₀ Z t))
    (g : S → ℝ≥0∞) (hg : Measurable g) (A : Set Ω) (hA : MeasurableSet A) :
    let V := {ω | (t : WithTop ℝ≥0) < τ ω}
    let w := V.indicator (g ∘ liveCarrierPath z₀ Z t)
    P.withDensity w A = ∫⁻ z, g z ∂nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t := by
  intro V w
  rw [withDensity_apply _ hA]
  unfold nnrealKilledCarrierMeasure
  rw [Real.toNNReal_coe,lintegral_map hg hZ]
  exact lintegral_indicator hτ (g ∘ liveCarrierPath z₀ Z t)

/-- The literal finite-horizon Doob measures agree on an earlier event
for which the checked killed transition identity is available. -/
theorem killedDoob_earlier_event_consistent
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (s t : ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u : ℝ≥0, Measurable (liveCarrierPath z₀ Z u))
    (h : S → ℝ≥0∞) (hh : Measurable h)
    (K : Kernel S S) (η C : ℝ≥0∞) (hη : 0 < η ∧ η < ∞)
    (heigen : ∀ z, ∫⁻ z', h z' ∂K z = η*h z)
    (A : Set Ω) (hA : MeasurableSet A)
    (hTransition : nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind K) :
    let W (u : ℝ≥0) (c : ℝ≥0∞) :=
      {ω | (u : WithTop ℝ≥0) < τ ω}.indicator
        (fun ω => c * h (liveCarrierPath z₀ Z u ω))
    P.withDensity (W t (C*η⁻¹)) A = P.withDensity (W s C) A := by
  intro W
  have hT := withDensity_killedTerminalWeight_apply P z₀ Z τ t (hτ _) (hZ t)
    (fun z => (C*η⁻¹)*h z) (measurable_const.mul hh) A hA
  have hS := withDensity_killedTerminalWeight_apply P z₀ Z τ s (hτ _) (hZ s)
    (fun z => C*h z) (measurable_const.mul hh) A hA
  have hT' : P.withDensity (W t (C*η⁻¹)) A =
      ∫⁻ z, (C*η⁻¹)*h z ∂nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t := hT
  have hS' : P.withDensity (W s C) A =
      ∫⁻ z, C*h z ∂nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s := hS
  have hd : Measurable (fun z => (C*η⁻¹)*h z) := measurable_const.mul hh
  rw [hT',hS',hTransition,Measure.lintegral_bind (Kernel.aemeasurable _) hd.aemeasurable]
  apply lintegral_congr
  intro z
  rw [lintegral_const_mul _ hh,heigen z,mul_assoc,
    ENNReal.inv_mul_cancel_left hη.1.ne' hη.2.ne]

/-- The Doob-weighted killed observations propagate by the actual
transformed block kernel on an earlier filtration event. -/
theorem killedDoob_earlier_event_transition
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (s t : ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u : ℝ≥0, Measurable (liveCarrierPath z₀ Z u))
    (h : S → ℝ≥0∞) (hh : Measurable h) (hposfin : ∀ z, 0 < h z ∧ h z < ∞)
    (K : Kernel S S) [IsSFiniteKernel K] (η C : ℝ≥0∞)
    (A : Set Ω) (hA : MeasurableSet A)
    (hTransition : nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind K) :
    let W (u : ℝ≥0) (c : ℝ≥0∞) :=
      {ω | (u : WithTop ℝ≥0) < τ ω}.indicator
        (fun ω => c * h (liveCarrierPath z₀ Z u ω))
    nnrealKilledCarrierMeasure ((P.withDensity (W t (C*η⁻¹))).restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure ((P.withDensity (W s C)).restrict A) z₀ Z τ s).bind
        (hTransform K η h) := by
  intro W
  have he (u : ℝ≥0) (d : ℝ≥0∞) :
      nnrealKilledCarrierMeasure ((P.withDensity (W u d)).restrict A) z₀ Z τ u =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ u).withDensity (fun z => d*h z) := by
    rw [restrict_withDensity hA]
    exact withDensity_nnrealKilledCarrierMeasure_at_horizon (P.restrict A) z₀ Z τ u
      (hτ u) (hZ u) (fun z => d*h z) (measurable_const.mul hh)
  rw [he,he,hTransition]
  exact withDensity_bind_eq_bind_hTransform_of_positive _ K hh hposfin η C

/-- Finite-horizon change of measure on the same sample space. The
weight vanishes at the exact original killing event. -/
def nnrealKilledDoobMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : Measure Ω :=
  P.withDensity ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator
    (fun ω => ((η t)⁻¹/h z₀)*h (liveCarrierPath z₀ Z t ω)))

theorem ae_survives_under_nnrealKilledDoobMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) :
    ∀ᵐ ω ∂nnrealKilledDoobMeasure P z₀ Z τ h η t, (t : WithTop ℝ≥0) < τ ω := by
  rw [ae_iff]
  change nnrealKilledDoobMeasure P z₀ Z τ h η t {ω | (t : WithTop ℝ≥0) < τ ω}ᶜ = 0
  unfold nnrealKilledDoobMeasure
  rw [withDensity_apply _ hτ.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hτ.compl] with ω hw
  exact indicator_of_notMem hw _

private theorem nnrealKilledDoobCoefficient_mul {A : Type*} (h : A → ℝ≥0∞) (x : A)
    (η : ℝ≥0 → ℝ≥0∞) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (η t)⁻¹/h x = (η s)⁻¹/h x * (η (t-s))⁻¹ := by
  have he : η t = η (t-s) * η s := by
    simpa only [add_tsub_cancel_of_le hst] using hηAdd s (t-s)
  rw [he,ENNReal.mul_inv (Or.inl (hη (t-s)).1.ne') (Or.inl (hη (t-s)).2.ne)]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Use the actual killed conditional transition law to obtain a
consistent family of Doob measures on the original filtration. -/
theorem nnrealKilledDoobMeasure_consistent {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u : ℝ≥0, Measurable (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S)
    (h : S → ℝ≥0∞) (hh : Measurable h) (η : ℝ≥0 → ℝ≥0∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledDoobMeasure P z₀ Z τ h η t A = nnrealKilledDoobMeasure P z₀ Z τ h η s A := by
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  have he := nnrealKilledDoobCoefficient_mul h z₀ η hη hηAdd s t hst.le
  unfold nnrealKilledDoobMeasure
  rw [he]
  exact killedDoob_earlier_event_consistent P z₀ Z τ s t (fun u => hτ u) hZ h hh (K (t-s))
    (η (t-s)) ((η s)⁻¹/h z₀) (hη (t-s)) (heigen (t-s)) A (ℱ.le s _ hA)
    (hTransition s t hst A hA)

theorem nnrealKilledCarrierMeasure_zero_eq_dirac {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) [IsProbabilityMeasure P] (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (hInit : ∀ᵐ ω ∂P, Z 0 ω = z₀.val) (hLife : ∀ᵐ ω ∂P, 0 < τ ω) :
    nnrealKilledCarrierMeasure P z₀ Z τ 0 = Measure.dirac z₀ := by
  have he : liveCarrierPath z₀ Z 0 =ᵐ[P] (fun _ => z₀) := by
    filter_upwards [hInit] with ω hω
    have hMem : Z 0 ω ∈ S := hω ▸ z₀.property
    apply Subtype.ext
    exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by simpa only [Real.toNNReal_zero] using hMem)).trans
      (by simpa only [Real.toNNReal_zero] using hω)
  unfold nnrealKilledCarrierMeasure
  have hRestr : P.restrict {ω | 0 < τ ω} = P :=
    Measure.restrict_eq_self_of_ae_mem (s := {ω | 0 < τ ω}) hLife
  rw [Real.toNNReal_zero,WithTop.coe_zero,hRestr,
    Measure.map_congr he,Measure.map_const,measure_univ,one_smul]

/-- Under the exact initial killed law and all-time lower eigenrelation,
the genuine finite-horizon Doob change is a probability. -/
theorem isProbabilityMeasure_nnrealKilledDoobMeasure {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u : ℝ≥0, Measurable (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S)
    (h : S → ℝ≥0∞) (hh : Measurable h) (η : ℝ≥0 → ℝ≥0∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hη₀ : η 0 = 1)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hStart : 0 < h z₀ ∧ h z₀ < ∞)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hInit : nnrealKilledCarrierMeasure P z₀ Z τ 0 = Measure.dirac z₀)
    (t : ℝ≥0) : IsProbabilityMeasure (nnrealKilledDoobMeasure P z₀ Z τ h η t) := by
  constructor
  rw [nnrealKilledDoobMeasure_consistent P z₀ Z τ ℱ hτ hZ K h hh η hη hηAdd heigen
    hTransition 0 t bot_le univ MeasurableSet.univ]
  have hz : nnrealKilledDoobMeasure P z₀ Z τ h η 0 univ =
      ∫⁻ y, ((η 0)⁻¹/h z₀)*h y
        ∂nnrealKilledCarrierMeasure (P.restrict univ) z₀ Z τ 0 :=
    withDensity_killedTerminalWeight_apply P z₀ Z τ 0 (hτ 0) (hZ 0) _
      (measurable_const.mul hh) univ MeasurableSet.univ
  have hw : Measurable (fun y => ((η 0)⁻¹/h z₀)*h y) := measurable_const.mul hh
  rw [hz,Measure.restrict_univ,hInit,lintegral_dirac' _ hw,hη₀,inv_one,one_div,
    ENNReal.inv_mul_cancel hStart.1.ne' hStart.2.ne]

/-- A later tilt gives the same law on every earlier observation after
restriction to an earlier event. -/
theorem map_restrict_nnrealKilledDoobMeasure_eq_same_horizon {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (hCons : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledDoobMeasure P z₀ Z τ h η t A = nnrealKilledDoobMeasure P z₀ Z τ h η s A)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    ((nnrealKilledDoobMeasure P z₀ Z τ h η T).restrict A).map (liveCarrierPath z₀ Z t) =
      nnrealKilledCarrierMeasure ((nnrealKilledDoobMeasure P z₀ Z τ h η t).restrict A) z₀ Z τ t := by
  let μt := (nnrealKilledDoobMeasure P z₀ Z τ h η t).restrict A
  have hAEt : ∀ᵐ ω ∂μt, ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ae_restrict_of_ae (ae_survives_under_nnrealKilledDoobMeasure P z₀ Z τ h η t (hτ t))
  have hRestr : μt.restrict {ω | (t : WithTop ℝ≥0) < τ ω} = μt :=
    Measure.restrict_eq_self_of_ae_mem hAEt
  unfold nnrealKilledCarrierMeasure
  simp only [Real.toNNReal_coe]
  change _ = (μt.restrict _).map _
  rw [hRestr]
  ext B hB
  have hObs : Measurable (liveCarrierPath z₀ Z t) := (hAdapt t).mono (ℱ.le t) le_rfl
  have hBt : MeasurableSet[ℱ t] (liveCarrierPath z₀ Z (t:ℝ) ⁻¹' B) := hAdapt t hB
  rw [Measure.map_apply hObs hB, Measure.map_apply hObs hB]
  unfold μt
  rw [Measure.restrict_apply (hObs hB),Measure.restrict_apply (hObs hB)]
  exact hCons t T htT _ (hBt.inter (ℱ.mono hst A hA))

/-- The Doob-transformed kernel transports the original path
observations at any two times up to the horizon of the tilt. -/
theorem nnrealKilledDoobMeasure_conditional_transition {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)] (hK₀ : K 0 = Kernel.id)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let μT := nnrealKilledDoobMeasure P z₀ Z τ h η T
    ((μT.restrict A).map (liveCarrierPath z₀ Z t)) =
      ((μT.restrict A).map (liveCarrierPath z₀ Z s)).bind
        (hTransform (K (t-s)) (η (t-s)) h) := by
  intro μT
  rcases hst.eq_or_lt with rfl | hst
  · simp only [tsub_self,hK₀,hη₀,hTransform_id hh hPosFin,Measure.id_comp]
  have hZ (u : ℝ≥0) : Measurable (liveCarrierPath z₀ Z u) := (hAdapt u).mono (ℱ.le u) le_rfl
  have hCons := nnrealKilledDoobMeasure_consistent P z₀ Z τ ℱ hτ hZ K h hh η hη hηAdd heigen hTransition
  have hT := map_restrict_nnrealKilledDoobMeasure_eq_same_horizon P z₀ Z τ ℱ h η hτ hAdapt hCons
    hst.le htT A hA
  have hS := map_restrict_nnrealKilledDoobMeasure_eq_same_horizon P z₀ Z τ ℱ h η hτ hAdapt hCons
    (le_refl s) (hst.le.trans htT) A hA
  rw [hT,hS]
  unfold nnrealKilledDoobMeasure
  rw [nnrealKilledDoobCoefficient_mul h z₀ η hη hηAdd s t hst.le]
  exact killedDoob_earlier_event_transition P z₀ Z τ s t hτ hZ h hh hPosFin
    (K (t-s)) (η (t-s)) ((η s)⁻¹/h z₀) A (ℱ.le s A hA) (hTransition s t hst A hA)

end InterlacingDiffusions
