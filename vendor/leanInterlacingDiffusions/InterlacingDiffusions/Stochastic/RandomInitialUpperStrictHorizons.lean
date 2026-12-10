module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictReference
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! Identify simultaneous strict support through each Doob horizon by
comparison with the autonomous collision-killed upper diffusion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ Ω A : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace A] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
  (D : Fin (n+1) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

set_option quotPrecheck false
local notation "Ξ" => InitialProductSpace μ P
local notation "S" => interiorStrictChamber I (n+1)

include hD hDm hDi in
/-- On every finite horizon, the physical upper path is strict
simultaneously, provided it has the checked upper Doob natural Markov law.
The comparison process is constructed with the same literal elapsed
kernel using the autonomous collision-killed reference. -/
theorem ae_upperStrict_of_actualFellerKMDoob_horizon
    (x : S) (H : S → ℝ≥0∞) (hh : Measurable H) (hH : ∀ x, 0 < H x ∧ H x < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t x, ∫⁻ x', H x' ∂actualFellerKMKernel F₀ R hNull hc hk t x = η t * H x)
    (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (T : ℝ≥0) (X : ℝ≥0 → Ξ → Fin (n+1) → ℝ)
    (hXm : ∀ t ≤ T, Measurable (X t))
    (Xobs : ℝ≥0 → Ξ → S) (hXobs : ∀ t, StronglyMeasurable (Xobs t))
    (M : MarkovTransitionFamily S)
    (hM : ∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (min t T-min s T)
      (η (min t T-min s T)) H)
    (hMarkov : HasNaturalMarkovProperty Q Xobs hXobs M)
    (h0 : Q.map (Xobs 0) = Measure.dirac x)
    (hReal : ∀ t ≤ T, X t =ᵐ[Q] (fun ω => (Xobs t ω).val))
    (hXC : ∀ᵐ ω ∂Q, Continuous (fun t : Iic T => X t ω)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T, X t ω ∈ S := by
  let P' := (Measure.prod μ P).completion
  let _ : IsProbabilityMeasure P' := completion_probability (Measure.prod μ P)
  let _ : P'.IsComplete := inferInstanceAs (Measure.prod μ P).completion.IsComplete
  let B (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
  let ℱ := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
  obtain ⟨hB,hBa,hInd,_,_⟩ := initialProductComplete_driverVector_contract μ P D hD hDm hDi
  have hNull' (N : Set Ξ) (hN : P' N=0) : MeasurableSet[ℱ 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  obtain ⟨Q',Yobs,M',hY,hQ',h0',hM',hMarkov',hYC⟩ := exists_fellerKMDoob_strictReference
    F₀ R hNull hc hk P' B hB ℱ hBa hInd hNull' (initialProductComplete_iIndepFun_paths μ P D hDm hDi)
    (initialProductComplete_driverVector_increment_indep μ P D hD hDm hDi)
    x H hh hH η hη₀ hη hηAdd hEigen T
  let _ : IsProbabilityMeasure Q' := hQ'
  have hSame : M' = M := by
    have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
    cases M'
    cases M
    cases he
    rfl
  exact ae_phys_mem_open_of_common_natural_markov (isOpen_interiorStrictChamber R.isOpen (n+1))
    Q Q' Xobs Yobs hXobs hY M hMarkov (hSame ▸ hMarkov') (h0.trans h0'.symm) T X hXm hReal hXC
    (hYC.mono fun _ hc => hc.comp continuous_subtype_val)

open ContinuousPathHorizon

include hD hDm hDi in
/-- Strict ordering holds for the physical upper path at all times on the
one canonical law. Each compact segment is compared with the autonomous
reference with exactly the same Doob transitions and strict initial law. -/
theorem ae_canonical_upperStrict_of_actualFellerKMDoob_horizons
    {V : Type*} [MetricSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (x : S) (H : S → ℝ≥0∞) (hh : Measurable H) (hH : ∀ x, 0 < H x ∧ H x < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t x, ∫⁻ x', H x' ∂actualFellerKMKernel F₀ R hNull hc hk t x = η t * H x)
    (ν : Measure C(ℝ≥0,V)) (Q : ℕ → Measure Ξ) [∀ m, IsProbabilityMeasure (Q m)]
    (F : ∀ m, Ξ → Segment V m) (hF : ∀ m, Measurable (F m))
    (hLaw : ∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m))
    (W : ℝ≥0 → Ξ → V)
    (hEq : ∀ m : ℕ, ∀ᵐ ω ∂Q m, ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω)
    (raw : C(V,Fin (n+1) → ℝ)) (Xobs : ℕ → ℝ≥0 → Ξ → S)
    (hPhysical : ∀ (m : ℕ) t, ∀ ht : t ≤ (m : ℝ≥0),
      ∀ᵐ ω ∂Q m, (Xobs m t ω).val = raw (F m ω ⟨t,ht⟩))
    (h0 : ∀ m, (Q m).map (Xobs m 0) = Measure.dirac x)
    (hMarkov : ∀ m : ℕ,
      ∃ (M : MarkovTransitionFamily S) (hX : ∀ t, StronglyMeasurable (Xobs m t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk
          (min t (m:ℝ≥0)-min s (m:ℝ≥0)) (η (min t (m:ℝ≥0)-min s (m:ℝ≥0))) H) ∧
        HasNaturalMarkovProperty (Q m) (Xobs m) hX M) :
    ∀ᵐ f ∂ν, ∀ t : ℝ≥0, raw (f t) ∈ S := by
  have hDist (m : ℕ) : IdentDistrib (F m) (ContinuousPathHorizon.restrict m) (Q m) ν :=
    ⟨(hF m).aemeasurable,(measurable_restrict m).aemeasurable,(hLaw m).symm⟩
  apply ae_all_time_mem_locallyClosed_of_windows Q W F hEq hDist
    ((isOpen_interiorStrictChamber R.isOpen (n+1)).preimage raw.continuous).isLocallyClosed
  intro m
  let T : ℝ≥0 := m
  let X (t : ℝ≥0) (ω : Ξ) := raw (F m ω ⟨min t T,min_le_right _ _⟩)
  have hXm (t : ℝ≥0) : Measurable (X t) := raw.continuous.measurable.comp
    ((ContinuousMap.measurable_eval (⟨min t T,min_le_right _ _⟩ : Iic T)).comp (hF m))
  have hEval (t : ℝ≥0) (ht : t ≤ T) (ω : Ξ) : X t ω = raw (F m ω ⟨t,ht⟩) :=
    congrArg (fun u : Iic T => raw (F m ω u)) (Subtype.ext (min_eq_left ht))
  have hR (t : ℝ≥0) (ht : t ≤ T) : X t =ᵐ[Q m] fun ω => (Xobs m t ω).val := by
    filter_upwards [hPhysical m t ht] with ω he
    exact (hEval t ht ω).trans he.symm
  have hXC : ∀ᵐ ω ∂Q m, Continuous (fun t : Iic T => X t ω) := by
    apply Eventually.of_forall
    intro ω
    have he : (fun t : Iic T => X t ω) = (fun t : Iic T => raw (F m ω t)) := by
      funext t
      exact hEval t.val t.property ω
    rw [he]
    exact raw.continuous.comp (F m ω).continuous
  obtain ⟨M,hXobs,hK,hM⟩ := hMarkov m
  have hStrict := ae_upperStrict_of_actualFellerKMDoob_horizon F₀ R hNull hc hk μ P D hD hDm hDi
    x H hh hH η hη₀ hη hηAdd hEigen (Q m) T X (fun t _ => hXm t) (Xobs m)
    hXobs M hK hM (h0 m) hR hXC
  filter_upwards [hStrict,hEq m] with ω hs he t ht
  change raw (W t ω) ∈ S
  rw [← he ⟨t,ht⟩,← hEval t ht ω]
  exact hs t ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
