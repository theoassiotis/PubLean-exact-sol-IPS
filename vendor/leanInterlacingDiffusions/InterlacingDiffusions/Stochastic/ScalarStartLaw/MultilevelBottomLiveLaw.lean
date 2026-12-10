module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomArbitraryStart
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The conservative bottom-row law and its simultaneous interior
survival, from the actual random-start scalar lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The actual bottom scalar semigroup on its live carrier, when the
original interior evolution is conservative. -/
def interiorScalarTransitionFamily
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1) :
    MarkovTransitionFamily I where
  kernel s t := F.interiorTransition R (t-s)
  markov s t := ⟨fun x => ⟨hOne (t-s) x⟩⟩
  identity s := by rw [tsub_self,F.interiorTransition_zero R]
  composition s t r hst htr := by
    rw [← F.interiorTransition_add R hnull,add_comm,tsub_add_tsub_cancel htr hst]

namespace RandomInitialBottomLifetime

variable {F R} {ξ : Ω → I} (X : RandomInitialBottomLifetime F R ξ)

/-- Conservativity of the scalar transition implies simultaneous
survival for the actual random-start scalar lifetime. -/
theorem ae_lifetime_eq_top
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1) :
    ∀ᵐ ω ∂P, X.lifetime ω = ⊤ := by
  have hFinite (t : ℝ≥0) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < X.lifetime ω := by
    have hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < X.lifetime ω} :=
      measurableSet_lt measurable_const X.stopping.measurable'
    have hm (r : ℝ≥0) : Measurable (X.path r) := ((X.adapted r).mono (ℱ.le r)).measurable
    have hK : Measurable (fun y : ℝ => F.realStartKernel R (y,t)) :=
      (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
    have he := congrArg (fun μ : Measure ℝ => μ univ) (X.restart 0 t univ MeasurableSet.univ)
    simp only [zero_add,univ_inter] at he
    have hzero : P.restrict {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω} = P :=
      Measure.restrict_eq_self_of_ae_mem (Eventually.of_forall fun ω => by simpa using X.positive ω)
    rw [hzero, Measure.map_apply (hm t) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.bind_apply MeasurableSet.univ hK.aemeasurable] at he
    have hKMass : Measurable (fun y : ℝ => F.realStartKernel R (y,t) univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp hK
    rw [lintegral_map hKMass (hm 0)] at he
    have hMass (ω : Ω) : F.realStartKernel R (X.path 0 ω,t) univ = 1 := by
      rw [X.initial ω, F.realStartKernel_apply_of_mem R _ (ξ ω).property]
      change (F.kernel R (ξ ω,t)) univ = 1
      rw [← F.interiorTransition_map R (ξ ω) t,
        Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
      exact hOne t (ξ ω)
    simp_rw [hMass,lintegral_const,measure_univ,mul_one] at he
    rw [ae_iff]
    change P ({ω | (t : WithTop ℝ≥0) < X.lifetime ω}ᶜ) = 0
    rw [measure_compl hτ (by simp),he,measure_univ,tsub_self]
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hFinite (scalarInteriorHorizon n)] with ω hω
  by_contra hn
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  have hh := hω n
  rw [← ht] at hh
  exact hn.not_ge (WithTop.coe_lt_coe.mp hh).le

/-- In the conservative case the actual bottom path is continuous and
lies in the physical interior at all times. -/
theorem ae_live_geometry
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1) :
    ∀ᵐ ω ∂P, Continuous (fun t => X.path t ω) ∧ ∀ t, X.path t ω ∈ I := by
  filter_upwards [X.ae_lifetime_eq_top hOne,X.continuousAt_before,X.interior] with ω hl hc hi
  exact ⟨continuous_iff_continuousAt.mpr fun t => hc t (hl ▸ WithTop.coe_lt_top t),
    fun t => hi t (hl ▸ WithTop.coe_lt_top t)⟩

/-- A fixed interior fallback gives a version adapted in the original
filtration. The actual path agrees with the live carrier simultaneously. -/
def observation (x : I) (t : ℝ≥0) (ω : Ω) : I := observationIn x id (X.path t ω)

theorem observation_adapted (x : I) : StronglyAdapted ℱ (X.observation x) := fun t =>
  (measurable_observationIn R.isOpen.measurableSet x measurable_id).comp
    (X.adapted t).measurable |>.stronglyMeasurable

theorem ae_observation_coe (x : I)
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1) :
    ∀ᵐ ω ∂P, ∀ t, (X.observation x t ω).val = X.path t ω :=
  (X.ae_live_geometry hOne).mono fun _ h t =>
    observationIn_coe_of_mem x id _ (h.2 t)

theorem observation_zero (x : I) (ω : Ω) : X.observation x 0 ω = ξ ω := by
  apply Subtype.ext
  exact (observationIn_coe_of_mem x id _ (by change X.path 0 ω ∈ I; rw [X.initial ω]; exact (ξ ω).property)).trans
    (X.initial ω)

/-- The exact conservative bottom transition on every event in the
actual filtration, in particular on every natural-filtration event. -/
theorem observation_restart (x : I)
    (hOne : ∀ t v, F.interiorTransition R t v univ = 1)
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    Measure.map (X.observation x (s+t)) (P.restrict A) =
      F.interiorTransition R t ∘ₘ Measure.map (X.observation x s) (P.restrict A) := by
  let Y := X.observation x
  have hYm (r : ℝ≥0) : Measurable (Y r) := ((X.observation_adapted x r).mono (ℱ.le r)).measurable
  have hKm : Measurable (fun y : ℝ => F.realStartKernel R (y,t)) :=
    (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
  have hAlive (r : ℝ≥0) : P.restrict (A ∩ {ω | (r : WithTop ℝ≥0) < X.lifetime ω}) = P.restrict A := by
    rw [inter_comm,← Measure.restrict_restrict (measurableSet_lt measurable_const X.stopping.measurable')]
    apply Measure.restrict_eq_self_of_ae_mem
    exact ((X.ae_lifetime_eq_top hOne).mono (fun ω h => by
      change (r : WithTop ℝ≥0) < X.lifetime ω
      rw [h]
      exact WithTop.coe_lt_top r)).filter_mono ae_restrict_le
  have hReal := X.restart s t A hA
  rw [hAlive (s+t),hAlive s] at hReal
  have hEq (r : ℝ≥0) : (Subtype.val : I → ℝ) ∘ Y r =ᵐ[P.restrict A] X.path r :=
    ((X.ae_observation_coe x hOne).mono (fun _ h => h r)).filter_mono ae_restrict_le
  apply (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (hYm (s+t)), Measure.map_congr (hEq (s+t)),
    Measure.map_comp _ _ measurable_subtype_coe, hReal, ← Measure.map_congr (hEq s),
    ← Measure.map_map measurable_subtype_coe (hYm s),
    Measure.bind_map measurable_subtype_coe.aemeasurable hKm.aemeasurable]
  congr 1
  funext y
  rw [Kernel.map_apply _ measurable_subtype_coe,F.interiorTransition_map R,
    F.realStartKernel_apply_of_mem R _ y.property]
  rfl

/-- The actual scalar bottom row is Markov in its original natural
filtration, with the scalar transition used in the array induction. -/
theorem observation_naturalMarkov (x : I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hOne : ∀ t v, F.interiorTransition R t v univ = 1) :
    HasNaturalMarkovProperty P (X.observation x)
      (fun t => ((X.observation_adapted x t).mono (ℱ.le t)))
      (interiorScalarTransitionFamily F R hnull hOne) := by
  apply hasNaturalMarkovProperty_of_finite_future_laws
  intro ts _ s t hts hst U hU
  let A := markovCylinder (X.observation x) ts U
  have hA : MeasurableSet[ℱ s] A := by
    let : MeasurableSpace Ω := ℱ s
    change MeasurableSet {ω | ∀ r ∈ ts, X.observation x r ω ∈ U r}
    rw [show {ω | ∀ r ∈ ts, X.observation x r ω ∈ U r} =
        ⋂ r : {r // r ∈ ts}, (X.observation x r.val) ⁻¹' U r.val by ext ω; simp]
    exact MeasurableSet.iInter fun r =>
      (((X.observation_adapted x r.val).mono (ℱ.mono (hts r.val r.property))).measurable) (hU r.val)
  have he := X.observation_restart x hOne s (t-s) hA
  rw [add_tsub_cancel_of_le hst] at he
  exact he

end RandomInitialBottomLifetime

end InterlacingDiffusions.Stochastic.ScalarStartLaw
