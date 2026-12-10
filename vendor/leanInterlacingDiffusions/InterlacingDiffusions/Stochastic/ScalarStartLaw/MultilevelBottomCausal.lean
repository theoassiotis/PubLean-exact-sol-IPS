module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomLiveEquation

/-! The actual conservative bottom row has a measurable causal readout
from its initial state and its own Brownian history on the supplied basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

private theorem constant_one_closedExit (T : ℝ≥0) :
    (boundedClosedExitTime (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) T) = fun _ => T := by
  funext ω
  apply le_antisymm (boundedClosedExitTime_le _ T ω)
  by_contra! h
  exact not_le_of_gt zero_lt_one (boundedClosedExitTime_touch _ _ _ continuous_const h)

/-- On the same supplied Brownian basis, the conservative scalar bottom
solution has its actual Markov law, original equation and a causal Borel
readout on each finite history. -/
theorem exists_causalRandomInitialBottomLifetime
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hOne : ∀ t z, F.interiorTransition R t z univ = 1)
    (ξ : Ω → I) (hξ : Measurable[ℱ 0] ξ) :
    ∃ X : RandomInitialBottomLifetime F R ξ,
      ∀ T : ℝ≥0, ∃ g : I × (Iic T → ℝ) → (Iic T → ℝ), Measurable g ∧
        ∀ᵐ ω ∂P, ∀ s : Iic T, g (ξ ω,fun t => B t.val ω) s = X.path s.val ω := by
  let C : ℝ≥0 → Ω → PUnit.{1} := fun _ _ => PUnit.unit
  have hC : ∀ t, Measurable[ℱ t] (C t) := fun _ => measurable_const
  have hBm : ∀ t, Measurable[ℱ t] (B t) := fun t => (hBa t).measurable
  let 𝒢 := reflectedRowCompletedFiltration P ℱ ξ B C hξ hBm hC
  have h𝒢 : 𝒢 ≤ ℱ := by
    apply (reflectedRowCompletedFiltration_le_relativeFiltration P ℱ ξ B C hξ hBm hC).trans
    intro t
    change relativeCompletion P (ℱ t) ≤ ℱ t
    rw [relativeCompletion_eq_sup_generateFrom P (ℱ t) (ℱ.le t)]
    exact sup_le le_rfl (MeasurableSpace.generateFrom_le fun A hA =>
      ℱ.mono bot_le _ (hnull A hA.1 hA.2))
  have h𝒢Ba : StronglyAdapted 𝒢 B := fun t =>
    (reflectedRowCompletedFiltration_driver_measurable P ℱ ξ B C hξ hBm hC t).stronglyMeasurable
  have hind𝒢 (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝒢 s) P :=
    reflectedRowCompletedFiltration_indep P ℱ ξ B C hξ hBm hC (hind s t hst)
  have hnull𝒢 (N : Set Ω) (hN : MeasurableSet N) (hPN : P N = 0) : MeasurableSet[𝒢 0] N :=
    reflectedRowCompletedFiltration_null_initial P ℱ ξ B C hξ hBm hC N hN hPN
  have hξ𝒢 : Measurable[𝒢 0] ξ :=
    reflectedRowCompletedFiltration_initial_measurable P ℱ ξ B C hξ hBm hC
  have hc : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  let z₀ : I := ⟨c,hc⟩
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular hB 𝒢 h𝒢Ba hind𝒢 hnull𝒢 R hc E
  have hK (t : ℝ≥0) (z : I) : G.interiorTransition R t z = F.interiorTransition R t z := by
    apply (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).map_injective
    rw [G.interiorTransition_map R,F.interiorTransition_map R,G.kernel_apply,F.kernel_apply]
    exact regular_lifetime_killedLaw_eq hB hB 𝒢 ℱ h𝒢Ba hBa hind𝒢 hind hnull𝒢 hnull R
      (G.interior z) (F.interior z) t
  have hOneG (t : ℝ≥0) (z : I) : G.interiorTransition R t z univ = 1 := by
    rw [hK]
    exact hOne t z
  obtain ⟨X⟩ := exists_randomInitialBottomLifetime F R hnull ξ hξ
  obtain ⟨Y⟩ := exists_randomInitialBottomLifetime G R hnull𝒢 ξ hξ𝒢
  have hEq (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, Y.path t ω = X.path t ω := by
    obtain ⟨U,hU⟩ := Y.exists_livePrefix hOneG z₀ T
    let r := fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)
    let V : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
        (boundedClosedExitTime r T) :=
      (U.enlargeFiltration (hBg := hBa) (hindG := hind) h𝒢).scalarRestrict (boundedClosedExitTime r T)
        (Eventually.of_forall fun ω => boundedClosedExitTime_le r T ω)
    have hV : V.path = Y.path := hU
    have hV0 : V.path 0 =ᵐ[P] fun ω => (ξ ω).val := by
      rw [hV]
      exact Eventually.of_forall Y.initial
    have hEq := X.supplied_agreement r T (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) V hV0
    filter_upwards [hEq,X.ae_lifetime_eq_top hOne] with ω he hLife t ht
    rw [← hV]
    apply he t
    · rwa [constant_one_closedExit]
    · rw [hLife]
      exact WithTop.coe_lt_top t
  refine ⟨X,fun T => ?_⟩
  obtain ⟨H,hH,hY⟩ := exists_measurable_reflectedRow_historyFactor P ℱ ξ B C hξ hBm hC
    Y.path T (fun s hs => (Y.adapted s).mono (𝒢.mono hs))
    ((Y.ae_live_geometry hOneG).mono fun _ h => h.1.comp continuous_subtype_val)
  let π : I × (Iic T → ℝ) → ReflectedRowHistory I ℝ PUnit.{1} T :=
    fun p => (p.1,p.2,fun _ => PUnit.unit)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  refine ⟨H ∘ π,hH.comp hπ,?_⟩
  filter_upwards [hEq T,hY] with ω he hy s
  exact (hy s).symm.trans (he s.val s.property)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
