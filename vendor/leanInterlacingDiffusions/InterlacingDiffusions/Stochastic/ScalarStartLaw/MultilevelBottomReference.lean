module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomCausal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelReferenceInduction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths

/-! The scalar bottom construction in the literal one-particle carrier
of Proposition 3.1, with its original equations and both causal data maps. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

/-- The literal one-particle interior chamber is the scalar interval. -/
def scalarBottomRowEquiv (I : Set ℝ) : I ≃ᵐ GTInteriorRow I 0 where
  toFun x := ⟨fun _ => x.val,⟨by
    intro i j hij
    have h : i = j := by omega
    exact (not_lt_of_ge h.ge hij).elim,
    fun _ => x.property⟩⟩
  invFun z := ⟨z.val 0,z.property.2 0⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext <| funext fun i => congrArg z.val (show (0 : Fin 1) = i by omega)
  measurable_toFun := (Measurable.of_eval fun _ => measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_pi_apply 0).comp measurable_subtype_coe).subtype_mk

/-- The actual scalar transition on the one-particle carrier of the array. -/
def scalarBottomRowKernel {I : Set ℝ} (κ : Kernel I I) : Kernel (GTInteriorRow I 0) (GTInteriorRow I 0) :=
  let e := scalarBottomRowEquiv I
  (κ.comap e.symm e.symm.measurable).map e

theorem map_scalarBottomRow_comp {I : Set ℝ} (κ : Kernel I I) (ν : Measure I) :
    Measure.map (scalarBottomRowEquiv I) (κ ∘ₘ ν) =
      scalarBottomRowKernel κ ∘ₘ Measure.map (scalarBottomRowEquiv I) ν := by
  let e := scalarBottomRowEquiv I
  rw [Measure.map_comp _ _ e.measurable]
  change (κ.map e) ∘ₘ ν = (scalarBottomRowKernel κ) ∘ₘ Measure.map e ν
  rw [Measure.bind_map e.measurable.aemeasurable (scalarBottomRowKernel κ).measurable.aemeasurable]
  congr 1
  funext x
  simp only [scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,
    MeasurableEquiv.symm_apply_apply,e]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- The bottom reference instance for the triangular induction. Its
continuous path and causal maps refer to the same scalar equation on the
original basis. -/
structure GTReferenceBottomStep
    (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (ξ : ∀ n, Ω → GTInteriorRow I n) (noise : ∀ n, Ω → GTPhysicalPath n) (N : ℕ)
    (hB0 : IsBrownianReal (B 0 0) μ)
    (hBa0 : StronglyAdapted ℱ (B 0 0))
    (hind0 : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B 0 0 t ω-B 0 0 s ω) inferInstance) (ℱ s) μ)
    (a b : ℝ → ℝ) where
  bottom : GTLiveReferenceRow μ ℱ 0
  row : GTReferenceRowContract z hI K ξ N 0 bottom
  factor : GTInitialPathFactor ξ noise bottom
  causal : GTReferenceBottomCausal (z 0) bottom B
  equation : ∀ T : ℝ≥0, ∃ U : UnreflectedPrefixEquation μ (B 0 0) hB0 ℱ hBa0 hind0
      (fun x => Real.sqrt (2*a x)) b (fun _ => T), U.path = fun t ω => bottom.path t ω 0
  supplied_agreement : ∀ q : ℝ≥0 → Ω → ℝ, ∀ T : ℝ≥0,
    StronglyAdapted ℱ q → (∀ᵐ ω ∂μ, Continuous (fun t => q t ω)) →
    ∀ U : UnreflectedPrefixEquation μ (B 0 0) hB0 ℱ hBa0 hind0 (fun x => Real.sqrt (2*a x)) b
      (boundedClosedExitTime q T),
    (U.path 0 =ᵐ[μ] fun ω => (ξ 0 ω).val 0) →
    ∀ᵐ ω ∂μ, ∀ t ≤ boundedClosedExitTime q T ω, U.path t ω = bottom.path t ω 0
  lowerPush_zero : bottom.lowerPush = fun _ _ => 0
  upperPush_zero : bottom.upperPush = fun _ _ => 0

set_option maxHeartbeats 1200000 in
/-- Build the bottom reference row and its data from the actual conservative
scalar evolution under (R), with no (YW) condition on the bottom row. -/
theorem exists_gtReferenceBottom
    (F : LifetimeScalarKernelFamily a b E (hB 0 0) ℱ (hBa 0 0) (hind 0 0))
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[ℱ 0] A)
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1)
    (z : ∀ n, GTInteriorRow I n) (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)))
    (ξ : ∀ n, Ω → GTInteriorRow I n) (hξ : Measurable[ℱ 0] (ξ 0))
    (noise : ∀ n, Ω → GTPhysicalPath n)
    (hNoise : ∀ᵐ ω ∂μ, ∀ t i, noise 0 ω t i = B 0 i t ω)
    (N : ℕ) :
    Nonempty (GTReferenceBottomStep (B := B) z R.isOpen K ξ noise N
      (hB 0 0) (hBa 0 0) (hind 0 0) a b) := by
  let e := scalarBottomRowEquiv I
  let η := e.symm ∘ ξ 0
  have hη : Measurable[ℱ 0] η := e.symm.measurable.comp hξ
  obtain ⟨X,hCausal⟩ := exists_causalRandomInitialBottomLifetime F R hnull hOne η hη
  let Y : ℝ≥0 → Ω → GTPhysicalRow 0 := fun t ω _ => X.path t ω
  have hYa : StronglyAdapted ℱ Y := fun t => by
    exact (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun x : ℝ => x))).comp_stronglyMeasurable (X.adapted t)
  have hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) :=
    (X.ae_live_geometry hOne).mono fun _ h => continuous_pi fun _ => h.1
  obtain ⟨p,hp,hpY⟩ := exists_measurable_continuous_path_of_eval μ Y
    (fun t => ((hYa t).mono (ℱ.le t)).measurable) hYc
  let U : GTLiveReferenceRow μ ℱ 0 := ⟨Y,fun _ _ => 0,fun _ _ => 0,hYa,hYc,p,hp,hpY⟩
  let z₀ : I := e.symm (z 0)
  have hCarrier : ∀ᵐ ω ∂μ, ∀ t, U.path t ω ∈ (interiorStrictChamber I 1 : Set _) := by
    filter_upwards [X.ae_live_geometry hOne] with ω hg t
    exact (e ⟨X.path t ω,hg.2 t⟩).property
  have hInit : ∀ᵐ ω ∂μ, U.path 0 ω = (ξ 0 ω).val :=
    Eventually.of_forall fun ω => (by
      change (fun _ : Fin 1 => X.path 0 ω) = (ξ 0 ω).val
      rw [X.initial ω]
      exact congrArg Subtype.val (e.apply_symm_apply (ξ 0 ω)))
  have hObs₀ := U.observe_initial (z 0) (ξ 0) hInit
  have hObs : ∀ᵐ ω ∂μ, ∀ t, U.observe (z 0) t ω = e (X.observation z₀ t ω) := by
    filter_upwards [hCarrier,X.ae_observation_coe z₀ hOne] with ω hI hx t
    apply Subtype.ext
    change (observationIn (z 0) id (U.path t ω)).val = (e (X.observation z₀ t ω)).val
    rw [observationIn_coe_of_mem (z 0) id _ (hI t)]
    funext i
    exact (hx t).symm
  have hUa : StronglyAdapted ℱ (U.observe (z 0)) := fun t =>
    ((measurable_observationIn (isOpen_interiorStrictChamber R.isOpen 1).measurableSet
      (z 0) measurable_id).comp (hYa t).measurable).stronglyMeasurable
  have hMarkov : HasNaturalMarkovProperty μ (U.observe (z 0))
      (U.observe_measurable R.isOpen (z 0)) (K 0) := by
    apply hasNaturalMarkovProperty_of_finite_future_laws
    intro ts _ s t hts hst D hD
    let A := markovCylinder (U.observe (z 0)) ts D
    have hA : MeasurableSet[ℱ s] A := by
      let : MeasurableSpace Ω := ℱ s
      change MeasurableSet {ω | ∀ r ∈ ts, U.observe (z 0) r ω ∈ D r}
      rw [show {ω | ∀ r ∈ ts, U.observe (z 0) r ω ∈ D r} =
          ⋂ r : {r // r ∈ ts}, (U.observe (z 0) r.val) ⁻¹' D r.val by ext ω; simp]
      exact MeasurableSet.iInter fun r =>
        ((hUa r.val).measurable.mono (ℱ.mono (hts r.val r.property)) le_rfl) (hD r.val)
    have hS := X.observation_restart z₀ hOne s (t-s) hA
    rw [add_tsub_cancel_of_le hst] at hS
    have hMap := congrArg (Measure.map e) hS
    rw [Measure.map_map e.measurable ((X.observation_adapted z₀ t).mono (ℱ.le t)).measurable,
      map_scalarBottomRow_comp,
      Measure.map_map e.measurable ((X.observation_adapted z₀ s).mono (ℱ.le s)).measurable] at hMap
    have hAgree (r : ℝ≥0) : e ∘ X.observation z₀ r =ᵐ[μ.restrict A] U.observe (z 0) r :=
      ((hObs.mono fun _ h => (h r).symm)).filter_mono ae_restrict_le
    rw [Measure.map_congr (hAgree t),Measure.map_congr (hAgree s),← hK s t hst] at hMap
    exact hMap
  have hRaw (T : ℝ≥0) : ∃ f : GTInteriorRow I 0 × (Iic T → GTPhysicalRow 0) → (Iic T → GTPhysicalRow 0),
      Measurable f ∧ ∀ᵐ ω ∂μ, ∀ s : Iic T, f (ξ 0 ω,rowDriverHistory B T 0 ω) s = U.path s.val ω := by
    obtain ⟨g,hg,he⟩ := hCausal T
    let v (p : GTInteriorRow I 0 × (Iic T → GTPhysicalRow 0)) : I × (Iic T → ℝ) :=
      (e.symm p.1,fun s => p.2 s 0)
    have hv : Measurable v := (e.symm.measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun s => (measurable_pi_apply 0).comp ((measurable_pi_apply s).comp measurable_snd))
    refine ⟨fun p s _ => g (v p) s,Measurable.of_eval fun s => Measurable.of_eval fun _ =>
      (measurable_pi_apply s).comp (hg.comp hv),?_⟩
    exact he.mono fun _ hw s => funext fun _ => hw s
  refine ⟨{
    bottom := U
    row := ⟨hInit,hMarkov,fun t => hCarrier.mono (fun _ h => h t),fun _ => hCarrier⟩
    factor := ?_
    causal := ?_
    equation := fun T => X.exists_livePrefix hOne z₀ T
    supplied_agreement := ?_
    lowerPush_zero := rfl
    upperPush_zero := rfl }⟩
  · let D (t : ℝ≥0) (ω : Ω) (i : Fin 1) := B 0 i t ω
    let V : ℝ≥0 → Ω → PUnit.{1} := fun _ _ => PUnit.unit
    let v : Ω → C(ℝ≥0,PUnit.{1}) := fun _ => ContinuousMap.const _ PUnit.unit
    have hP (T : ℝ≥0) : ∃ f : ReflectedRowHistory (GTInteriorRow I 0) (GTPhysicalRow 0) PUnit.{1} T →
        Iic T → GTPhysicalRow 0, Measurable f ∧ ∀ᵐ ω ∂μ, ∀ t : Iic T,
          U.path t.val ω = f (reflectedRowHistory (ξ 0) D V T ω) t := by
      obtain ⟨f,hf,he⟩ := hRaw T
      exact ⟨fun p => f (p.1,p.2.1),hf.comp (measurable_fst.prodMk measurable_snd.fst),
        he.mono fun _ h t => (h t).symm⟩
    obtain ⟨f,hf,he⟩ := exists_measurable_reflectedRow_continuousInputReadout μ (ξ 0) D V U.path
      hYc hP (noise 0) v (hNoise.mono fun _ h t => funext (h t))
      (Eventually.of_forall fun _ _ => rfl)
    let g (p : (GTInteriorRow I 0 × LowerRows (GTInteriorRow I) 0) × DriverPrefix GTPhysicalPath 0) :=
      f (p.1.1,p.2,ContinuousMap.const _ PUnit.unit)
    have hg : Measurable g := hf.comp (measurable_fst.fst.prodMk
      (measurable_snd.prodMk measurable_const))
    refine ⟨g,hg,?_⟩
    filter_upwards [he,hpY] with ω hf hp
    exact ContinuousMap.ext (fun t => (hf t).symm.trans (hp t).symm)
  · intro T
    obtain ⟨f,hf,he⟩ := hRaw T
    let g (p : GTInteriorRow I 0 × (Iic T → GTPhysicalRow 0)) (s : Iic T) :=
      observationIn (z 0) id (f p s)
    have hg : Measurable g := Measurable.of_eval fun s =>
      (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen 1).measurableSet
        (z 0) measurable_id).comp ((measurable_pi_apply s).comp hf)
    refine ⟨g,hg,?_⟩
    filter_upwards [hObs₀,he] with ω h0 h
    funext s
    rw [h0]
    dsimp only [g,GTLiveReferenceRow.observe]
    rw [h s]
  · intro q T hqa hqc S hInit
    have hEq := X.supplied_agreement q T hqa hqc S hInit
    filter_upwards [hEq,X.ae_lifetime_eq_top hOne] with ω h hLife t ht
    exact h t ht (hLife ▸ WithTop.coe_lt_top t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
