module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierPathLaw
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

/-! The equation (34) identifies the actual scalar bottom
evolution with a surviving lower path law. The scalar compact lifetime
is then infinite, by original-scale uniqueness and compact escape. -/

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
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}

/-- A continuous actual scalar solution which stays strictly in the
physical interior exhausts the actual interior lifetime. Its supplied
equations use the original coefficients and the same Brownian driver. -/
theorem ScalarInteriorFamily.ae_lifetime_eq_top_and_agrees_of_live_solution
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (Z : ℝ≥0 → Ω → ℝ) (hZ₀ : Z 0 =ᵐ[P] fun _ => x)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZI : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ I)
    (hEq : ∀ T : ℝ≥0, ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b (fun _ => T),
      ∀ᵐ ω ∂P, ∀ t ≤ T, U.path t ω = Z t ω) :
    ∀ᵐ ω ∂P, F.lifetime ω = ⊤ ∧ ∀ t, Z t ω = F.path t ω := by
  let G : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E (fun _ => x) := {
    initial_inside := fun _ => ⟨E.lower_initial 0,E.upper_initial 0⟩
    prefix_data := fun n => {
      path := (F.prefix_data n).path
      equation := (F.prefix_data n).toUnreflected (F.noise_cap n) (F.noise_bound n)
      equation_path := rfl
      continuous_path := (F.prefix_data n).continuous_path
      initial := (F.prefix_data n).initial }
    consistent := F.consistent }
  have hMatch (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ scalarInteriorHorizon j,
      (t : WithTop ℝ≥0) < F.lifetime ω → Z t ω = F.path t ω := by
    let T := scalarInteriorHorizon j
    obtain ⟨U,hU⟩ := hEq T
    let q := fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)
    have hq (ω : Ω) : boundedClosedExitTime q T ω = T := by
      apply le_antisymm (boundedClosedExitTime_le q T ω)
      by_contra! h
      exact not_le_of_gt zero_lt_one (boundedClosedExitTime_touch _ _ _ continuous_const h)
    let V := U.scalarRestrict (boundedClosedExitTime q T)
      (Eventually.of_forall fun ω => boundedClosedExitTime_le q T ω)
    have hInit : V.path 0 =ᵐ[P] fun _ => x := by
      filter_upwards [hU,hZ₀] with ω hu h0
      exact (hu 0 bot_le).trans h0
    have hCompare := G.agrees_on_closed_prefix_of_regular R q T
      (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) V hInit
    filter_upwards [hCompare,hU] with ω he hu t ht hl
    exact (hu t ht).symm.trans (he t (ht.trans_eq (hq ω).symm) hl)
  have hAlive : ∀ᵐ ω ∂P, F.lifetime ω = ⊤ := by
    filter_upwards [ae_all_iff.mpr hMatch,hZc,hZI,F.clock_strict_lt_lifetime,
      F.finite_lifetime_compact_escape] with ω hM hC hI hlt hEscape
    by_contra hTop
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hTop
    obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers L
    let K := (fun t => Z t ω) '' Iic L
    have hDomain : IsCompact (Iic L) := by
      rw [show Iic L = Icc (0 : ℝ≥0) L from
        Set.ext fun t => ⟨fun h => ⟨bot_le,h⟩,fun h => h.2⟩]
      exact isCompact_Icc
    have hK : IsCompact K := hDomain.image hC
    have hKI : K ⊆ I := by
      rintro y ⟨t,_,rfl⟩
      exact hI t
    obtain ⟨n,hn⟩ := hEscape L hL.symm K hK hKI
    have hClock : F.clock n ω ≤ L :=
      WithTop.coe_le_coe.mp (le_of_lt ((hlt n).trans_eq hL.symm))
    have h := hM j _ (hClock.trans hj.le) (hlt n)
    exact hn n le_rfl ⟨F.clock n ω,hClock,h⟩
  filter_upwards [hAlive,ae_all_iff.mpr hMatch] with ω hl hp
  refine ⟨hl,fun t => ?_⟩
  obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers t
  exact hp j t hj.le (hl ▸ WithTop.coe_lt_top t)

variable {c : ℝ} {D : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- When an actual physical version has the compatible continuous path
law at every strict starting point, the bottom interior kernel is
conservative. The supplied physical equation is used only on the
surviving interior paths. -/
theorem bottomInteriorTransition_conservative_of_live_solutions
    (Z : I → ℝ≥0 → Ω → ℝ)
    (hZ₀ : ∀ z, Z z 0 =ᵐ[P] fun _ => z.val)
    (hZc : ∀ z, ∀ᵐ ω ∂P, Continuous (fun t => Z z t ω))
    (hZI : ∀ z, ∀ᵐ ω ∂P, ∀ t, Z z t ω ∈ I)
    (hEq : ∀ z (T : ℝ≥0), ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b (fun _ => T),
      ∀ᵐ ω ∂P, ∀ t ≤ T, U.path t ω = Z z t ω) :
    ∀ t z, F.interiorTransition R t z univ = 1 := by
  intro t z
  have hAlive := ScalarInteriorFamily.ae_lifetime_eq_top_and_agrees_of_live_solution
    (F.interior z) R (Z z) (hZ₀ z) (hZc z) (hZI z) (hEq z)
  have hSurv : P.restrict {ω | (t : WithTop ℝ≥0) < (F.interior z).lifetime ω} = P := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hAlive] with ω hω
    rw [hω.1]
    exact WithTop.coe_lt_top t
  have h := congrArg (fun μ : Measure ℝ => μ univ) (F.interiorTransition_map R z t)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
    F.kernel_apply, ScalarInteriorFamily.killedLaw, hSurv] at h
  rw [h,Measure.map_apply (((F.interior z).path_adapted t).mono (ℱ.le t)).measurable
    MeasurableSet.univ,preimage_univ,measure_univ]

/-- The original physical bottom equation on a closed deterministic
prefix. Its pushes are supported at physical endpoints; an absent
endpoint has zero mass. -/
structure GTPhysicalScalarLawPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (p : Ω → GTPhysicalPath 0) (T : ℝ≥0) where
  lo : Ω → C(ℝ≥0,ℝ)
  hi : Ω → C(ℝ≥0,ℝ)
  equation : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b lo hi (fun _ => T)
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, equation.path t ω = p ω t 0
  lower_contact_boundary : ∀ᵐ ω ∂P, ∀ᵐ t ∂(equation.lowerPush ω).measure.restrict (Iic T),
    equation.path t ω ∉ I
  upper_contact_boundary : ∀ᵐ ω ∂P, ∀ᵐ t ∂(equation.upperPush ω).measure.restrict (Iic T),
    equation.path t ω ∉ I

/-- Equation (34) identifies the complete continuous scalar physical
law with a surviving lower Doob reference. Consequently the genuine
interior lifetime is unlimited and the specified bottom transition is
the conservative interior kernel in the one-particle carrier. -/
theorem bottomInteriorTransition_eq_of_compatible_physical_laws
    (z₀ : GTInteriorRow I 0)
    (Z : I → Ω → GTPhysicalPath 0) (hZm : ∀ z, Measurable (Z z))
    (O : I → ℝ≥0 → Ω → GTInteriorRow I 0) (hOm : ∀ z t, Measurable (O z t))
    (hPhysical : ∀ z t, (Subtype.val : GTInteriorRow I 0 → GTPhysicalRow 0) ∘ O z t
      =ᵐ[P] fun ω => Z z ω t)
    (M : MarkovTransitionFamily (GTInteriorRow I 0))
    (hTime : ∀ s t, s ≤ t → M.kernel s t = M.kernel 0 (t-s))
    (hActual : ∀ z, HasMarkovFiniteDimensionalLaws P (O z) (Measure.dirac (scalarBottomRowEquiv I z)) M)
    (hLowerReference : ∀ z, ∃ Q : Measure (GTPhysicalPath 0), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, f t ∈ (interiorStrictChamber I 1 : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn z₀ id (f t))
        (Measure.dirac (scalarBottomRowEquiv I z)) M)
    (hEq : ∀ z T, Nonempty (GTPhysicalScalarLawPrefix P B hB ℱ hBa hind a b I (Z z) T)) :
    (∀ t z, F.interiorTransition R t z univ = 1) ∧
      ∀ s t, s ≤ t → M.kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)) := by
  let e := scalarBottomRowEquiv I
  have hInterior (z : I) : ∀ᵐ ω ∂P, ∀ t, Z z ω t ∈ (interiorStrictChamber I 1 : Set _) := by
    obtain ⟨Q,hQ,hAlive,hLaw⟩ := hLowerReference z
    let := hQ
    exact ae_barrier_interior_of_compatible_markov_laws R.isOpen P (Z z) (hZm z) Q z₀ (O z)
      (hPhysical z) _ M (hActual z) hLaw hAlive
  have hInit (z : I) : (fun ω => Z z ω 0 0) =ᵐ[P] fun _ => z.val := by
    have he : ∀ᵐ y ∂P.map (O z 0), y ∈ ({e z} : Set (GTInteriorRow I 0)) := by
      rw [(hActual z).initial]
      exact (mem_ae_dirac_iff (measurableSet_singleton _)).mpr (mem_singleton _)
    have hObs := (ae_map_iff (hOm z 0).aemeasurable (measurableSet_singleton (e z))).mp he
    filter_upwards [hObs,hPhysical z 0] with ω hm hP
    rw [← congrFun hP 0]
    change (O z 0 ω).val 0 = z.val
    rw [mem_singleton_iff.mp hm]
    rfl
  have hInteriorScalar (z : I) : ∀ᵐ ω ∂P, ∀ t, Z z ω t 0 ∈ I :=
    (hInterior z).mono fun _ h t => (h t).2 0
  have hScalar (z : I) (T : ℝ≥0) :
      ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b (fun _ => T),
        ∀ᵐ ω ∂P, ∀ t ≤ T, U.path t ω = Z z ω t 0 := by
    obtain ⟨U⟩ := hEq z T
    have hL : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.equation.lowerPush ω).measure.restrict (Iic T), False := by
      filter_upwards [U.lower_contact_boundary,U.path_eq,hInteriorScalar z] with ω hl hp hi
      filter_upwards [hl,ae_restrict_mem measurableSet_Iic] with t hc ht
      exact hc (hp t ht ▸ hi t)
    have hU : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.equation.upperPush ω).measure.restrict (Iic T), False := by
      filter_upwards [U.upper_contact_boundary,U.path_eq,hInteriorScalar z] with ω hu hp hi
      filter_upwards [hu,ae_restrict_mem measurableSet_Iic] with t hc ht
      exact hc (hp t ht ▸ hi t)
    exact ⟨unreflectedPrefix_of_zero_pushes U.equation
      (reflectedPrefix_pushes_zero_of_no_support U.equation hL hU),U.path_eq⟩
  have hCont (z : I) : ∀ᵐ ω ∂P, Continuous (fun t => Z z ω t 0) :=
    Eventually.of_forall fun ω => (continuous_apply 0).comp (Z z ω).continuous
  have hC (z : I) := ScalarInteriorFamily.ae_lifetime_eq_top_and_agrees_of_live_solution
    (F.interior z) R (fun t ω => Z z ω t 0) (hInit z) (hCont z) (hInteriorScalar z) (hScalar z)
  have hAmbient (t : ℝ≥0) (z : I) :
      ((F.interiorTransition R t) z).map (Subtype.val : I → ℝ) = P.map (fun ω => Z z ω t 0) := by
    have hRestr : P.restrict {ω | (t : WithTop ℝ≥0) < (F.interior z).lifetime ω} = P := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [hC z] with ω h
      rw [h.1]
      exact WithTop.coe_lt_top t
    rw [F.interiorTransition_map R z t,F.kernel_apply,ScalarInteriorFamily.killedLaw,hRestr]
    exact Measure.map_congr ((hC z).mono fun _ h => (h.2 t).symm)
  have hReal (z : I) (t : ℝ≥0) : Measurable (fun ω => Z z ω t 0) :=
    (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp (hZm z))
  have hMarkov : ∀ t z, F.interiorTransition R t z univ = 1 := by
    intro t z
    have h := congrArg (fun M : Measure ℝ => M univ) (hAmbient t z)
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Measure.map_apply (hReal z t) MeasurableSet.univ,preimage_univ,
      measure_univ (μ := P)] using h
  refine ⟨hMarkov,?_⟩
  intro s t hst
  rw [hTime s t hst]
  ext1 x
  let d := t-s
  let z := e.symm x
  have he : e z = x := e.apply_symm_apply x
  let p : GTInteriorRow I 0 → ℝ := fun y => y.val 0
  have hpm : Measurable p := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hpE : MeasurableEmbedding p := by
    have hx : p = (Subtype.val : I → ℝ) ∘ e.symm := rfl
    rw [hx]
    exact (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).comp e.symm.measurableEmbedding
  have hMap : P.map (O z d) = M.kernel 0 d (e z) := by
    have h := hActual z [] List.Pairwise.nil d (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
    simpa [markovFiniteObservationKernel,markovCylinder,markovTimePairs,markovLastTime,
      observedChain,Measure.dirac_bind (M.kernel 0 d).measurable,e] using h
  apply hpE.map_injective
  rw [← he,← hMap,Measure.map_map hpm (hOm z d)]
  have hpObs : p ∘ O z d =ᵐ[P] fun ω => Z z ω d 0 :=
    (hPhysical z d).mono fun _ h => congrFun h 0
  rw [Measure.map_congr hpObs,← hAmbient d z,scalarBottomRowKernel,Kernel.map_apply _ e.measurable,
    Kernel.comap_apply,e.symm_apply_apply,Measure.map_map hpm e.measurable]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
