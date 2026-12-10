module

public import InterlacingDiffusions.Stochastic.RandomInitialDualTraceGeometry
public import InterlacingDiffusions.Stochastic.RandomInitialDualTests
public import InterlacingDiffusions.Analysis.ScalarDiffusionBoundedTest

/-! Actual physical endpoint convergence of the random-initial interior
diffusion, obtained through common stochastic representations of smooth
separating tests. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

private theorem finite_lifetime_nonoscillation_at_levels
    (R : ScalarDiffusionRegularOn a b I)
    {p q : ℝ} (hpq : p < q) (hI : Icc p q ⊆ I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, L ≤ T → F.lifetime ω = (L : WithTop ℝ≥0) →
      (∀ᶠ t in 𝓝[<] L, F.path t ω < q) ∨ (∀ᶠ t in 𝓝[<] L, p < F.path t ω) := by
  let f := scalarSmoothStep p q
  have hf := scalarSmoothStep_contDiff p q
  have hJets y (hy : y ∉ Icc p q) := scalarSmoothStep_jets_zero_off_segment hpq hy
  obtain ⟨_,_,_,_,H,G,hH,hG,CH,CG,hHb,hGb,hHe,hGe⟩ :=
    R.exists_bounded_generator_test p q hpq.le hI f hf
      (fun y hy => (hJets y hy).1) (fun y hy => (hJets y hy).2)
  obtain ⟨M,_,_,hMc,_,_,hRep⟩ :=
    F.exists_lifetime_test_representation R f hf H G hH CH hHb hHe hGe T
  filter_upwards [hMc,hRep] with ω hMc hRep L hLT hL
  let Y (t : ℝ≥0) : ℝ := f (ξ ω) + (∫ r in Ioc (0 : ℝ) (t : ℝ),
    scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) + M t ω
  have hY : Continuous Y := (continuous_const.add (F.lifetimeCutoff_primitive_continuous G hG CG hGb ω)).add hMc
  apply scalarSmoothStep_nonoscillation (z := Y L) hpq
  apply (hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : WithTop ℝ≥0) < F.lifetime ω := hL ▸ WithTop.coe_lt_coe.mpr ht
  exact (hRep t (ht.le.trans hLT) ht').symm

theorem finite_lifetime_nonoscillation (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      ∀ p q : ℝ, p < q → Icc p q ⊆ I →
        (∀ᶠ t in 𝓝[<] L, F.path t ω < q) ∨ (∀ᶠ t in 𝓝[<] L, p < F.path t ω) := by
  have hTest (n : ℕ) (p q : ℚ) : ∀ᵐ ω ∂P,
      (p : ℝ) < q → Icc (p : ℝ) (q : ℝ) ⊆ I →
      ∀ L : ℝ≥0, L ≤ scalarInteriorHorizon n → F.lifetime ω = (L : WithTop ℝ≥0) →
        (∀ᶠ t in 𝓝[<] L, F.path t ω < (q : ℝ)) ∨ (∀ᶠ t in 𝓝[<] L, (p : ℝ) < F.path t ω) := by
    by_cases hpq : (p : ℝ) < q
    · by_cases hI : Icc (p : ℝ) (q : ℝ) ⊆ I
      · exact (F.finite_lifetime_nonoscillation_at_levels R hpq hI
          (scalarInteriorHorizon n)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ _ h => False.elim (hI h)
    · exact Eventually.of_forall fun _ h => False.elim (hpq h)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => hTest n p q]
    with ω hTest L hL p q hpq hI
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers L
  obtain ⟨r,hpr,hrq⟩ := exists_rat_btwn hpq
  obtain ⟨s,hrs,hsq⟩ := exists_rat_btwn hrq
  have hIrs : Icc (r : ℝ) (s : ℝ) ⊆ I := (Icc_subset_Icc hpr.le hsq.le).trans hI
  rcases hTest n r s hrs hIrs L hn.le hL with h | h
  · exact Or.inl (h.mono fun _ ht => ht.trans hsq)
  · exact Or.inr (h.mono fun _ ht => hpr.trans ht)

/-- Genuine convergence in the extended real line at each finite actual
interior lifetime, derived from actual stochastic nonoscillation. -/
theorem exists_finite_lifetime_ereal_limit
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      ∃ z : EReal,Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 z) := by
  filter_upwards [F.finite_lifetime_nonoscillation R,F.path_mem_before_lifetime]
    with ω hn hi L hL
  have hLpos : 0<L := WithTop.coe_lt_coe.mp (by
    simpa only [hL,WithTop.coe_zero] using F.lifetime_pos ω)
  let : NeBot (𝓝[<] L) := nhdsLT_neBot_of_exists_lt ⟨0,hLpos⟩
  apply exists_ereal_limit_of_interior_nonoscillation (fun t => F.path t ω) I R.ordConnected
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hi t (by rw [hL];exact WithTop.coe_lt_coe.mpr ht)
  · exact hn L hL

/-- The actual path converges to its measurable endpoint trace as time
increases to any finite true interior lifetime. -/
theorem finite_lifetime_tendsto_endpoint
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 (F.endpoint ω)) := by
  filter_upwards [F.exists_finite_lifetime_ereal_limit R,F.clock_tendsto_finite_lifetime,F.path_prefix]
    with ω hl hc hp L hL
  obtain ⟨z,hz⟩ := hl L hL
  have hs := hz.comp (hc L hL)
  have he : F.endpoint ω=z :=
    (hs.congr' (Eventually.of_forall fun n => congrArg (fun y : ℝ => (y : EReal)) (hp n (F.clock n ω) le_rfl))).limsup_eq
  rwa [←he] at hz

/-- At a finite lifetime the actual trace is in the extended-real closure of
I and outside its real interior. This identifies a physical boundary trace,
without asserting accessibility or any Feller boundary classification. -/
theorem finite_lifetime_endpoint_boundary
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      F.endpoint ω ∈ closure (((↑) : ℝ → EReal) '' I) ∧
      F.endpoint ω ∉ (((↑) : ℝ → EReal) '' I) := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint R,F.path_mem_before_lifetime,
    F.clock_tendsto_finite_lifetime,F.finite_lifetime_compact_escape]
    with ω ht hi hc he L hL
  have hLpos : 0<L := WithTop.coe_lt_coe.mp (by
    simpa only [hL,WithTop.coe_zero] using F.lifetime_pos ω)
  let : NeBot (𝓝[<] L) := nhdsLT_neBot_of_exists_lt ⟨0,hLpos⟩
  refine ⟨?_,?_⟩
  · apply isClosed_closure.mem_of_tendsto (ht L hL)
    filter_upwards [self_mem_nhdsWithin] with t htl
    apply subset_closure
    exact ⟨F.path t ω,hi t (by rw [hL];exact WithTop.coe_lt_coe.mpr htl),rfl⟩
  · rintro ⟨y,hy,hey⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds hy)
    let K := Metric.closedBall y (ε/2)
    have hKI : K ⊆ I := (Metric.closedBall_subset_ball (by linarith : ε/2<ε)).trans hball
    have hKR : IsCompact K := isCompact_closedBall _ _
    have hs : Tendsto (fun n => F.path (F.clock n ω) ω) atTop (𝓝 y) :=
      EReal.tendsto_coe.mp (by
        rw [hey]
        exact (ht L hL).comp (hc L hL))
    have hm : ∀ᶠ n in atTop,F.path (F.clock n ω) ω ∈ K :=
      hs.eventually (Metric.closedBall_mem_nhds y (by linarith : (0 : ℝ)<ε/2))
    have hn : ∀ᶠ n in atTop,F.path (F.clock n ω) ω ∉ K := eventually_atTop.mpr (he L hL K hKR hKI)
    obtain ⟨n,hmem,hnmem⟩ := (hm.and hn).exists
    exact hnmem hmem

/-- Observation times formed by a coupled subcutoff retain the physical
scalar trace when they converge to that coordinate's finite lifetime. -/
theorem tendsto_subcutoff_endpoint (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ (L : ℝ≥0) (r : ℕ → ℝ≥0),
      F.lifetime ω = (L : WithTop ℝ≥0) →
      (∀ n, r n ≤ F.clock n ω) → Tendsto r atTop (𝓝 L) →
      Tendsto (fun n => ((F.prefix_data n).path (r n) ω : EReal)) atTop (𝓝 (F.endpoint ω)) := by
  filter_upwards [F.tendsto_subcutoff_of_tendsto_path, F.finite_lifetime_tendsto_endpoint R]
    with ω hProbe hPath L r hL hr hConv
  exact hProbe L r (F.endpoint ω) hL hr hConv (hPath L hL)

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
