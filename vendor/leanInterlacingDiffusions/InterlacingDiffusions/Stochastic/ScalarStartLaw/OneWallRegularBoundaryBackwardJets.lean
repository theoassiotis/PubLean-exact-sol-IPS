module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryFirstJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFBackward
public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure
import Mathlib.Tactic

/-! Actual A/B C(1,2) packaging at one regular wall from actual time-jet
witnesses. Time witnesses are explicit internal inputs here and must be
produced by the scalar evaluation argument before a source theorem uses this
adapter. No wall second derivative or extra boundary condition is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

/-- Fold into the physical side of the selected regular wall. -/
def oneWallRegularArgument (isLower : Bool) (wall x : ℝ) : ℝ :=
  if isLower then lowerNeumannArgument wall x else -(lowerNeumannArgument (-wall) (-x))

/-- The reflected open spatial chart retains the original artificial end. -/
def oneWallRegularExtendedInterval (isLower : Bool) (wall cutoff : ℝ) : Set ℝ :=
  if isLower then Ioo (2*wall-cutoff) cutoff else Ioo cutoff (2*wall-cutoff)

/-- The reflected argument agrees with the actual starting state throughout
any physical chart, including its reflecting endpoint. -/
theorem oneWallRegularArgument_eq_self_on_chart
    {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (W.lower n) (W.upper n)) :
    oneWallRegularArgument isLower wall x = x := by
  cases isLower
  · change x ∈ Icc (W.cutoff n) wall at hx
    change -(lowerNeumannArgument (-wall) (-x)) = x
    rw [lowerNeumannArgument_of_le (neg_le_neg hx.2),neg_neg]
  · change x ∈ Icc wall (W.cutoff n) at hx
    exact lowerNeumannArgument_of_le hx.1

/-- Every closed physical chart is contained in the reflected open chart
of a strictly larger exhaustion stage. -/
theorem exists_oneWallRegularExtendedInterval_contains_chart
    {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    ∃ m, n < m ∧ Icc (W.lower n) (W.upper n) ⊆
      oneWallRegularExtendedInterval isLower wall (W.cutoff m) := by
  obtain ⟨m,hm,hstrict⟩ := W.exists_strictly_larger_chart n
  refine ⟨m,hm,?_⟩
  intro x hx
  have hg := W.wall_gap m
  cases isLower
  · change x ∈ Icc (W.cutoff n) wall at hx
    simp only [Bool.false_eq_true,ite_false] at hstrict hg
    change W.cutoff m < x ∧ x < 2*wall-W.cutoff m
    exact ⟨lt_of_lt_of_le hstrict hx.1,by linarith [hx.2]⟩
  · change x ∈ Icc wall (W.cutoff n) at hx
    simp only [ite_true] at hstrict hg
    change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
    exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 hstrict⟩

/-- The fold agrees with every actual physical state, using the genuine
wall/interval geometry of the exhaustion. -/
theorem oneWallRegularArgument_eq_self_on_state
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {x : ℝ} (hx : x ∈ insert wall I) :
    oneWallRegularArgument isLower wall x = x := by
  rcases mem_insert_iff.mp hx with he | hx
  · subst x
    cases isLower
    · change -(lowerNeumannArgument (-wall) (-wall)) = wall
      rw [lowerNeumannArgument_of_le le_rfl,neg_neg]
    · exact lowerNeumannArgument_of_le le_rfl
  · have hs := W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
    cases isLower
    · change x < wall at hs
      change -(lowerNeumannArgument (-wall) (-x)) = x
      rw [lowerNeumannArgument_of_le (neg_le_neg hs.le),neg_neg]
    · exact lowerNeumannArgument_of_le hs.le

/-- On the interior the reflected and original arguments agree on an
actual open neighborhood, so all literal spatial derivatives agree. -/
theorem oneWallRegularArgument_eventually_eq_self
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {x : ℝ} (hx : x ∈ I) :
    ∀ᶠ z in 𝓝 x, oneWallRegularArgument isLower wall z = z := by
  filter_upwards [R.isOpen.mem_nhds hx] with z hz
  exact oneWallRegularArgument_eq_self_on_state W R D (mem_insert_of_mem wall hz)

private def chartC12FamilyOfGenerator
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall) (n : ℕ)
    (F Ft Fx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n), HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n),
      HasDerivWithinAt (F z t) (Fx z t x) (Icc (W.lower n) (W.upper n)) x)
    (hDiff : ∀ z t, t ∈ T → DifferentiableOn ℝ (Fx z t) I)
    (hGen : ∀ z t, t ∈ T → ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x)
    (hWall : ∀ z t, t ∈ T → Fx z t wall = 0) :
    C12JointFamilyOn (T ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun z t x => F z t (oneWallRegularArgument isLower wall x)) := by
  cases isLower
  · exact oneWall_upperC12JointFamilyOfGenerator R D (W.lower_lt_upper n) (W.chart_subset n)
      F Ft Fx hF hFt hFx ht hx hDiff hGen hWall
  · exact oneWall_lowerC12JointFamilyOfGenerator R D (W.lower_lt_upper n) (W.chart_subset n)
      F Ft Fx hF hFt hFx ht hx hDiff hGen hWall

private theorem chartC12FamilyOfGenerator_physicalJets
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall) (n : ℕ)
    (F Ft Fx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n), HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n),
      HasDerivWithinAt (F z t) (Fx z t x) (Icc (W.lower n) (W.upper n)) x)
    (hDiff : ∀ z t, t ∈ T → DifferentiableOn ℝ (Fx z t) I)
    (hGen : ∀ z t, t ∈ T → ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x)
    (hWall : ∀ z t, t ∈ T → Fx z t wall = 0) (z : A) (t x : ℝ) (hxI : x ∈ Icc (W.lower n) (W.upper n)) :
    let J := chartC12FamilyOfGenerator W R D n F Ft Fx hF hFt hFx ht hx hDiff hGen hWall
    (J.jets z).time t x = Ft z t x ∧ (J.jets z).space t x 1 = Fx z t x ∧
      (J.jets z).hessian t x 1 1 = oneWallSecondJet a b Ft Fx z t x := by
  cases isLower
  · change x ∈ Icc (W.cutoff n) wall at hxI
    simp only [chartC12FamilyOfGenerator,oneWall_upperC12JointFamilyOfGenerator,
      upperNeumannEvenJointFamily,C12JointFamilyOn.mono,C12JointFamilyOn.comp_space_linear,
      C12JetsOn.mono,C12JetsOn.comp_space_linear,lowerNeumannEvenJointFamily,lowerNeumannEvenJets,
      lowerNeumannEven,lowerNeumannOdd]
    simp [lowerNeumannArgument_of_le (neg_le_neg hxI.2),neg_le_neg hxI.2]
  · change x ∈ Icc wall (W.cutoff n) at hxI
    simp only [chartC12FamilyOfGenerator,oneWall_lowerC12JointFamilyOfGenerator,
      lowerNeumannEvenJointFamily,lowerNeumannEvenJets,lowerNeumannEven,
      ]
    simp [lowerNeumannOdd_of_le _ hxI.1,lowerNeumannArgument_of_le hxI.1]

private theorem exists_chartC12FamilyOfGenerator
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall) (n : ℕ)
    (F Ft Fx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc (W.lower n) (W.upper n)) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n), HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n),
      HasDerivWithinAt (F z t) (Fx z t x) (Icc (W.lower n) (W.upper n)) x)
    (hDiff : ∀ z t, t ∈ T → DifferentiableOn ℝ (Fx z t) I)
    (hGen : ∀ z t, t ∈ T → ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x)
    (hWall : ∀ z t, t ∈ T → Fx z t wall = 0) :
    ∃ J : C12JointFamilyOn (T ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun z t x => F z t (oneWallRegularArgument isLower wall x)),
      (∀ z t, t ∈ T → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
      (∀ z t, t ∈ T → (J.jets z).space t wall 1 = 0) := by
  let J := chartC12FamilyOfGenerator W R D n F Ft Fx hF hFt hFx ht hx hDiff hGen hWall
  have hJ := chartC12FamilyOfGenerator_physicalJets W R D n F Ft Fx hF hFt hFx ht hx hDiff hGen hWall
  refine ⟨J,?_,?_⟩
  · intro z t htT x hxI
    rcases hJ z t x hxI with ⟨h0,h1,h2⟩
    rw [h0,h1,h2]
    exact (oneWallSecondJet_generator R D (W.chart_subset n) Ft Fx z t hxI).symm
  · intro z t htT
    have he : wall ∈ Icc (W.lower n) (W.upper n) := by
      cases isLower
      · exact ⟨(W.wall_gap n).le,le_rfl⟩
      · exact ⟨le_rfl,(W.wall_gap n).le⟩
    exact (hJ z t wall he).2.1.trans (hWall z t htT)

private theorem interior_generator_transport
    {A : Type*} [TopologicalSpace A] {a b : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (F Ft Fx : A → ℝ → ℝ → ℝ)
    (J : C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ I) F)
    (hGen : ∀ z t x, (t,x) ∈ Ioi (0 : ℝ) ×ˢ I →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1)
    (ht : ∀ z t, 0 < t → ∀ x ∈ I, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, 0 < t → ∀ x ∈ I, HasDerivAt (F z t) (Fx z t x) x) :
    ∀ z t, 0 < t → DifferentiableOn ℝ (Fx z t) I ∧
      ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x := by
  intro z t ht0
  have hSecond (x : ℝ) (hxI : x ∈ I) :
      HasDerivAt (Fx z t) ((J.jets z).hessian t x 1 1) x := by
    apply ((J.jets z).scalar_hasDerivAt_second (isOpen_Ioi.prod hI) ⟨ht0,hxI⟩).congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds hxI] with y hy
    exact (hx z t ht0 y hy).deriv.symm
  refine ⟨fun x hx => (hSecond x hx).differentiableAt.differentiableWithinAt,fun x hxI => ?_⟩
  have hTime := ((J.jets z).hasDerivAt_time t x ⟨ht0,hxI⟩).unique (ht z t ht0 x hxI)
  have hFirst := ((J.jets z).scalar_hasDerivAt_space ⟨ht0,hxI⟩).unique (hx z t ht0 x hxI)
  rw [(hSecond x hxI).deriv,← hFirst,← hTime]
  exact (hGen z t x ⟨ht0,hxI⟩).symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
set_option maxHeartbeats 1200000 in
/-- Actual A entries admit the regular-wall joint C(1,2) even extension
once their genuine physical time-jet witness has been produced. -/
theorem exists_averagedDensity_joint_regular_backward_jets_of_timeJet
    (u v : I) (huv : u.val < v.val)
    (dt : ℝ → ℝ → I → ℝ)
    (hdt : ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ univ)))
    (hTime : ∀ t > 0, ∀ x ∈ insert wall I, ∀ y : I,
      HasDerivAt (fun s => F.averagedDensity G hNull R D L hb hρ hNoise hc hk s.toNNReal u v x y.val)
        (dt t x y) t) (n : ℕ) :
    ∃ J : C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun y : I => fun t x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
        t.toNNReal u v (oneWallRegularArgument isLower wall x) y.val),
      (∀ y t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + b x * (J.jets y).space t x 1) ∧
      (∀ y t, 0 < t → (J.jets y).space t wall 1 = 0) := by
  let A (y : I) (t x : ℝ) := F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v x y.val
  let At (y : I) (t x : ℝ) := dt t x y
  let Ax (y : I) (t x : ℝ) := deriv (A y t) x
  let Dom := Ioi (0 : ℝ) ×ˢ Icc (W.lower n) (W.upper n)
  let e (q : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2.val)
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hMap : MapsTo e (Dom ×ˢ univ) (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) :=
    fun q hq => ⟨hq.1.1,W.chart_subset_state n hq.1.2,q.2.property⟩
  have hA : ContinuousOn (fun q : (ℝ × ℝ) × I => A q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    (F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).comp
      he.continuousOn hMap
  have hAx : ContinuousOn (fun q : (ℝ × ℝ) × I => Ax q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    (F.averagedDensity_start_deriv_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd).comp he.continuousOn hMap
  have hAt : ContinuousOn (fun q : (ℝ × ℝ) × I => At q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    hdt.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1.1,W.chart_subset_state n hq.1.2,mem_univ _⟩)
  have hFirst (y : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ insert wall I) :
      HasDerivAt (A y t) (Ax y t x) x := by
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v y huv (Real.toNNReal_pos.mpr ht)).differentiableAt.hasDerivAt
    · exact (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
        (Real.toNNReal_pos.mpr ht) u v ⟨x,hx⟩ y huv).differentiableAt.hasDerivAt
  obtain ⟨J,hGen⟩ := F.exists_averagedDensity_joint_backward_jets_oneWall G R hNull hc hk D L hb hρ hNoise
    q₀.property hEnd u v huv
  have hInt := interior_generator_transport R.isOpen A At Ax J hGen
    (fun y t ht x hx => hTime t ht x (mem_insert_of_mem wall hx) y)
    (fun y t ht x hx => hFirst y t ht x (mem_insert_of_mem wall hx))
  exact exists_chartC12FamilyOfGenerator W R D n A At Ax hA hAt hAx
    (fun y t ht x hx => hTime t ht x (W.chart_subset_state n hx) y)
    (fun y t ht x hx => (hFirst y t ht x (W.chart_subset_state n hx)).hasDerivWithinAt)
    (fun y t ht => (hInt y t ht).1) (fun y t ht => (hInt y t ht).2)
    (fun y t ht => (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v y huv (Real.toNNReal_pos.mpr ht)).deriv)

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
set_option maxHeartbeats 1200000 in
/-- Actual B entries admit the regular-wall joint C(1,2) even extension
once their genuine physical time-jet witness has been produced. -/
theorem exists_absorbedRealCDF_joint_regular_backward_jets_of_timeJet
    (dt : ℝ → ℝ → I → ℝ)
    (hdt : ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ univ)))
    (hTime : ∀ t > 0, ∀ x ∈ insert wall I, ∀ y : I,
      HasDerivAt (fun s => F.absorbedRealCDF s.toNNReal x y.val) (dt t x y) t)
    (n : ℕ) :
    ∃ J : C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun y : I => fun t x => F.absorbedRealCDF t.toNNReal
        (oneWallRegularArgument isLower wall x) y.val),
      (∀ y t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + b x * (J.jets y).space t x 1) ∧
      (∀ y t, 0 < t → (J.jets y).space t wall 1 = 0) := by
  obtain ⟨d,hd,hFirst,hWall⟩ := F.exists_absorbedRealCDF_joint_firstJet_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd
  let A (y : I) (t x : ℝ) := F.absorbedRealCDF t.toNNReal x y.val
  let At (y : I) (t x : ℝ) := dt t x y
  let Ax (y : I) (t x : ℝ) := d t x y.val
  let Dom := Ioi (0 : ℝ) ×ˢ Icc (W.lower n) (W.upper n)
  let e (q : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2.val)
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hMap : MapsTo e (Dom ×ˢ univ) (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) :=
    fun q hq => ⟨hq.1.1,W.chart_subset_state n hq.1.2,q.2.property⟩
  have hA : ContinuousOn (fun q : (ℝ × ℝ) × I => A q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    (F.absorbedRealCDF_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise q₀ hEnd).comp
      he.continuousOn hMap
  have hAx : ContinuousOn (fun q : (ℝ × ℝ) × I => Ax q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    hd.comp he.continuousOn hMap
  have hAt : ContinuousOn (fun q : (ℝ × ℝ) × I => At q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    hdt.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1.1,W.chart_subset_state n hq.1.2,mem_univ _⟩)
  have hFirstI (y : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (A y t) (Ax y t x) x :=
    (hFirst t ht x (mem_insert_of_mem wall hx) y.val y.property).hasDerivAt
      (mem_of_superset (R.isOpen.mem_nhds hx) (subset_insert wall I))
  obtain ⟨J,hGen⟩ := F.exists_absorbedRealCDF_joint_backward_jets_oneWall
    G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
  have hInt := interior_generator_transport R.isOpen A At Ax J hGen
    (fun y t ht x hx => hTime t ht x (mem_insert_of_mem wall hx) y)
    hFirstI
  exact exists_chartC12FamilyOfGenerator W R D n A At Ax hA hAt hAx
    (fun y t ht x hx => hTime t ht x (W.chart_subset_state n hx) y)
    (fun y t ht x hx => (hFirst t ht x (W.chart_subset_state n hx) y.val y.property).mono
      (W.chart_subset_state n))
    (fun y t ht => (hInt y t ht).1) (fun y t ht => (hInt y t ht).2)
    (fun y t ht => hWall t ht y.val y.property)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
