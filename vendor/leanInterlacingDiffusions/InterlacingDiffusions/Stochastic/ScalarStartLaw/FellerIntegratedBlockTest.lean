module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockJointJets
public import InterlacingDiffusions.Analysis.C12IntegratedBlockBoundary
public import InterlacingDiffusions.Stochastic.C12KilledCollisionLimit

/-! The tested actual backward block is continuous on its interior
positive-time domain, including reflecting faces. Along an interior
compact trace it tends to zero when a dual gap collapses, even if the
reflected coordinates have no individual terminal values. -/

@[expose] public section
noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {A : Type*} [MeasurableSpace A] {nx ny : ℕ}
  (μ : Measure A) (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)
local notation "xpR" => (fun z j => (xp z j).val)
local notation "ypR" => (fun z j => (yp z j).val)

/-- Test the literal scalar block at remaining time `θ-s`. -/
def actualFellerBlockTest (f : A → ℝ) (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) : ℝ :=
  ∫ z, f z * C12Block.test rank p cdf phat mhat (xpR z) (ypR z) (θ-s) w ∂μ

/-- Collision of two dual coordinates gives exactly zero, including at
a boundary of the strict interlacing chamber. -/
theorem actualFellerBlockTest_eq_zero_of_collision (f : A → ℝ) (θ s : ℝ)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (i j : Fin ny) (hij : i ≠ j) (h : w (.inr i) = w (.inr j)) :
    actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ s w = 0 := by
  have hw : Sum.elim (fun i => w (.inl i)) (fun j => w (.inr j)) = w :=
    funext fun i => by cases i <;> rfl
  rw [← hw]
  exact C12IntegratedBlock.y_collision_testAction μ rank p cdf phat mhat xpR ypR f θ s
    (fun i => w (.inl i)) (fun j => w (.inr j)) i j hij h

variable [MetricSpace A] [CompactSpace A] [BorelSpace A] [IsFiniteMeasure μ]
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)

include hxp hyp hv hLower hUpper in
theorem continuousOn_actualFellerBlockTest (f : A → ℝ) (hf : Continuous f) (θ : ℝ) :
    ContinuousOn (Function.uncurry (actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ))
      (C12IntegratedBlock.domain (fun _ => D₀) θ) := by
  obtain ⟨J,_,hJ⟩ := exists_actualFellerIntegratedBlock_continuousFamily
    F G R hNull hc hk hv hLower hUpper rank xp yp hxp hyp
  exact C12IntegratedBlock.continuousOn_test_action μ rank p cdf phat mhat xpR ypR
    (fun _ => D₀) (fun _ => isOpen_Ioi.prod R.isOpen) J θ (hJ θ) f hf

include hxp hyp hv hLower hUpper in
theorem tendsto_actualFellerBlockTest_zero_of_compact_collision_gap
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ)
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J) (hKθ : K ⊆ Iio θ) (hJI : J ⊆ I)
    (i j : Fin ny) (hij : i ≠ j)
    (s : ℕ → ℝ) (w : ℕ → ((Fin nx ⊕ Fin ny) → ℝ))
    (hTrace : ∀ᶠ n in atTop, s n ∈ K ∧ ∀ l, w n l ∈ J)
    (hGap : Tendsto (fun n => dist (w n (.inr i)) (w n (.inr j))) atTop (𝓝 0)) :
    Tendsto (fun n => actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ (s n) (w n))
      atTop (𝓝 0) := by
  apply tendsto_zero_of_compact_collision_gap hK hJ _ _ (.inr i) (.inr j)
    (fun h => hij (Sum.inr.inj h)) _ s w hTrace hGap
  · apply (continuousOn_actualFellerBlockTest F G R hNull hc hk μ rank xp yp hxp hyp
      hv hLower hUpper f hf θ).mono
    intro q hq
    have hs : 0 < θ-q.1 := sub_pos.mpr (hKθ hq.1)
    exact ⟨hs,fun l => ⟨hs,hJI (hq.2 l (mem_univ _))⟩⟩
  · intro r _ x _ hx
    exact actualFellerBlockTest_eq_zero_of_collision F G R hNull hc hk μ rank xp yp
      f θ r x i j hij hx


include hxp hyp hv hLower hUpper in
/-- Each live cutoff approaches the actual observation. At an interior Y
collision only the collapsing gap is needed. This passage to the limit
does not require the stopped reflected coordinates to converge on
killed paths. -/
theorem actualFellerBlockTest_killed_of_collision_cutoffs
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (Z : ℝ≥0 → Ω' → ((Fin nx ⊕ Fin ny) → ℝ)) (z₀ : (Fin nx ⊕ Fin ny) → ℝ)
    (τ : Ω' → WithTop ℝ) (ρ : ℕ → Ω' → ℝ≥0)
    (hStart : ∀ᵐ ω ∂P', Z 0 ω = z₀)
    (hCut : ∀ᵐ ω ∂P', ∀ n, ρ n ω ≤ T)
    (hLive : ∀ᵐ ω ∂P', (T : WithTop ℝ) < τ ω →
      Tendsto (fun n => ρ n ω) atTop (𝓝 T) ∧
      Tendsto (fun n => Z (ρ n ω) ω) atTop (𝓝 (Z T ω)) ∧ ∀ i, Z T ω i ∈ I)
    (hCollision : ∀ᵐ ω ∂P', ¬ (T : WithTop ℝ) < τ ω →
      ∃ J ⊆ I, IsCompact J ∧ (∀ᶠ n in atTop, ∀ i, Z (ρ n ω) ω i ∈ J) ∧
        ∃ i j : Fin ny, i ≠ j ∧
          Tendsto (fun n => dist (Z (ρ n ω) ω (.inr i)) (Z (ρ n ω) ω (.inr j))) atTop (𝓝 0))
    (bound : Ω' → ℝ) (hBoundInt : Integrable bound P') :
    let Q := actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ
    (∀ n, Integrable (fun ω => Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω)) P' ∧
      (∫ ω, Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω) ∂P') = 0) →
    (∀ n, ∀ᵐ ω ∂P', ‖Q (ρ n ω) (Z (ρ n ω) ω)‖ ≤ bound ω) →
    Integrable (killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T) P' ∧
      (∫ ω, killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T ω ∂P') = Q 0 z₀ := by
  intro Q hMean hBound
  refine stopped_means_eq_of_dominated_path_limit Z Q z₀ ρ _ hStart hMean ?_ bound hBoundInt hBound
  filter_upwards [hCut,hLive,hCollision] with ω hcut hlive hcoll
  by_cases hτ : (T : WithTop ℝ) < τ ω
  · obtain ⟨hρ,hZ,hI⟩ := hlive hτ
    let U := C12IntegratedBlock.domain (fun _ : Fin nx ⊕ Fin ny => D₀) θ
    have hU : IsOpen U := C12IntegratedBlock.isOpen_domain _ (fun _ => isOpen_Ioi.prod R.isOpen) _
    have hTU : ((T : ℝ),Z T ω) ∈ U := ⟨sub_pos.mpr hTθ,fun i => ⟨sub_pos.mpr hTθ,hI i⟩⟩
    have hPair : Tendsto (fun n => (((ρ n ω : ℝ≥0) : ℝ),Z (ρ n ω) ω)) atTop (𝓝 ((T : ℝ),Z T ω)) :=
      (continuous_subtype_val.tendsto T |>.comp hρ).prodMk_nhds hZ
    have hCont := (continuousOn_actualFellerBlockTest F G R hNull hc hk μ rank xp yp hxp hyp
      hv hLower hUpper f hf θ).continuousAt (hU.mem_nhds hTU)
    simpa only [killedTerminalTest,ite_eq_left hτ,Real.toNNReal_coe,Function.comp_def,Function.uncurry]
      using hCont.tendsto.comp hPair
  · obtain ⟨J,hJI,hJ,hTr,i,j,hij,hGap⟩ := hcoll hτ
    have hC : Icc 0 (T : ℝ) ⊆ Iio θ := fun _ hs => hs.2.trans_lt hTθ
    have hRange : ∀ᶠ n in atTop, ((ρ n ω : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) ∧
        ∀ l, Z (ρ n ω) ω l ∈ J := by
      filter_upwards [hTr] with n hn
      exact ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hcut n)⟩,hn⟩
    have hg := tendsto_actualFellerBlockTest_zero_of_compact_collision_gap
      F G R hNull hc hk μ rank xp yp hxp hyp hv hLower hUpper f hf θ isCompact_Icc hJ hC hJI
      i j hij (fun n => ρ n ω) (fun n => Z (ρ n ω) ω) hRange hGap
    simpa only [killedTerminalTest,ite_eq_right hτ] using hg

end InterlacingDiffusions.Stochastic.ScalarStartLaw
