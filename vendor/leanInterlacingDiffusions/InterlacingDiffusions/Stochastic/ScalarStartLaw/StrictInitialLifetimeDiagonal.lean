module

public import InterlacingDiffusions.Kernel.FiniteSubprobabilityInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelInitial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
import Mathlib.Tactic

/-! The literal product of the scalar and dual killed rows has the
strict initial diagonal approximate identity under (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "hkdual" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "pd" => actualLifetimeRegularDensity G R.dual hNull hc hkdual

theorem lifetime_kernel_real_ball_tendsto_one_of_tendsto
    {T : Type*} {L : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hξ : Tendsto ξ L (𝓝 x)) (hτ : Tendsto τ L (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (F.kernel R (ξ t,τ t)).real (Metric.ball x.val δ)) L (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hJoint : ∀ᶠ w : I × ℝ≥0 in 𝓝 (x,0),
      1-ε < (F.kernel R w).real (Metric.ball x.val δ) :=
    F.eventually_one_sub_lt_kernel_real_of_open R x Metric.isOpen_ball (Metric.mem_ball_self hδ) hε
  filter_upwards [(hξ.prodMk_nhds hτ).eventually hJoint] with t ht
  have ht' : 1-ε < (F.kernel R (ξ t,τ t)).real (Metric.ball x.val δ) := ht
  have hMass : (F.kernel R (ξ t,τ t)).real (Metric.ball x.val δ) ≤ 1 := by
    have hLe := (measure_mono (μ := F.kernel R (ξ t,τ t)) (subset_univ (Metric.ball x.val δ))).trans
      (F.kernel_mass_le_one R (ξ t,τ t))
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hLe
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hMass)]
  linarith only [ht']

/-- The exact diagonal test integral converges with the starts and time
jointly tending to a fixed interior starting configuration and zero. -/
theorem tendsto_actualLifetimeBlock_rank_diagonal_of_tendsto
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠ t in L, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) L (𝓝 (y j)))
    (W : Set (Fin m → ℝ)) (hW : MeasurableSet W)
    (hWz : W ∈ 𝓝 (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f)
    (hfz : ContinuousAt f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, |f v| ≤ C) :
    Tendsto (fun t => ∫ w in W, f w*
      ((∏ i, p (τ t) (ξ t i).val (w (rnk.symm (.inl i))))*
        (∏ j, pd (τ t) (η t j).val (w (rnk.symm (.inr j))))) ∂
        Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      L (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let z := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let μ (t : T) (i : Fin m) : Measure ℝ :=
    Sum.elim (fun j => F.kernel R (ξ t j,τ t)) (fun j => G.kernel R.dual (η t j,τ t)) (rnk i)
  let d (t : T) (i : Fin m) : ℝ → ℝ :=
    Sum.elim (fun j => p (τ t) (ξ t j).val) (fun j => pd (τ t) (η t j).val) (rnk i)
  have hMass (t : T) (i : Fin m) : μ t i univ ≤ 1 := by
    rcases h : rnk i with j|j
    · simpa only [μ,h,Sum.elim_inl] using F.kernel_mass_le_one R (ξ t j,τ t)
    · simpa only [μ,h,Sum.elim_inr] using G.kernel_mass_le_one R.dual (η t j,τ t)
  have hBall (i : Fin m) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t => (μ t i).real (Metric.ball (z i) δ)) L (𝓝 1) := by
    rcases h : rnk i with j|j
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inl] using
        lifetime_kernel_real_ball_tendsto_one_of_tendsto F R (hξ j) hτ hδ
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inr] using
        lifetime_kernel_real_ball_tendsto_one_of_tendsto G R.dual (hη j) hτ hδ
  have hDensity : ∀ᶠ t in L, ∀ i,
      μ t i = volume.withDensity (fun w => ENNReal.ofReal (d t i w)) := by
    filter_upwards [hPos] with t ht
    intro i
    rcases h : rnk i with j|j
    · simpa only [μ,d,h,Sum.elim_inl] using
        ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 (ξ t j)).2
    · simpa only [μ,d,h,Sum.elim_inr] using
        ((actualLifetimeRegularDensity_properties G R.dual hNull hc hkdual ht).1 (η t j)).2
  have hM : ∀ᶠ t in L, ∀ i, Measurable (d t i) := by
    filter_upwards [hPos] with t ht
    intro i
    rcases h : rnk i with j|j
    · simpa only [d,h,Sum.elim_inl,Function.comp_def] using
        (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
          (measurable_const.prodMk measurable_id : Measurable (fun w : ℝ => ((ξ t j,⟨τ t,ht⟩),w)))
    · simpa only [d,h,Sum.elim_inr,Function.comp_def] using
        (actualLifetimeRegularDensity_measurable G R.dual hNull hc hkdual).comp
          (measurable_const.prodMk measurable_id : Measurable (fun w : ℝ => ((η t j,⟨τ t,ht⟩),w)))
  have hN : ∀ᶠ t in L, ∀ i w, 0 ≤ d t i w := by
    filter_upwards [hPos] with t ht
    intro i w
    rcases h : rnk i with j|j
    · simpa only [d,h,Sum.elim_inl] using
        (actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 (ξ t j) w
    · simpa only [d,h,Sum.elim_inr] using
        (actualLifetimeRegularDensity_properties G R.dual hNull hc hkdual ht).2.1 (η t j) w
  have hLimit := tendsto_diagonal_density_integral_of_subprobability μ d z hMass hBall
    hDensity hM hN W hW hWz f hf hfz hC hb
  apply hLimit.congr'
  apply Eventually.of_forall
  intro t
  have hProd (w : Fin m → ℝ) : (∏ i, d t i (w i)) =
      (∏ i, p (τ t) (ξ t i).val (w (rnk.symm (.inl i))))*
        (∏ j, pd (τ t) (η t j).val (w (rnk.symm (.inr j)))) := by
    calc
      _ = ∏ i : Fin nx ⊕ Fin ny,
          Sum.elim (fun j => p (τ t) (ξ t j).val) (fun j => pd (τ t) (η t j).val) i (w (rnk.symm i)) :=
        Fintype.prod_equiv rnk _ _ (fun i => by simp [d])
      _ = _ := by rw [Fintype.prod_sum_type]; rfl
  simp_rw [hProd]

theorem lifetime_kernel_real_ball_tendsto_one
    (x : I) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ≥0 => (F.kernel R (x,t)).real (Metric.ball x.val δ))
      (𝓝 (0 : ℝ≥0)) (𝓝 1) :=
  lifetime_kernel_real_ball_tendsto_one_of_tendsto F R tendsto_const_nhds tendsto_id hδ

/-- Strict initial diagonal convergence for any actual source rank
enumeration. The test is integrated against the literal product of the
A and D diagonal entries on an arbitrary terminal neighbourhood. -/
theorem tendsto_actualLifetimeBlock_rank_diagonal
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (W : Set (Fin m → ℝ)) (hW : MeasurableSet W) (hWz : W ∈ 𝓝 (Sum.elim x y ∘ rnk))
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f) (hfz : ContinuousAt f (Sum.elim x y ∘ rnk))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, |f v| ≤ C) :
    Tendsto (fun t : ℝ≥0 => ∫ w in W, f w*
      ((∏ i, p t (x i) (w (rnk.symm (.inl i))))*(∏ j, pd t (y j) (w (rnk.symm (.inr j))))) ∂
        Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f (Sum.elim x y ∘ rnk))) := by
  let X (i : Fin nx) : I := ⟨x i,hx i⟩
  let Y (i : Fin ny) : I := ⟨y i,hy i⟩
  exact tendsto_actualLifetimeBlock_rank_diagonal_of_tendsto F G R hNull hc hk
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin rnk X Y
    (fun _ => X) (fun _ => Y) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    W hW hWz f hf hfz hC hb

end InterlacingDiffusions.Stochastic.ScalarStartLaw
