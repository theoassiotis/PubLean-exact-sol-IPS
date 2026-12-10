module

public import InfiniteDyson.BrownianTerminal
public import InfiniteDyson.FiniteDysonInputs
public import InfiniteDyson.FiniteItoProducts
public import InfiniteDyson.ProgressiveVersions
public import InfiniteDyson.ContinuousOptionalStopping
public import InfiniteDyson.StieltjesMartingaleLimit
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefix

/-! Stopped backward tests along the finite Dyson SDE (1.1). This is the
stochastic step of the transition identity used in Proposition 2.21 of
Assiotis–Li. The actual time-dependent Itô formula is used with zero
finite-variation regulators. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson

/-- Dyson's reciprocal drift in a finite row indexed by an arbitrary finite
type. The diagonal term vanishes in the sum. -/
def finiteVectorDrift {ι : Type*} [Fintype ι] (y : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, (y i - y j)⁻¹

theorem finiteVectorDrift_eq_finiteDrift {ι : Type*} [Fintype ι]
    {I : Finset ℤ} (e : ι ≃ I) (y : ℤ → ℝ) (i : ι) :
    finiteVectorDrift (fun j => y (e j)) i = finiteDrift I y (e i) := by
  classical
  unfold finiteVectorDrift finiteDrift
  calc
    _ = ∑ j : I, (y (e i) - y j)⁻¹ := Equiv.sum_comp e _
    _ = ∑ j ∈ I, (y (e i) - y j)⁻¹ :=
      Finset.sum_coe_sort I (fun j => (y (e i) - y j)⁻¹)
    _ = _ := by
      rw [← Finset.sum_erase_add _ (fun j => (y (e i) - y j)⁻¹) (e i).property]
      simp

/-- The generator on time and active spatial coordinates. -/
def finiteDysonBackwardGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f)
    (β r : ℝ) (y : ι → ℝ) : ℝ :=
  J.time r y + (∑ i, J.partial i r y * (β / 2 * finiteVectorDrift y i)) +
    (1 / 2 : ℝ) * ∑ i, J.secondPartial i i r y

section

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

/-- The actual stopped-test stochastic representation on any compact
space-time prefix in the open jet domain. -/
theorem FiniteDysonSolution.exists_c12_martingale_of_zero_generator_on_prefix
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : ι ≃ I) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f)
    (hgen : ∀ r y, (r, y) ∈ U → finiteDysonBackwardGenerator J β r y = 0)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : Ω → Time)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ), fun i => X (e i) r ω) ∈ C) :
    ∃ M : Time → Ω → ℝ, Martingale M ℱ P ∧ IsStronglyProgressive ℱ M ∧
      (∀ᵐ ω ∂P, Continuous (fun r => M r ω)) ∧
      ∀ᵐ ω ∂P, ∀ r ≤ ρ ω,
        f r (fun i => X (e i) r ω) - f 0 (fun i => X (e i) 0 ω) = M r ω := by
  classical
  obtain ⟨E⟩ := J.exists_extension hU hC hCU
  obtain ⟨D₁, D₂, hD₁, hD₂⟩ := E.bounded_partials
  let Y : Time → Ω → ι → ℝ := fun r ω i => X (e i) r ω
  let a : Time → Ω → ι → ℝ := fun r ω i => β / 2 *
    finiteDrift I (fun j => X j r ω) (e i)
  let K : Time → Ω → ι → ℝ := fun _ _ _ => 1
  let Q : ι → Ω → StieltjesFunction Time := fun _ _ => StieltjesFunction.const Time 0
  let W : ι → Time → Ω → ℝ := fun i => B (e i)
  have hW (i : ι) : IsBrownianReal (W i) P := (hB.1 (e i)).1
  have hWa (i : ι) : StronglyAdapted ℱ (W i) := hB.stronglyAdapted (e i)
  have hbase := hB.finite_driver_inputs I
  have hind (i : ι) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => W i t ω - W i s ω) inferInstance) (ℱ s) P :=
    hbase.2.2.1 (e i) s t hst
  have hcross (i j : ι) (hij : i ≠ j) (s t : Time) (hst : s ≤ t) :
      IndepFun (fun ω => W i t ω - W i s ω) (fun ω => W j t ω - W j s ω) P :=
    hbase.2.2.2.1 (e i) (e j) (fun h => hij (e.injective h)) s t hst
  have hjoint (i j : ι) (hij : i ≠ j) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap
        (fun ω => (W i t ω - W i s ω, W j t ω - W j s ω)) inferInstance) (ℱ s) P :=
    hbase.2.2.2.2 (e i) (e j) (fun h => hij (e.injective h)) s t hst
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    have hi (i : ι) := (hX.stronglyAdapted (e i).property) t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [hX.2] with ω hω
    exact continuous_pi fun i => hω.1 _ (e i).property
  have ha (i : ι) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    hX.ae_intervalIntegrable_drift.mono fun _ h => h _ (e i).property
  have hKa (i : ι) : StronglyAdapted ℱ (fun r ω => K r ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : ι) : ∀ᵐ ω ∂P, Continuous (fun r => K r ω i) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i : ι) : ∀ᵐ ω ∂P, ∀ r, ‖K r ω i‖ ≤ ((fun _ : ι => (1 : NNReal)) i : ℝ) :=
    Eventually.of_forall fun _ _ => by simp [K]
  have hQc (i : ι) : ∀ᵐ ω ∂P, Continuous (Q i ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hYI (i : ι) (T : Time) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun r ω => K r ω i) T ∧
      (fun ω => Y T ω i - Y 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) -
        (Q i ω T - Q i ω T)) =ᵐ[P]
        itoTerminalIsometry (hW i).toIsPreBrownianReal ℱ (hWa i) (hind i) H := by
    obtain ⟨H, hH, hW⟩ := exists_brownian_terminal_one
      (hW i).toIsPreBrownianReal ℱ (hWa i) (hind i) T
    refine ⟨H, hH, ?_⟩
    apply Filter.EventuallyEq.trans _ hW
    filter_upwards [hX.ae_drift_residual_Ioc] with ω ho
    simpa only [Y, a, W, sub_self, sub_zero] using ho _ (e i).property T
  obtain ⟨A, hA, hformula⟩ := timeDependent_ito_C12_bounded_finiteVariation_continuous
    W hW ℱ hWa hind hcross hjoint Y a K hYa hYc ha hKa hKc _ hKb Q Q hQc hQc hYI
    E.value E.jets D₁ D₂
    (Eventually.of_forall fun ω r i => hD₁ r (Y r ω) i)
    (Eventually.of_forall fun ω r i j => hD₂ r (Y r ω) i j)
  have hF : C12PrefixFormula P E.value E.jets Y a K Q Q A := hformula
  have hcontact (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂(Q i ω).measure.restrict (Iic (ρ ω)),
      Y t ω i = Y t ω i + 1 := by
    exact Eventually.of_forall fun _ => by simp [Q, StieltjesFunction.measure_const]
  have hnoContact : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ∀ i : ι,
      Y r ω i = Y r ω i + 1 → E.jets.partial i r (Y r ω) = 0 := by
    exact Eventually.of_forall fun ω r _ i hi => by linarith
  have htraceE : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ), Y r ω) ∈ E.neighborhood :=
    htrace.mono fun _ hω r hr => E.subset_neighborhood (hω r hr)
  have hgenE : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω,
      c12PrefixGenerator E.jets (a r ω) (K r ω) r (Y r ω) = 0 := by
    filter_upwards [htraceE] with ω ht r hr
    have hp := ht r hr
    have ht' := E.eqOn_time hp
    have hs (i : ι) := congrArg (fun f : (ι → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) (E.eqOn_space hp)
    have hh (i : ι) := congrArg (fun f : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) =>
      f (Pi.single i 1) (Pi.single i 1)) (E.eqOn_hessian hp)
    change E.jets.time r (Y r ω) = J.time r (Y r ω) at ht'
    have hsp (i : ι) : E.jets.partial i r (Y r ω) = J.partial i r (Y r ω) := hs i
    have hhp (i : ι) : E.jets.secondPartial i i r (Y r ω) = J.secondPartial i i r (Y r ω) := hh i
    simp only [c12PrefixGenerator, K, one_pow, mul_one, ht', hsp, hhp, a,
      ← finiteVectorDrift_eq_finiteDrift e (fun j => X j r ω)]
    exact hgen _ _ (E.neighborhood_subset hp)
  have hb := c12_reflected_prefix_backward_of_formula E.jets Y a K A Q Q hF hYc ha hKc
    ρ (fun r ω i => Y r ω i + 1) (fun r ω i => Y r ω i + 1)
    hcontact hcontact hnoContact hnoContact hgenE
  let M₀ : Time → Ω → ℝ := fun t ω => ∑ i, A i t ω
  have hm : Martingale M₀ ℱ P := martingale_finset_sum ℱ A Finset.univ fun i _ => (hA i).2.1
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => M₀ t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hA i).2.2.1)] with ω hω
    exact continuous_finsetSum _ (fun i _ => hω i)
  obtain ⟨M, hp, hm, hc, he⟩ := exists_stronglyProgressive_martingale_version ℱ M₀ hm hc
  refine ⟨M, hm, hp, hc, ?_⟩
  filter_upwards [hb, he, htraceE] with ω hbω heω hω r hr
  have h1 : E.value r (Y r ω) = f r (Y r ω) := E.eqOn_value (hω r hr)
  have h0 : E.value 0 (Y 0 ω) = f 0 (Y 0 ω) := E.eqOn_value (hω 0 bot_le)
  rw [heω r, ← h1, ← h0]
  exact hbω r hr

/-- Truncate a possibly infinite stopping time at a deterministic horizon. -/
def capStoppingTime (H : Time) (τ : WithTop Time) : Time :=
  (min (H : WithTop Time) τ).untopA

@[simp] theorem coe_capStoppingTime (H : Time) (τ : WithTop Time) :
    (capStoppingTime H τ : WithTop Time) = min (H : WithTop Time) τ := by
  obtain ⟨r, he⟩ := WithTop.ne_top_iff_exists.mp (show min (H : WithTop Time) τ ≠ ⊤ from
    ne_of_lt ((min_le_left _ _).trans_lt (WithTop.coe_lt_top H)))
  rw [capStoppingTime, ← he, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

theorem capStoppingTime_le (H : Time) (τ : WithTop Time) : capStoppingTime H τ ≤ H := by
  exact WithTop.coe_le_coe.mp (by rw [coe_capStoppingTime]; exact min_le_left _ _)

theorem coe_capStoppingTime_le (H : Time) (τ : WithTop Time) :
    (capStoppingTime H τ : WithTop Time) ≤ τ := by
  rw [coe_capStoppingTime]
  exact min_le_right _ _

@[simp] theorem capStoppingTime_of_le {H : Time} {τ : WithTop Time} (h : ↑H ≤ τ) :
    capStoppingTime H τ = H := by
  rw [capStoppingTime, min_eq_left h, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- Compact stopped tests converge to the original bounded backward test.
The stopped martingales and the limit use the original filtration. -/
theorem FiniteDysonSolution.martingale_c12_of_compact_exhaustion
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : ι ≃ I) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f) (hf : Measurable (uncurry f))
    (hgen : ∀ r y, (r, y) ∈ U → finiteDysonBackwardGenerator J β r y = 0)
    (H : Time) (D : ℝ≥0) (hbound : ∀ p ∈ U, ‖uncurry f p‖ ≤ (D : ℝ))
    (τ : ℕ → Ω → WithTop Time) (hτ : ∀ n, IsStoppingTime ℱ (τ n))
    (C : ℕ → Set (ℝ × (ι → ℝ))) (hC : ∀ n, IsCompact (C n)) (hCU : ∀ n, C n ⊆ U)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ r ≤ capStoppingTime H (τ n ω),
      ((r : ℝ), fun i => X (e i) r ω) ∈ C n)
    (hexhaust : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (H : WithTop Time) ≤ τ n ω) :
    Martingale (fun t ω => f (min t H : Time) (fun i => X (e i) (min t H) ω) -
      f 0 (fun i => X (e i) 0 ω)) ℱ P := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Time → Ω → ℝ, ∀ n,
      Martingale (M n) ℱ P ∧ IsStronglyProgressive ℱ (M n) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M n t ω)) ∧
      ∀ᵐ ω ∂P, ∀ r ≤ capStoppingTime H (τ n ω),
        f r (fun i => X (e i) r ω) - f 0 (fun i => X (e i) 0 ω) = M n r ω := by
    exact Classical.axiomOfChoice fun n =>
      hX.exists_c12_martingale_of_zero_generator_on_prefix hB e hU J hgen
        (C n) (hC n) (hCU n) (fun ω => capStoppingTime H (τ n ω)) (htrace n)
  let κ (n : ℕ) (ω : Ω) := min (H : WithTop Time) (τ n ω)
  let Mstop (n : ℕ) := stoppedProcess (M n) (κ n)
  have hMstop (n : ℕ) : Martingale (Mstop n) ℱ P :=
    continuous_martingale_stoppedProcess ℱ (M n) (hM n).1 (hM n).2.2.1 (hM n).2.1
      (κ n) ((isStoppingTime_const ℱ H).min (hτ n))
  have hle (n : ℕ) (t : Time) (ω : Ω) :
      capStoppingTime t (κ n ω) ≤ capStoppingTime H (τ n ω) := by
    apply WithTop.coe_le_coe.mp
    rw [coe_capStoppingTime, coe_capStoppingTime]
    exact min_le_right _ _
  have hpath (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      Mstop n t ω = f (capStoppingTime t (κ n ω)) (fun i => X (e i) (capStoppingTime t (κ n ω)) ω) -
        f 0 (fun i => X (e i) 0 ω) := by
    filter_upwards [(hM n).2.2.2] with ω he t
    exact (he _ (hle n t ω)).symm
  let V : Time → Ω → ℝ := fun t ω => f (min t H : Time) (fun i => X (e i) (min t H) ω) -
    f 0 (fun i => X (e i) 0 ω)
  have hVa : StronglyAdapted ℱ V := by
    intro t
    have ha (r : Time) (hr : r ≤ t) :
        @Measurable Ω (ℝ × (ι → ℝ)) (ℱ t) _
          (fun ω => ((r : ℝ), ((fun i => X (e i) r ω) : ι → ℝ))) := by
      have hi (i : ι) := (hX.1 _ (e i).property r).mono (ℱ.mono hr) le_rfl
      let : MeasurableSpace Ω := ℱ t
      exact measurable_const.prodMk (Measurable.of_eval hi)
    let : MeasurableSpace Ω := ℱ t
    exact ((hf.comp (ha (min t H) (min_le_left _ _))).sub (hf.comp (ha 0 bot_le))).stronglyMeasurable
  have hL (n : ℕ) (t : Time) : ∀ᵐ ω ∂P, ‖Mstop n t ω‖ ≤ ((D + D : NNReal) : ℝ) := by
    filter_upwards [hpath n, htrace n] with ω hp ht
    rw [hp]
    exact (norm_sub_le _ _).trans (add_le_add
      (hbound _ (hCU n (ht _ (hle n t ω))))
      (hbound _ (hCU n (ht 0 bot_le))))
  have hu (t : Time) : UniformIntegrable (fun n => Mstop n t) 1 P := by
    apply uniformIntegrable_one_of_eLpNorm_two_le
      (fun n => ((hMstop n).integrable t).aestronglyMeasurable) (D + D)
    intro n
    have hb : ∀ᵐ ω ∂P, ‖Mstop n t ω‖₊ ≤ D + D :=
      (hL n t).mono fun ω h => NNReal.coe_le_coe.mp h
    have hg := eLpNorm_le_of_ae_nnnorm_bound (p := (2 : ℝ≥0∞))
      ((hMstop n).integrable t).aestronglyMeasurable hb
    simpa using hg
  have hconv (t : Time) : ∀ᵐ ω ∂P,
      Tendsto (fun n => Mstop n t ω) atTop (𝓝 (V t ω)) := by
    filter_upwards [ae_all_iff.mpr hpath, hexhaust] with ω hp he
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [hp n, show κ n ω = (H : WithTop Time) from min_eq_left hn]
    simp only [V, capStoppingTime, ← WithTop.coe_min,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact martingale_of_ae_tendsto_of_uniformIntegrable hMstop hVa hu hconv

end
end InfiniteDyson
