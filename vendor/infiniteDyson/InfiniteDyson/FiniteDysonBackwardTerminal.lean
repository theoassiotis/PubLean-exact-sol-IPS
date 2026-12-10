module

public import InfiniteDyson.FiniteDysonChamberLocalization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The terminal-time passage for the backward test. Both localization and
conditional expectations are taken in the filtration of the given Dyson
solution, with the terminal trace specified by the analytic kernel. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions InterlacingDiffusions.Analysis
open scoped NNReal Topology BigOperators

namespace InfiniteDyson

/-- Extend a local backward test by zero away from its open chart. -/
def extendBackwardTest {E : Type*} (U : Set (ℝ × E)) (f : ℝ → E → ℝ) :
    ℝ → E → ℝ := fun r y => U.indicator (uncurry f) (r,y)

theorem measurable_extendBackwardTest {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U : Set (ℝ × E)} {f : ℝ → E → ℝ} (hU : IsOpen U)
    (hf : ContinuousOn (uncurry f) U) : Measurable (uncurry (extendBackwardTest U f)) := by
  classical
  change Measurable (U.piecewise (uncurry f) (fun _ => 0))
  exact hf.measurable_piecewise continuous_const.continuousOn hU.measurableSet

theorem extendBackwardTest_eqOn {E : Type*} {U : Set (ℝ × E)} (f : ℝ → E → ℝ) :
    EqOn (uncurry f) (uncurry (extendBackwardTest U f)) U := by
  intro p hp
  exact (indicator_of_mem hp _).symm

/-- Reverse the positive remaining-time coordinate. The spatial jets are
unchanged and the time jet changes sign. -/
def reverseChamberTimeJets {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Ioi (0 : ℝ) ×ˢ strictChamber n) f) (T : ℝ) :
    C12JetsOn (Iio T ×ˢ strictChamber n) (fun r y => f (T - r) y) := by
  let e : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (T - p.1, p.2)
  have he : Continuous e := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hm : MapsTo e (Iio T ×ˢ strictChamber n) (Ioi (0 : ℝ) ×ˢ strictChamber n) := by
    intro p hp
    exact ⟨sub_pos.mpr hp.1, hp.2⟩
  refine
    { time := fun r y => -J.time (T - r) y
      space := fun r y => J.space (T - r) y
      hessian := fun r y => J.hessian (T - r) y
      continuous_value := J.continuous_value.comp he.continuousOn hm
      continuous_time := (J.continuous_time.comp he.continuousOn hm).neg
      continuous_space := J.continuous_space.comp he.continuousOn hm
      continuous_hessian := J.continuous_hessian.comp he.continuousOn hm
      hasDerivAt_time := ?_
      hasFDerivAt_space := fun r y h => J.hasFDerivAt_space (T - r) y (hm h)
      hasFDerivAt_hessian := fun r y h => J.hasFDerivAt_hessian (T - r) y (hm h) }
  intro r y h
  simpa [Function.comp_def] using (J.hasDerivAt_time (T - r) y (hm h)).comp r
    ((hasDerivAt_id r).const_sub T)

theorem reverseChamberTimeJets_generator {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Ioi (0 : ℝ) ×ˢ strictChamber n) f) (T β : ℝ)
    (hgen : ∀ r y, (r, y) ∈ Ioi (0 : ℝ) ×ˢ strictChamber n →
      J.time r y = (∑ i, J.partial i r y * (β / 2 * finiteVectorDrift y i)) +
        (1 / 2 : ℝ) * ∑ i, J.secondPartial i i r y)
    {r : ℝ} {y : Fin n → ℝ} (hy : (r, y) ∈ Iio T ×ˢ strictChamber n) :
    finiteDysonBackwardGenerator (reverseChamberTimeJets J T) β r y = 0 := by
  have hh := hgen (T - r) y ⟨sub_pos.mpr hy.1, hy.2⟩
  change -J.time (T - r) y + (∑ i, J.partial i (T - r) y *
    (β / 2 * finiteVectorDrift y i)) + (1 / 2 : ℝ) *
      ∑ i, J.secondPartial i i (T - r) y = 0
  linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω}
    {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

/-- A bounded backward test with a continuous terminal trace identifies the
actual conditional expectation at every preceding deterministic time. -/
theorem FiniteDysonSolution.condExp_chamber_backward_terminal
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T s : Time} (hsT : s < T)
    {f : ℝ → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Iio (T : ℝ) ×ˢ strictChamber n) f)
    (hf : Measurable (uncurry f)) (hg : Measurable g)
    (hgen : ∀ r y, (r, y) ∈ Iio (T : ℝ) ×ˢ strictChamber n →
      finiteDysonBackwardGenerator J β r y = 0)
    (D : ℝ≥0)
    (hbound : ∀ p ∈ Iio (T : ℝ) ×ˢ strictChamber n, ‖uncurry f p‖ ≤ (D : ℝ))
    (hgbound : ∀ y ∈ strictChamber n, ‖g y‖ ≤ (D : ℝ))
    (htrace : ∀ y ∈ strictChamber n, Tendsto (uncurry f)
      (𝓝[Iio (T : ℝ) ×ˢ strictChamber n] ((T : ℝ), y)) (𝓝 (g y))) :
    P[(fun ω => g (fun i => X (e i) T ω)) | ℱ s] =ᵐ[P]
      fun ω => f s (fun i => X (e i) s ω) := by
  let Y (r : Time) (ω : Ω) (i : Fin n) := X (e i) r ω
  let v (r : Time) (ω : Ω) := f r (Y r ω)
  let w (ω : Ω) := g (Y T ω)
  change P[w | ℱ s] =ᵐ[P] v s
  have hYa : Adapted ℱ Y := by
    intro t
    have hi (i : Fin n) := hX.1 _ (e i).property t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval hi
  have hvm : Adapted ℱ v := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact hf.comp (measurable_const.prodMk (hYa t))
  have hvalid : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ strictChamber n := by
    filter_upwards [hX.2] with ω hx
    refine ⟨continuous_pi (fun i => hx.1 _ (e i).property), fun t i j hij => ?_⟩
    exact hx.2.1 t _ _ (e i).property (e j).property (e.strictMono hij)
  have hvb {r : Time} (hr : r < T) : ∀ᵐ ω ∂P, ‖v r ω‖ ≤ (D : ℝ) := by
    filter_upwards [hvalid] with ω hω
    exact hbound ((r : ℝ), Y r ω) ⟨by exact_mod_cast hr, hω.2 r⟩
  have hvi {r : Time} (hr : r < T) : Integrable (v r) P :=
    (integrable_const (D : ℝ)).mono' ((hvm r).mono (ℱ.le r) le_rfl).aestronglyMeasurable (hvb hr)
  have hwm : Measurable w := hg.comp ((hYa T).mono (ℱ.le T) le_rfl)
  have hwi : Integrable w P := (integrable_const (D : ℝ)).mono' hwm.aestronglyMeasurable
    (hvalid.mono fun ω hω => hgbound _ (hω.2 T))
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hwi
    (fun _ _ _ => (hvi hsT).integrableOn) ?_ (hvm s).stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  let μ := P.restrict A
  let l : Filter Time := 𝓝[Ico s T] T
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hsT.ne]
    exact ⟨hsT.le, le_rfl⟩)
  have htimes : ∀ᶠ t in l, t ∈ Ico s T := self_mem_nhdsWithin
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun t => v t ω) l (𝓝 (w ω)) := by
    filter_upwards [ae_restrict_of_ae hvalid] with ω hω
    have hc : Continuous (fun t : Time => ((t : ℝ), Y t ω)) :=
      NNReal.continuous_coe.prodMk hω.1
    have htend : Tendsto (fun t : Time => ((t : ℝ), Y t ω)) l
        (𝓝[Iio (T : ℝ) ×ˢ strictChamber n] ((T : ℝ), Y T ω)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(hc.continuousAt (x := T)).mono_left nhdsWithin_le_nhds, ?_⟩
      exact htimes.mono fun t ht => ⟨by exact_mod_cast ht.2, hω.2 t⟩
    change Tendsto (uncurry f ∘ fun t : Time => ((t : ℝ), Y t ω)) l (𝓝 (g (Y T ω)))
    exact (htrace _ (hω.2 T)).comp htend
  have hlim : Tendsto (fun t => ∫ ω, v t ω ∂μ) l (𝓝 (∫ ω, w ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (D : ℝ))
    · exact Eventually.of_forall fun t => ((hvm t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    · exact htimes.mono fun t ht => ae_restrict_of_ae (hvb ht.2)
    · exact integrable_const _
    · exact hconv
  have he (t : Time) (ht : t ∈ Ico s T) : (∫ ω, v s ω ∂μ) = ∫ ω, v t ω ∂μ := by
    have hm := hX.martingale_chamber_backward_before hB e J hf hgen D hbound t (by exact_mod_cast ht.2)
    have he := hm.setIntegral_eq ht.1 hA
    simp only [min_eq_left ht.1, min_self] at he
    change (∫ ω, v s ω - v 0 ω ∂μ) = ∫ ω, v t ω - v 0 ω ∂μ at he
    have h0 : Integrable (v 0) μ := (hvi ((show (0 : Time) ≤ s from bot_le).trans_lt hsT)).integrableOn
    have hsr : Integrable (v s) μ := (hvi hsT).integrableOn
    have htr : Integrable (v t) μ := (hvi ht.2).integrableOn
    rw [integral_sub hsr h0, integral_sub htr h0] at he
    exact sub_left_inj.mp he
  have hc : Tendsto (fun t => ∫ ω, v t ω ∂μ) l (𝓝 (∫ ω, v s ω ∂μ)) :=
    tendsto_const_nhds.congr' (htimes.mono fun t ht => he t ht)
  exact tendsto_nhds_unique hc hlim

end InfiniteDyson
