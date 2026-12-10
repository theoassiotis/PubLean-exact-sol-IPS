module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The column-removal differentiation in Lemma 6.6 of arXiv:2210.12450v2. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ExactSolIPS
noncomputable section

/-- The integrals in the deleted leftmost column of (103), from the
longest row to the shortest. The retained array is the parameter `v`. -/
def section6NestedLowerIntegral {T : Type*} :
    List (T → ℝ) → (ℝ → T → ℝ) → ℝ → T → ℝ
  | [], f, s, v => f s v
  | b :: bs, f, s, v => ∫ u in s..b v, section6NestedLowerIntegral bs f u v

private theorem continuous_parametric_lowerIntegral {T : Type*} [PseudoMetricSpace T]
    {b : T → ℝ} (hb : Continuous b) {f : ℝ → T → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (fun p : ℝ × T => ∫ u in p.1..b p.2, f u p.2) := by
  have hs : Continuous (uncurry fun v u => f u v) := hf.comp continuous_swap
  have hp := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) (μ := volume) hs
  have h₁ : Continuous (fun p : ℝ × T => ∫ u in 0..b p.2, f u p.2) :=
    hp.comp (continuous_snd.prodMk (hb.comp continuous_snd))
  have h₂ : Continuous (fun p : ℝ × T => ∫ u in 0..p.1, f u p.2) :=
    hp.comp continuous_swap
  convert h₁.sub h₂ using 1
  ext p
  change (∫ u in p.1..b p.2, f u p.2) =
    (∫ u in 0..b p.2, f u p.2) - (∫ u in 0..p.1, f u p.2)
  have hSlice : Continuous (fun u => f u p.2) := hf.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hSlice.intervalIntegrable 0 p.1)
    (hSlice.intervalIntegrable p.1 (b p.2))]
  ring

theorem continuous_section6NestedLowerIntegral {T : Type*} [PseudoMetricSpace T]
    (bs : List (T → ℝ)) (hbs : ∀ b ∈ bs, Continuous b) {f : ℝ → T → ℝ}
    (hf : Continuous (uncurry f)) : Continuous (uncurry (section6NestedLowerIntegral bs f)) := by
  induction bs with
  | nil => exact hf
  | cons b bs ih =>
    exact continuous_parametric_lowerIntegral (hbs b (List.mem_cons_self ..))
      (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))

theorem hasDerivAt_section6NestedLowerIntegral_cons {T : Type*} [PseudoMetricSpace T]
    (b : T → ℝ) (bs : List (T → ℝ)) (hbs : ∀ b ∈ bs, Continuous b)
    {f : ℝ → T → ℝ} (hf : Continuous (uncurry f)) (v : T) (s : ℝ) :
    HasDerivAt (fun t => section6NestedLowerIntegral (b :: bs) f t v)
      (-section6NestedLowerIntegral bs f s v) s := by
  have hSlice : Continuous (fun t => section6NestedLowerIntegral bs f t v) :=
    (continuous_section6NestedLowerIntegral bs hbs hf).comp
      (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_left (hSlice.intervalIntegrable s (b v))
    hSlice.stronglyMeasurable.stronglyMeasurableAtFilter hSlice.continuousAt

private theorem hasDerivAt_integral_neg_of_compact {T : Type*} [MetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    {μ : Measure T} [IsLocallyFiniteMeasure μ] {G K : Set T}
    (hG : MeasurableSet G) (hGK : G ⊆ K) (hK : IsCompact K)
    {f g : ℝ → T → ℝ} (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hderiv : ∀ v s, HasDerivAt (fun t => f t v) (-(g s v)) s) (s : ℝ) :
    HasDerivAt (fun t => ∫ v in G, f t v ∂μ) (-(∫ v in G, g s v ∂μ)) s := by
  have hfSlice (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  have hgSlice (s : ℝ) : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  have hLocal : Icc (s - 1) (s + 1) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image hg.norm.continuousOn
  have hBound : ∀ᵐ v ∂μ.restrict G, ∀ u ∈ Icc (s - 1) (s + 1), ‖-(g u v)‖ ≤ M := by
    rw [ae_restrict_iff' hG]
    filter_upwards with v hv u hu
    rw [norm_neg]
    exact hM (mem_image_of_mem _ (mk_mem_prod hu (hGK hv)))
  have hInt : Integrable (f s) (μ.restrict G) :=
    ((hfSlice s).continuousOn.integrableOn_compact hK).mono_set hGK
  have hFinite : μ G ≠ ⊤ := ((measure_mono hGK).trans_lt hK.measure_lt_top).ne
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict G) (F := f)
    (F' := fun u v => -(g u v)) hLocal
    (Eventually.of_forall fun u => (hfSlice u).aestronglyMeasurable) hInt
    (hgSlice s).neg.aestronglyMeasurable hBound (integrableOn_const hFinite)
    (Eventually.of_forall fun v u _ => hderiv v u)
  simpa only [integral_neg] using hd.2

/-- Applying the negative first-coordinate derivative once removes the outer
integral of the leftmost column, even after averaging over the retained array. -/
theorem deriv_section6NestedLowerIntegral_integral_cons {T : Type*} [MetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {μ : Measure T}
    [IsLocallyFiniteMeasure μ] {G K : Set T} (hG : MeasurableSet G) (hGK : G ⊆ K) (hK : IsCompact K)
    (b : T → ℝ) (bs : List (T → ℝ)) (hbs : ∀ c ∈ b :: bs, Continuous c)
    {f : ℝ → T → ℝ} (hf : Continuous (uncurry f)) :
    deriv (fun s => ∫ v in G, section6NestedLowerIntegral (b :: bs) f s v ∂μ) =
      fun s => -(∫ v in G, section6NestedLowerIntegral bs f s v ∂μ) := by
  have hTail : ∀ c ∈ bs, Continuous c := fun c hc => hbs c (List.mem_cons_of_mem _ hc)
  funext s
  exact (hasDerivAt_integral_neg_of_compact hG hGK hK
    (continuous_section6NestedLowerIntegral (b :: bs) hbs hf)
    (continuous_section6NestedLowerIntegral bs hTail hf)
    (hasDerivAt_section6NestedLowerIntegral_cons b bs hTail hf) s).deriv

/-- The iterated negative derivative removes the whole column. This is the
analytic step of Lemma 6.6 after the fibre is written with the leftmost
column as the inner integral. -/
theorem iteratedDeriv_section6NestedLowerIntegral_integral {T : Type*} [MetricSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {μ : Measure T}
    [IsLocallyFiniteMeasure μ] {G K : Set T} (hG : MeasurableSet G) (hGK : G ⊆ K) (hK : IsCompact K)
    (bs : List (T → ℝ)) (hbs : ∀ b ∈ bs, Continuous b)
    {f : ℝ → T → ℝ} (hf : Continuous (uncurry f)) (s : ℝ) :
    (-1 : ℝ) ^ bs.length *
      iteratedDeriv bs.length (fun t => ∫ v in G, section6NestedLowerIntegral bs f t v ∂μ) s =
      ∫ v in G, f s v ∂μ := by
  induction bs with
  | nil => simp [section6NestedLowerIntegral]
  | cons b bs ih =>
    rw [List.length_cons, iteratedDeriv_succ',
      deriv_section6NestedLowerIntegral_integral_cons hG hGK hK b bs hbs hf]
    simp_rw [← neg_one_mul (∫ v in G, section6NestedLowerIntegral bs f _ v ∂μ)]
    rw [iteratedDeriv_const_mul_field, pow_succ, mul_assoc, ← mul_assoc (-1 : ℝ),
      neg_one_mul, neg_neg, one_mul]
    exact ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc))

end
end ExactSolIPS
