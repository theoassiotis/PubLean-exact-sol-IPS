module

public import InfiniteDyson.FiniteDysonInputs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import InterlacingDiffusions.Analysis.GaussianVandermonde

/-! Finite independent Gaussian increment laws used in the finite Brownian
cylinder calculation. All statements are actual pushforward laws. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Topology

namespace InfiniteDyson
noncomputable section

/-- Finite sums of independent Gaussian random variables, including empty sums
and degenerate variances. -/
theorem hasLaw_finset_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hI : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (m : ι → ℝ) (v : ι → ℝ≥0)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) (S : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ S, X i ω)
      (gaussianReal (∑ i ∈ S, m i) (∑ i ∈ S, v i)) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨measurable_const.aemeasurable, by simp⟩
  | @insert i S hi ih =>
    have hind := (hI.indepFun_finsetSum_of_notMem hX hi).symm
    have ih' : HasLaw (∑ j ∈ S, X j) (gaussianReal (∑ j ∈ S, m j) (∑ j ∈ S, v j)) P := by
      convert ih using 1
      funext ω
      simp
    have he := gaussianReal_add_gaussianReal_of_indepFun hind (hLaw i) ih'
    refine ⟨(by fun_prop), ?_⟩
    simp only [Finset.sum_insert hi]
    convert he using 1
    congr 1
    funext ω
    simp

theorem hasLaw_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hI : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (m : ι → ℝ) (v : ι → ℝ≥0)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω => ∑ i, X i ω)
      (gaussianReal (∑ i, m i) (∑ i, v i)) P :=
  hasLaw_finset_sum_gaussianReal hI hX m v hLaw Finset.univ

/-- A sum of canonical independent increments has the summed variance. -/
theorem measurePreserving_sum_gaussianReal {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) :
    MeasurePreserving (fun y : ι → ℝ => ∑ i, y i)
      (Measure.pi (fun i => gaussianReal (m i) (v i)))
      (gaussianReal (∑ i, m i) (∑ i, v i)) := by
  have hI := iIndepFun_pi (μ := fun i => gaussianReal (m i) (v i))
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hLaw (i : ι) : HasLaw (fun y : ι → ℝ => y i)
      (gaussianReal (m i) (v i)) (Measure.pi (fun i => gaussianReal (m i) (v i))) :=
    (measurePreserving_eval (fun j => gaussianReal (m j) (v j)) i).hasLaw
  exact ⟨by fun_prop, (hasLaw_sum_gaussianReal hI (fun i => measurable_pi_apply i) m v hLaw).map_eq⟩


/-- Regrouping a finite array of independent scalar laws into its columns. -/
theorem measurePreserving_finite_pi_columns {ι κ E : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (μ : κ → ι → Measure E) [∀ k i, IsProbabilityMeasure (μ k i)] :
    MeasurePreserving (fun y : κ × ι → E => fun i k => y (k, i))
      (Measure.pi (fun a => μ a.1 a.2))
      (Measure.pi (fun i => Measure.pi (fun k => μ k i))) := by
  have hcomm := measurePreserving_piCongrLeft
    (fun a : ι × κ => μ a.2 a.1) (Equiv.prodComm κ ι)
  have hcurry : MeasurePreserving (MeasurableEquiv.curry ι κ E)
      (Measure.pi (fun a : ι × κ => μ a.2 a.1))
      (Measure.pi (fun i => Measure.pi (fun k => μ k i))) := by
    refine ⟨(MeasurableEquiv.curry ι κ E).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun i k => μ k i)
  exact hcurry.comp hcomm

/-- Terminal positions reconstructed from a finite independent Gaussian
increment grid have the exact independent Gaussian vector law. -/
theorem measurePreserving_finiteGaussian_terminal {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) :
    MeasurePreserving (fun y : Fin m × Fin n → ℝ => fun i => x i + ∑ k, y (k, i))
      (Measure.pi (fun a => gaussianReal 0 (v a.1)))
      (Measure.pi (fun i => gaussianReal (x i) (∑ k, v k))) := by
  have hsum : MeasurePreserving (fun y : Fin m → ℝ => ∑ k, y k)
      (Measure.pi (fun k => gaussianReal 0 (v k))) (gaussianReal 0 (∑ k, v k)) := by
    simpa only [Finset.sum_const_zero] using
      measurePreserving_sum_gaussianReal (fun _ : Fin m => 0) v
  have hadd (i : Fin n) : MeasurePreserving (fun r : ℝ => x i + r)
      (gaussianReal 0 (∑ k, v k)) (gaussianReal (x i) (∑ k, v k)) :=
    ⟨by fun_prop, by simpa only [zero_add] using
      gaussianReal_map_const_add (μ := 0) (v := ∑ k, v k) (x i)⟩
  have hrows := measurePreserving_pi _ _ (fun i : Fin n => (hadd i).comp hsum)
  exact hrows.comp (measurePreserving_finite_pi_columns (fun k (_ : Fin n) => gaussianReal 0 (v k)))


/-- The terminal Vandermonde is integrable on the actual independent Gaussian
increment grid. -/
theorem integrable_finiteGaussian_terminal_vandermonde {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) :
    Integrable (fun y : Fin m × Fin n → ℝ =>
      InterlacingDiffusions.vandermonde (fun i => x i + ∑ k, y (k, i)))
      (Measure.pi (fun a => gaussianReal 0 (v a.1))) := by
  have hsum : MeasurePreserving (fun y : Fin m × Fin n → ℝ => fun i => ∑ k, y (k, i))
      (Measure.pi (fun a => gaussianReal 0 (v a.1)))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k))) := by
    simpa only [zero_add] using measurePreserving_finiteGaussian_terminal (fun _ : Fin n => 0) v
  exact hsum.integrable_comp_of_integrable
    (InterlacingDiffusions.integrable_vandermonde_gaussian x (∑ k, v k))

/-- Arbitrary bounded measurable grid observables preserve terminal
Vandermonde integrability; this is the unrestricted Gaussian integrability
input to the chamber antisymmetrization. -/
theorem integrable_weighted_finiteGaussian_terminal_vandermonde {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0)
    (G : (Fin m × Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y : Fin m × Fin n → ℝ => G y *
      InterlacingDiffusions.vandermonde (fun i => x i + ∑ k, y (k, i)))
      (Measure.pi (fun a => gaussianReal 0 (v a.1))) :=
  (integrable_finiteGaussian_terminal_vandermonde x v).bdd_mul hG.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- Complex-weight version used for finite complex Brownian determinants. -/
theorem integrable_complex_weighted_finiteGaussian_terminal_vandermonde {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0)
    (G : (Fin m × Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y : Fin m × Fin n → ℝ => G y *
      (InterlacingDiffusions.vandermonde (fun i => x i + ∑ k, y (k, i)) : ℂ))
      (Measure.pi (fun a => gaussianReal 0 (v a.1))) :=
  (Complex.ofRealCLM.integrable_comp (integrable_finiteGaussian_terminal_vandermonde x v)).bdd_mul
    hG.aestronglyMeasurable (Eventually.of_forall hC)


/-- Whole-vector grid increments of finitely many different Brownian drivers
are jointly independent over both time intervals and particle labels. -/
theorem BrownianFamily.iIndepFun_grid_increments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (t : Fin (m + 1) → Time) (ht : Monotone t) :
    iIndepFun (fun a : Fin m × Fin n => fun ω =>
      B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω) P := by
  have hm (i : Fin n) (k : Fin m) :
      Measurable (fun ω => B (ℓ i) (t k.succ) ω - B (ℓ i) (t k.castSucc) ω) := by
    exact ((hB.stronglyAdapted (ℓ i) (t k.succ)).measurable.mono (F.le _) le_rfl).sub
      ((hB.stronglyAdapted (ℓ i) (t k.castSucc)).measurable.mono (F.le _) le_rfl)
  have hrows : iIndepFun (fun i : Fin n => fun ω => fun k : Fin m =>
      B (ℓ i) (t k.succ) ω - B (ℓ i) (t k.castSucc) ω) P :=
    (hB.2.1.precomp hℓ).comp
      (fun _ (f : Time → ℝ) => fun k : Fin m => f (t k.succ) - f (t k.castSucc))
      (by intro i; fun_prop)
  have hind := iIndepFun_uncurry' hm hrows
    (fun i => (hB.1 (ℓ i)).1.toIsPreBrownianReal.hasIndepIncrements m t ht)
  exact hind.precomp (Equiv.prodComm (Fin m) (Fin n)).injective

/-- Exact finite product law of all Brownian grid increments. This concerns
whole vectors and all observation intervals, not merely pairwise increments. -/
theorem BrownianFamily.hasLaw_grid_increments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (t : Fin (m + 1) → Time) (ht : Monotone t) :
    HasLaw (fun ω => fun a : Fin m × Fin n =>
      B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω)
      (Measure.pi (fun a : Fin m × Fin n => gaussianReal 0 (t a.1.succ - t a.1.castSucc))) P := by
  apply iIndepFun.hasLaw_pi
  · intro a
    have hle : t a.1.castSucc ≤ t a.1.succ := ht (Fin.castSucc_le_succ a.1)
    have hh := ((hB.1 (ℓ a.2)).1.toIsPreBrownianReal.shift (t a.1.castSucc)).hasLaw_eval
      (t a.1.succ - t a.1.castSucc)
    simpa only [add_tsub_cancel_of_le hle] using hh
  · exact hB.iIndepFun_grid_increments ℓ hℓ t ht

/-- Measurable finite-grid increment pushforward, ready for change of variables
and Gaussian density integration. -/
theorem BrownianFamily.measurePreserving_grid_increments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (t : Fin (m + 1) → Time) (ht : Monotone t) :
    MeasurePreserving (fun ω => fun a : Fin m × Fin n =>
      B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω)
      P (Measure.pi (fun a : Fin m × Fin n => gaussianReal 0 (t a.1.succ - t a.1.castSucc))) := by
  apply (hB.hasLaw_grid_increments ℓ hℓ t ht).measurePreserving
  apply measurable_pi_iff.mpr
  intro a
  exact ((hB.stronglyAdapted (ℓ a.2) (t a.1.succ)).measurable.mono (F.le _) le_rfl).sub
    ((hB.stronglyAdapted (ℓ a.2) (t a.1.castSucc)).measurable.mono (F.le _) le_rfl)

end
end InfiniteDyson
