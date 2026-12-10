module

public import InfiniteDyson.Stieltjes
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.NormNum

/-! Conditional-expectation and moment-passage steps of Assiotis–Li,
Proposition 8.24, arXiv:2609.26386v1. The common stopping times and their
finite-system moment bounds enter as separate hypotheses. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {E : Type*} [NormedAddCommGroup E]

/-- A uniform L² bound yields uniform integrability in L¹ by Hölder. -/
theorem uniformIntegrable_one_of_eLpNorm_two_le [IsProbabilityMeasure P]
    {ι : Type*} {f : ι → Ω → E} (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (C : ℝ≥0) (hC : ∀ i, eLpNorm (f i) 2 P ≤ C) :
    UniformIntegrable f 1 P := by
  have hrestrict (i : ι) (s : Set Ω) :
      eLpNorm (f i) 1 (P.restrict s) ≤ (C : ℝ≥0∞) * P s ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ eLpNorm (f i) 2 (P.restrict s) *
          (P.restrict s) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hf i).restrict
      _ = eLpNorm (f i) 2 (P.restrict s) * P s ^ (1 / 2 : ℝ) := by
        rw [Measure.restrict_apply_univ]
        congr 2
        norm_num
      _ ≤ _ := mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hC i)) le_rfl
  refine ⟨?_, ⟨C, ?_⟩⟩
  · unfold UnifIntegrable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := (C : ℝ≥0∞))
        (by simp) (by norm_num : 0 < (1 / 2 : ℝ)))
      (fun _ => bot_le) ?_
    intro ε
    refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => (hrestrict i s).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs (by norm_num))
  · intro i
    simpa only [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] using
      hrestrict i univ

/-- The fourth-moment estimate (8.73) controls both compensated products in
the proof of Proposition 8.24. The Hermitian case uses the same bound under star. -/
theorem uniformIntegrable_compensated_products_of_eLpNorm_four_le [IsProbabilityMeasure P]
    {ι : Type*} {f g A D : ι → Ω → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) P) (hg : ∀ i, AEStronglyMeasurable (g i) P)
    (hA : ∀ i, AEStronglyMeasurable (A i) P) (hD : ∀ i, AEStronglyMeasurable (D i) P)
    (C_f C_g C_A C_D : ℝ≥0)
    (hCf : ∀ i, eLpNorm (f i) 4 P ≤ C_f) (hCg : ∀ i, eLpNorm (g i) 4 P ≤ C_g)
    (hCA : ∀ i, eLpNorm (A i) 2 P ≤ C_A) (hCD : ∀ i, eLpNorm (D i) 2 P ≤ C_D) :
    UniformIntegrable (fun i => f i * g i - A i) 1 P ∧
    UniformIntegrable (fun i => f i * star (g i) - D i) 1 P := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hprod {g' : ι → Ω → ℂ} (hg' : ∀ i, AEStronglyMeasurable (g' i) P)
      (hCg' : ∀ i, eLpNorm (g' i) 4 P ≤ C_g) (i : ι) :
      eLpNorm (f i * g' i) 2 P ≤ (C_f : ℝ≥0∞) * C_g := by
    have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      (fun a b : ℂ => a * b) 1 continuous_mul (hf i) (hg' i)
      (Eventually.of_forall fun _ => by simp [nnnorm_mul])
    exact (by simpa only [Pi.mul_def, ENNReal.coe_one, one_mul] using hmul :
      eLpNorm (f i * g' i) 2 P ≤ eLpNorm (f i) 4 P * eLpNorm (g' i) 4 P).trans
      (mul_le_mul' (hCf i) (hCg' i))
  constructor
  · apply uniformIntegrable_one_of_eLpNorm_two_le
      (fun i => ((hf i).mul (hg i)).sub (hA i)) (C_f * C_g + C_A)
    intro i
    simpa only [ENNReal.coe_add, ENNReal.coe_mul] using
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add (hprod hg hCg i) (hCA i))
  · have hgs (i : ι) : AEStronglyMeasurable (star (g i)) P := (hg i).star
    have hCgs (i : ι) : eLpNorm (star (g i)) 4 P ≤ C_g := by
      simpa only [eLpNorm_star] using hCg i
    apply uniformIntegrable_one_of_eLpNorm_two_le
      (fun i => ((hf i).mul (hgs i)).sub (hD i)) (C_f * C_g + C_D)
    intro i
    simpa only [ENNReal.coe_add, ENNReal.coe_mul] using
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add (hprod hgs hCgs i) (hCD i))

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The original filtration is retained when passing to the limit of uniformly
integrable martingales. The pointwise convergence is only required a.e. at
each deterministic time. -/
theorem martingale_of_ae_tendsto_of_uniformIntegrable [IsFiniteMeasure P]
    {ι : Type*} [Preorder ι] {F : Filtration ι m} {M : ℕ → ι → Ω → E}
    {U : ι → Ω → E} (hM : ∀ n, Martingale (M n) F P) (hUa : StronglyAdapted F U)
    (hUI : ∀ t, UniformIntegrable (fun n => M n t) 1 P)
    (hconv : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => M n t ω) atTop (𝓝 (U t ω))) :
    Martingale U F P := by
  have hUint (t : ι) : Integrable (U t) P := (hUI t).integrable_of_ae_tendsto (hconv t)
  have hL1 (t : ι) : Tendsto (fun n => eLpNorm (M n t - U t) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => ((hM n).integrable t).aestronglyMeasurable)
      (memLp_one_iff_integrable.mpr (hUint t)) (hUI t).1 (hconv t)
  refine ⟨hUa, fun s t hst => ?_⟩
  have hbound (n : ℕ) :
      eLpNorm (P[U t | F s] - U s) 1 P ≤
        eLpNorm (M n t - U t) 1 P + eLpNorm (M n s - U s) 1 P := by
    have hsplit : P[U t | F s] - U s =ᵐ[P] P[U t - M n t | F s] + (M n s - U s) := by
      filter_upwards [condExp_sub (hUint t) ((hM n).integrable t) (F s),
        (hM n).condExp_ae_eq hst] with ω hd he
      simp only [Pi.sub_apply, Pi.add_apply] at hd ⊢
      rw [hd, he, sub_add_sub_cancel]
    rw [eLpNorm_congr_ae hsplit]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ le_rfl)
    rw [← eLpNorm_neg (M n t - U t), neg_sub]
    exact eLpNorm_condExp_le_eLpNorm (U t - M n t) le_rfl
  have hsum : Tendsto (fun n => eLpNorm (M n t - U t) 1 P + eLpNorm (M n s - U s) 1 P)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (hL1 t).add (hL1 s)
  have hzero : eLpNorm (P[U t | F s] - U s) 1 P = 0 :=
    bot_unique (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hbound)
  have heq := (eLpNorm_eq_zero_iff one_ne_zero).1 hzero
  filter_upwards [heq] with ω hω
  exact sub_eq_zero.mp hω

variable {F : Filtration Time m} [IsFiniteMeasure P]

/-- Passage under the common localization in Proposition 8.24. Once the same
stops give the finite martingales, their stopped UI limits give the local-martingale predicate. This applies to the field and to each of the two
compensated products with their own common-time limits. -/

theorem complexLocalMartingale_of_common_stopped_limits
    {M : ℕ → Time → Ω → ℂ} {U : Time → Ω → ℂ}
    (hUa : Adapted F U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (τ : ℕ → Ω → WithTop Time) (hτ : ∀ k, IsStoppingTime F (τ k))
    (hτtop : ∀ᵐ ω ∂P, Monotone (fun k => τ k ω) ∧
      Tendsto (fun k => τ k ω) atTop (𝓝 ⊤))
    (hM : ∀ k n, Martingale (stoppedProcess (M n) (τ k)) F P)
    (hUstop : ∀ k, StronglyAdapted F (stoppedProcess U (τ k)))
    (hUI : ∀ k t, UniformIntegrable (fun n => stoppedProcess (M n) (τ k) t) 1 P)
    (hlim : ∀ k t, ∀ᵐ ω ∂P, Tendsto
      (fun n => stoppedProcess (M n) (τ k) t ω) atTop (𝓝 (stoppedProcess U (τ k) t ω))) :
    ComplexLocalMartingale P F U :=
  ⟨hUa, hUc, τ, hτ, hτtop, fun k =>
    martingale_of_ae_tendsto_of_uniformIntegrable (hM k) (hUstop k) (hUI k) (hlim k)⟩

end
end InfiniteDyson
