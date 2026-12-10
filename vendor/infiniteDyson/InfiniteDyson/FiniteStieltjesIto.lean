module

public import InfiniteDyson.BrownianTerminal
public import InfiniteDyson.FiniteDysonInputs
public import InfiniteDyson.ResolventReal
public import LaguerreEvolution.Internal.ContinuousScalarItoFormula
public import LaguerreEvolution.Internal.ContinuousLocalItoObject

/-! The scalar and complex Itô identities for the finite Dyson Stieltjes
transform in Assiotis–Li, Lemma 8.22 and equations (8.68), (8.71)–(8.72). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

/-- The Brownian coefficient of one real projection of the resolvent. -/
def projectedResolventNoise (X : Particles Ω) (i : ℤ) (L : ℂ →L[ℝ] ℝ) (z : ℂ)
    (t : Time) (ω : Ω) : ℝ :=
  L (-(resolvent (X i t ω) z ^ 2))

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.projectedResolventNoise_adapted
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    StronglyAdapted F (projectedResolventNoise X i L z) :=
  fun t => (L.continuous.comp (((contDiff_resolvent_particle hz).continuous.pow 2).neg)).comp_stronglyMeasurable
    (hX.stronglyAdapted hi t)

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.ae_continuous_projectedResolventNoise
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Continuous (fun t => projectedResolventNoise X i L z t ω) :=
  hX.2.mono fun _ hω =>
    L.continuous.comp ((((contDiff_resolvent_particle hz).continuous.comp (hω.1 i hi)).pow 2).neg)

/-- The actual scalar Itô integral associated to the resolvent coefficient. -/
def FiniteDysonSolution.projectedResolventIto (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) : Time → Ω → ℝ :=
  continuousLocalIto (hB.1 i).1 F (hB.stronglyAdapted i) (hB.increment_indep_past i)
    (projectedResolventNoise X i L z) (hX.projectedResolventNoise_adapted hi L hz)
    (hX.ae_continuous_projectedResolventNoise hi L hz)

omit m in
theorem norm_projectedResolventNoise_le (X : Particles Ω) (i : ℤ)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) (t : Time) (ω : Ω) :
    ‖projectedResolventNoise X i L z t ω‖ ≤ ‖L‖ * z.im⁻¹ ^ 2 := by
  unfold projectedResolventNoise
  apply (L.le_opNorm _).trans
  rw [norm_neg, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_resolvent_le_inv_im _ hz) _) (norm_nonneg _)

theorem FiniteDysonSolution.projectedResolventIto_properties (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    StronglyAdapted F (hX.projectedResolventIto hB hi L hz) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => hX.projectedResolventIto hB hi L hz t ω)) ∧
    (hX.projectedResolventIto hB hi L hz 0 =ᵐ[P] 0) := by
  have h := continuousLocalIto_spec (hB.1 i).1 F (hB.stronglyAdapted i)
    (hB.increment_indep_past i) (projectedResolventNoise X i L z)
    (hX.projectedResolventNoise_adapted hi L hz)
    (hX.ae_continuous_projectedResolventNoise hi L hz)
  exact ⟨h.1, h.2.1, continuousLocalIto_zero_time _ _ _ _ _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The real projection of the one-particle Itô identity. The noise is the actual
continuous Itô integral and is a square-integrable martingale at each time. -/
theorem FiniteDysonSolution.projected_resolvent_ito (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Martingale (hX.projectedResolventIto hB hi L hz) F P ∧
    (∀ T, MemLp (hX.projectedResolventIto hB hi L hz T) 2 P) ∧
    ∀ᵐ ω ∂P, ∀ T : Time,
      L (resolvent (X i T ω) z) - L (resolvent (X i 0 ω) z) =
        hX.projectedResolventIto hB hi L hz T ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), projectedResolventNoise X i L z r.toNNReal ω *
          (β / 2 * finiteDrift I (fun j => X j r.toNNReal ω) i)) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), L (2 * resolvent (X i r.toNNReal ω) z ^ 3) := by
  let a : Time → Ω → ℝ := fun t ω => β / 2 * finiteDrift I (fun j => X j t ω) i
  let K := projectedResolventNoise X i L z
  have hXa := hX.stronglyAdapted hi
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X i t ω) :=
    hX.2.mono fun _ hω => hω.1 i hi
  have ha : ∀ᵐ ω ∂P, ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    hX.ae_intervalIntegrable_drift.mono fun _ hω => hω i hi
  have hBa := hB.stronglyAdapted i
  have hind := hB.increment_indep_past i
  have hBi := (hB.1 i).1
  have hXI (T : Time) : ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => 1) T ∧
      (fun ω => X i T ω - X i 0 ω - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hBi.toIsPreBrownianReal F hBa hind H := by
    obtain ⟨H, hH, hI⟩ := exists_brownian_terminal_one hBi.toIsPreBrownianReal F hBa hind T
    refine ⟨H, hH, ?_⟩
    filter_upwards [hX.ae_drift_residual_Ioc, hI] with ω hr hiω
    exact (hr i hi T).trans hiω
  let f := fun y : ℝ => L (resolvent y z)
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_resolvent_particle hz)
  let C₁ : ℝ≥0 := ⟨‖L‖ * z.im⁻¹ ^ 2, by positivity⟩
  have hz' : 0 < z.im := hz
  let C₂ : ℝ≥0 := ⟨‖L‖ * (2 * z.im⁻¹ ^ 3), by positivity⟩
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C₁ : ℝ) :=
    Eventually.of_forall fun ω t => norm_projectedResolventNoise_le X i L hz t ω
  have h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv f (X i t ω)‖ ≤ (C₁ : ℝ) := by
    simpa only [f, deriv_resolvent_projection L _ hz, K, projectedResolventNoise] using hKb
  have h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 f (X i t ω)‖ ≤ (C₂ : ℝ) := by
    refine Eventually.of_forall fun ω t => ?_
    rw [show iteratedDeriv 2 f (X i t ω) = _ from iteratedDeriv_two_resolvent_projection L _ hz]
    apply (L.le_opNorm _).trans
    rw [norm_mul, norm_pow]
    norm_num
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_resolvent_le_inv_im _ hz) _) (by norm_num))
      (norm_nonneg _)
  obtain ⟨N, _, hNm, hNc, hN2, hNI, hN⟩ := scalar_ito_C2_bounded_continuous hBi F hBa hind
    (X i) a (fun _ _ => 1) hXa hXc ha (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) 1
    (Eventually.of_forall fun _ _ => by simp) hXI f hf C₁ C₂ h₁ h₂
  have hNKI : ∀ T, ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      N T =ᵐ[P] itoTerminalIsometry hBi.toIsPreBrownianReal F hBa hind H := by
    rw [show K = (fun t ω => L (-(resolvent (X i t ω) z ^ 2))) from rfl]
    simpa only [mul_one, f, deriv_resolvent_projection L _ hz] using hNI
  have hagree := continuousLocalIto_prefix_bounded_agreement hBi F hBa hind
    K (hX.projectedResolventNoise_adapted hi L hz) (hX.ae_continuous_projectedResolventNoise hi L hz)
    K (hX.projectedResolventNoise_adapted hi L hz) (hX.ae_continuous_projectedResolventNoise hi L hz)
    C₁ hKb N hNc hNKI
  have heq : ∀ᵐ ω ∂P, ∀ t, hX.projectedResolventIto hB hi L hz t ω = N t ω :=
    hagree.mono fun _ hω t => hω t (fun _ _ => rfl) t le_rfl
  refine ⟨hNm.congr (hX.projectedResolventIto_properties hB hi L hz).1
    (fun t => heq.mono fun _ hω => (hω t).symm),
    fun t => (hN2 t).ae_eq (heq.mono fun _ hω => (hω t).symm), ?_⟩
  filter_upwards [heq, hN] with ω heqω hNω
  intro T
  simpa only [heqω T, a, f, deriv_resolvent_projection L _ hz,
    iteratedDeriv_two_resolvent_projection L _ hz, one_pow, mul_one, projectedResolventNoise] using hNω T

end
end InfiniteDyson
