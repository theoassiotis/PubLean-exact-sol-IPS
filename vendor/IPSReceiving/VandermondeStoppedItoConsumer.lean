import VandermondeWeightedTestsConsumer
import InterlacingDiffusions.Stochastic.C12ReflectedPrefix

/-! Compact stopped time-dependent Itô tests on the original independent
Vandermonde row. The compact chart bounds the stopped test and jets. -/

open Filter Set MeasureTheory ProbabilityTheory Function
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal Topology ENNReal BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

section CanonicalBrownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (B : Fin N → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) μ)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
        inferInstance) (F s) μ)

set_option maxHeartbeats 1200000 in
include hcross hjoint in
/-- Local C¹,² Itô tests on an unregulated Brownian row, with the genuine
generator compensator retained at a bounded stop. -/
theorem compact_unregulated_C12_stopped_mean
    (X d K : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hd : ∀ i, ∀ᵐ ω ∂μ, ∀ s t,
      IntervalIntegrable (fun r : ℝ => d r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted F (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K t ω i))
    (hEq : ∀ i T,
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), d r.toNNReal ω i) =ᵐ[μ]
      continuousLocalIto (hB i) F (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T)
    {U : Set (ℝ × (Fin N → ℝ))} {g : ℝ → (Fin N → ℝ) → ℝ}
    (J : C12JetsOn U g) (hU : IsOpen U)
    {L : Set (ℝ × (Fin N → ℝ))} (hL : IsCompact L) (hLU : L ⊆ U)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (hTrace : ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ((s : ℝ), X s ω) ∈ L)
    (D : Fin N → ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (D i : ℝ)) :
    let M (ω : Ω) := g (ρ ω) (X (ρ ω) ω) - g 0 (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c12OnPrefixGenerator J (d r.toNNReal ω)
        (K r.toNNReal ω) r.toNNReal (X r.toNNReal ω)
    Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 := by
  obtain ⟨e⟩ := J.exists_extension hU hL hLU
  obtain ⟨D₁,D₂,hd₁,hd₂⟩ := e.bounded_partials
  let z : Fin N → Ω → StieltjesFunction ℝ≥0 := fun _ _ => 0
  have hz (i : Fin N) : ∀ᵐ ω ∂μ, Continuous (z i ω) :=
    Eventually.of_forall fun _ => continuous_const
  have heq : ∀ i T,
      (fun ω => X T ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), d r.toNNReal ω i) -
        (z i ω T - z i ω T)) =ᵐ[μ]
      continuousLocalIto (hB i) F (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T := by
    intro i T
    simpa only [sub_self,sub_zero] using hEq i T
  have hI := timeDependent_ito_C12_finiteVariation_continuous B hB F hBa hind hcross hjoint
    X d K hXa hXc hd hKa hKc z z hz hz heq e.value e.jets D₁ D₂ hd₁ hd₂
  have hM := c12_compact_bounded_stopping_sum_mean B hB F hBa hind e.jets
    X K hXa hXc hKa hKc ρ hρ T hρT L hL D hTrace hD
  have hTest :
      (fun ω => g (ρ ω) (X (ρ ω) ω) - g 0 (X 0 ω) -
        ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c12OnPrefixGenerator J (d r.toNNReal ω)
          (K r.toNNReal ω) r.toNNReal (X r.toNNReal ω)) =ᵐ[μ]
      (fun ω => ∑ i, c12PrefixCanonicalIto B hB F hBa hind e.jets X K hXa hXc hKa hKc i (ρ ω) ω) := by
    filter_upwards [hI, hTrace, hXc, ae_all_iff.mpr hd, ae_all_iff.mpr hKc]
      with ω hIt hLω hXω hdω hKω
    have h₁ := e.eqOn_value (e.subset_neighborhood (hLω (ρ ω) le_rfl))
    have h₀ := e.eqOn_value (e.subset_neighborhood (hLω 0 bot_le))
    change e.value (ρ ω) (X (ρ ω) ω) = g (ρ ω) (X (ρ ω) ω) at h₁
    change e.value 0 (X 0 ω) = g 0 (X 0 ω) at h₀
    have hJets (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (ρ ω : ℝ)) :
        c12PrefixGenerator e.jets (d r.toNNReal ω) (K r.toNNReal ω)
            r.toNNReal (X r.toNNReal ω) =
          c12OnPrefixGenerator J (d r.toNNReal ω) (K r.toNNReal ω)
            r.toNNReal (X r.toNNReal ω) := by
      have hm := e.subset_neighborhood (hLω _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
      have ht := e.eqOn_time hm
      have hs (i : Fin N) := congrArg (fun f : (Fin N → ℝ) →L[ℝ] ℝ => f (Pi.single i 1))
        (e.eqOn_space hm)
      have hq (i : Fin N) :=
        congrArg (fun f : (Fin N → ℝ) →L[ℝ] ((Fin N → ℝ) →L[ℝ] ℝ) =>
          f (Pi.single i 1) (Pi.single i 1)) (e.eqOn_hessian hm)
      simp only [c12PrefixGenerator,c12OnPrefixGenerator,C12Jets.partial,C12Jets.secondPartial,
        C12JetsOn.partial,C12JetsOn.secondPartial]
      simp only [Function.uncurry] at ht hs hq
      rw [ht]; simp only [hs,hq]
    have hG := setIntegral_congr_fun (μ := volume) measurableSet_Ioc hJets
    have hInt := integral_c12PrefixGenerator e.jets (fun t => X t ω) hXω
      (fun t => d t ω) (fun t => K t ω) hdω hKω (ρ ω)
    have hf := hIt (ρ ω)
    simp only [h₁,h₀,c12TimeIntegral,c12TimeWeight,c12LinearWeight,c12QuadraticWeight,
      sub_self,Finset.sum_const_zero,add_zero] at hf
    rw [← hG, hInt]
    change _ = _ at hf
    have hNoise : (∑ i, c12CanonicalIto B hB F hBa hind e.jets X K hXa hXc hKa hKc i (ρ ω) ω) =
        ∑ i, c12PrefixCanonicalIto B hB F hBa hind e.jets X K hXa hXc hKa hKc i (ρ ω) ω := by
      rfl
    rw [hNoise] at hf
    linarith only [hf]
  exact ⟨hM.1.congr hTest.symm, (integral_congr_ae hTest).trans hM.2⟩

end CanonicalBrownian

/-- The diagonal Brownian coefficient of the original independent row. -/
def independentRowNoise {Ω : Type*} {N : ℕ} (C : Coefficients)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) : ℝ :=
  Real.sqrt (2 * C.a (X t ω i))

private theorem continuous_coefficientsA (C : Coefficients) : Continuous C.a := by
  unfold Coefficients.a
  fun_prop

private theorem continuous_coefficientsB (C : Coefficients) : Continuous C.b := by
  unfold Coefficients.b
  fun_prop

theorem independentRowNoise_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {F : Filtration ℝ≥0 mΩ} (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted F X) (i : Fin N) :
    StronglyAdapted F (fun t ω => independentRowNoise C X t ω i) := by
  intro t
  unfold independentRowNoise
  exact ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_coefficientsA C))).comp
    (continuous_apply i)).comp_stronglyMeasurable (hXa t)

theorem independentRowNoise_continuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (i : Fin N) :
    ∀ᵐ ω ∂μ, Continuous (fun t => independentRowNoise C X t ω i) := by
  filter_upwards [hXc] with ω hc
  exact (Real.continuous_sqrt.comp (continuous_const.mul (continuous_coefficientsA C))).comp
    ((continuous_apply i).comp hc)

/-- The original Itô formula evaluated at a compact strict stopping prefix
gives the exact Vandermonde-weighted generator compensator, including the
likelihood's time derivative. -/
theorem vandermondeWeighted_compact_stopped_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (B : Fin N → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) μ)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
        inferInstance) (F s) μ)
    (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hEq : ∀ i T,
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), C.b (X r.toNNReal ω i)) =ᵐ[μ]
      continuousLocalIto (hB i) F (hBa i) (hind i) (fun t ω => independentRowNoise C X t ω i)
        (independentRowNoise_adapted C X hXa i) (independentRowNoise_continuous C X hXc i) T)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    {L : Set (ℝ × (Fin N → ℝ))} (hL : IsCompact L)
    (hStrict : ∀ p ∈ L, StrictMono p.2)
    (hPos : ∀ p ∈ L, ∀ i, 0 ≤ C.a (p.2 i))
    (hTrace : ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ((s : ℝ), X s ω) ∈ L) :
    let M (ω : Ω) := weightedVandermondeTest C f (ρ ω) (X (ρ ω) ω) -
      weightedVandermondeTest C f 0 (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), weightedVandermondeTest C (realRepulsiveGenerator C f)
        r.toNNReal (X r.toNNReal ω)
    Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 := by
  let J := weightedVandermondeJets C hf
  let d (t : ℝ≥0) (ω : Ω) (i : Fin N) := C.b (X t ω i)
  have hd (i : Fin N) : ∀ᵐ ω ∂μ, ∀ s t,
      IntervalIntegrable (fun r : ℝ => d r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc s t
    exact ((continuous_coefficientsB C).comp
      ((continuous_apply i).comp (hc.comp continuous_real_toNNReal))).intervalIntegrable s t
  have hNorm (i : Fin N) : ∃ A : ℝ≥0, ∀ p ∈ L, ‖Real.sqrt (2*C.a (p.2 i))‖ ≤ (A : ℝ) := by
    have hCont : Continuous (fun p : ℝ × (Fin N → ℝ) => Real.sqrt (2 * C.a (p.2 i))) :=
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_coefficientsA C))).comp
        ((continuous_apply i).comp continuous_snd)
    obtain ⟨q,hq⟩ := hL.exists_bound_of_continuousOn hCont.continuousOn
    exact ⟨q.toNNReal, fun p hp => (hq p hp).trans (Real.le_coe_toNNReal q)⟩
  choose D hD using hNorm
  have hK (i : Fin N) : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖independentRowNoise C X t ω i‖ ≤ (D i : ℝ) := by
    filter_upwards [hTrace] with ω hω t ht
    exact hD i ((t : ℝ), X t ω) (hω t ht)
  have hM := compact_unregulated_C12_stopped_mean B hB F hBa hind hcross hjoint
    X d (independentRowNoise C X) hXa hXc hd
    (independentRowNoise_adapted C X hXa) (independentRowNoise_continuous C X hXc)
    hEq J isOpen_univ hL (subset_univ L) ρ hρ T hρT hTrace D hK
  have hG : ∀ᵐ ω ∂μ,
      (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c12OnPrefixGenerator J (d r.toNNReal ω)
        (independentRowNoise C X r.toNNReal ω) r.toNNReal (X r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), weightedVandermondeTest C
        (realRepulsiveGenerator C f) r.toNNReal (X r.toNNReal ω) := by
    filter_upwards [hTrace] with ω hw
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hm := hw r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hsq (i : Fin N) : (independentRowNoise C X r.toNNReal ω i) ^ 2 =
        2 * C.a (X r.toNNReal ω i) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (hPos _ hm i))
    have he := weightedVandermondeJets_generator C hf (hStrict _ hm) (r.toNNReal : ℝ)
    dsimp only [J] at he ⊢
    rw [← he]
    simp only [c12OnPrefixGenerator, hsq, d, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc]
    congr 1
    rw [add_comm]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  dsimp only at hM
  have hm : (fun ω => weightedVandermondeTest C f (ρ ω) (X (ρ ω) ω) -
      weightedVandermondeTest C f 0 (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c12OnPrefixGenerator J (d r.toNNReal ω)
        (independentRowNoise C X r.toNNReal ω) r.toNNReal (X r.toNNReal ω)) =ᵐ[μ]
      (fun ω => weightedVandermondeTest C f (ρ ω) (X (ρ ω) ω) -
        weightedVandermondeTest C f 0 (X 0 ω) -
        ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), weightedVandermondeTest C
          (realRepulsiveGenerator C f) r.toNNReal (X r.toNNReal ω)) := by
    filter_upwards [hG] with ω hω
    rw [hω]
  exact ⟨hM.1.congr hm, (integral_congr_ae hm.symm).trans hM.2⟩

#print axioms compact_unregulated_C12_stopped_mean
#print axioms vandermondeWeighted_compact_stopped_mean

end ExactSolIPS
