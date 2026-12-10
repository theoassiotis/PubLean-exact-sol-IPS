import VandermondeLikelihoodConsumer
import VandermondeStoppedItoConsumer
import VandermondeStoppedBayesConsumer
import VandermondeOccupationChartConsumer
import InterlacingDiffusions.Stochastic.KilledProgressiveObservation

/-! The literal Vandermonde terminal density turns compact stopped Itô
tests on the original Brownian row into repulsive Dynkin martingales. -/

open Filter Set MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- The actual killed density is progressive on every deterministic horizon
when the supplied ambient row is progressive. -/
theorem vandermondeLikelihood_stronglyProgressive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {N : ℕ} {I : Interval} (C : Coefficients) (x : interiorStrictChamber I.carrier N)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hX : IsStronglyProgressive F X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    IsStronglyProgressive F (vandermondeLikelihood (C := C) x X τ) := by
  intro T
  let : MeasurableSpace Ω := F T
  let J := interiorStrictChamber I.carrier N
  let v (p : Iic T × Ω) := (p.1.val : ℝ≥0)
  have hv : Measurable v := measurable_subtype_coe.comp measurable_fst
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet
  have hX₀ : Measurable (fun p : Iic T × Ω => X 0 p.2) :=
    (((hX.stronglyAdapted 0).mono (F.mono bot_le)).measurable).comp measurable_snd
  have hXt : Measurable (fun p : Iic T × Ω => X (v p) p.2) := (hX T).measurable
  have hInit : Measurable (fun p : Iic T × Ω => liveCarrierPath x X 0 p.2) := by
    have hm := measurable_observationIn hJ x hX₀
    have he : (fun p : Iic T × Ω => liveCarrierPath x X 0 p.2) =
        observationIn x (fun p : Iic T × Ω => X 0 p.2) := by
      funext p
      unfold liveCarrierPath observationIn
      rw [Real.toNNReal_zero]
    rwa [he]
  have hCurr : Measurable (fun p : Iic T × Ω => liveCarrierPath x X (v p : ℝ) p.2) := by
    have hm := measurable_observationIn hJ x hXt
    have he : (fun p : Iic T × Ω => liveCarrierPath x X (v p : ℝ) p.2) =
        observationIn x (fun p : Iic T × Ω => X (v p) p.2) := by
      funext p
      unfold liveCarrierPath observationIn
      rw [Real.toNNReal_coe]
    rwa [he]
  have hV := (CanonicalCommonEntrance.measurable_vandermonde_typed I N).ennreal_ofReal
  have hExp : Measurable (fun p : Iic T × Ω => fellerDoobEigenvalue
        (vandermondeEigenvalue C N) (v p)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp hv))).ennreal_ofReal
  have hm := (hExp.inv.div (hV.comp hInit)).mul (hV.comp hCurr)
  have hS := stoppingTime_survival_measurableSet hτ T
  have hMS := ((hm.indicator hS).ennreal_toReal).stronglyMeasurable
  convert hMS using 1
  funext p
  rfl

/-- Coordinate derivatives of a smooth row test are continuous in the
ambient state. This identifies the ordinary sectional derivatives with
successive evaluations of the Fréchet derivative. -/
private theorem continuous_coordinateTest_derivatives {N : ℕ}
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin N) :
    Continuous (fun x => deriv (coordinateSection f x i) (x i)) ∧
      Continuous (fun x => deriv (deriv (coordinateSection f x i)) (x i)) := by
  let e : Fin N → ℝ := Pi.single i 1
  let g (y : Fin N → ℝ) := fderiv ℝ f y e
  have hf' := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg' : ContDiff ℝ 1 g :=
    (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hLine (x : Fin N → ℝ) : deriv (coordinateSection f x i) = coordinateSection g x i := by
    funext u
    let y := Function.update x i u
    have he : coordinateSection f y i = coordinateSection f x i := by
      funext r
      simp [coordinateSection, y, Function.update_idem]
    have hd := (hasDerivAt_coordinateSection (hf' y) i).deriv
    rw [he, show y i = u from Function.update_self _ _ _] at hd
    exact hd
  constructor
  · convert hg'.continuous using 1
    funext x
    rw [hLine, coordinateSection, Function.update_eq_self]
  · have hg'' : Continuous (fun x => fderiv ℝ g x e) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hg'.continuous_fderiv (by decide))
    convert hg'' using 1
    funext x
    rw [hLine]
    exact (hasDerivAt_coordinateSection (hg'.differentiable (by decide) x) i).deriv

private theorem continuous_coefficientsA (C : Coefficients) : Continuous C.a := by
  unfold Coefficients.a
  fun_prop

/-- The literal repulsive generator is Borel in ambient state. -/
theorem realRepulsiveGenerator_measurable {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Measurable (realRepulsiveGenerator C f) := by
  unfold realRepulsiveGenerator
  apply Finset.measurable_sum
  intro i _
  obtain ⟨h₁,h₂⟩ := continuous_coordinateTest_derivatives hf i
  exact (((continuous_coefficientsA C).comp (continuous_apply i)).measurable.mul
      h₂.measurable).add ((measurable_repulsiveDrift C i).mul h₁.measurable)

/-- The literal repulsive generator is continuous where no two
coordinates coincide. -/
theorem realRepulsiveGenerator_continuousOn_injective {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (realRepulsiveGenerator C f) {x | Function.Injective x} := by
  unfold realRepulsiveGenerator
  apply continuousOn_finsetSum
  intro i _
  obtain ⟨h₁,h₂⟩ := continuous_coordinateTest_derivatives hf i
  exact (((continuous_coefficientsA C).comp (continuous_apply i)).continuousOn.mul
      h₂.continuousOn).add ((continuousOn_repulsiveDrift_injective C i).mul h₁.continuousOn)

/-- The literal repulsive generator is continuous on strictly ordered
states. -/
theorem realRepulsiveGenerator_continuousOn_strict {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (realRepulsiveGenerator C f) {x | StrictMono x} :=
  (realRepulsiveGenerator_continuousOn_injective C hf).mono fun _ h => h.injective

/-- The actual Vandermonde tilt turns the genuine independent-row equation
into the exact repulsive martingale problem through a compact strict
stopped prefix. The density and the ordinary time integral are kept
in the forms used by the finite-horizon path law and equation (25). -/
theorem vandermonde_compact_stopped_test_martingale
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
    {I : Interval} (C : Coefficients) (x : interiorStrictChamber I.carrier N)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXp : IsStronglyProgressive F X)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hEq : ∀ i T,
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), C.b (X r.toNNReal ω i)) =ᵐ[μ]
      continuousLocalIto (hB i) F (hBa i) (hind i) (fun t ω => independentRowNoise C X t ω i)
        (independentRowNoise_adapted C X hXp.stronglyAdapted i)
        (independentRowNoise_continuous C X hXc i) T)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x.val)
    (hLive : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → X t ω ∈
      interiorStrictChamber I.carrier N)
    (hW : Martingale (vandermondeLikelihood (C := C) x X τ) F μ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (hρτ : ∀ᵐ ω ∂μ, (ρ ω : WithTop ℝ≥0) < τ ω)
    {L : Set (ℝ × (Fin N → ℝ))} (hL : IsCompact L)
    (hStrict : ∀ p ∈ L, StrictMono p.2)
    (hPos : ∀ p ∈ L, ∀ i, 0 ≤ C.a (p.2 i))
    (hTrace : ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ((s : ℝ), X s ω) ∈ L) :
    Martingale (fun t ω => f (X (min t (ρ ω)) ω) - f (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ),
        realRepulsiveGenerator C f (X r.toNNReal ω)) F
      (μ.withDensity (fun ω => ENNReal.ofReal (vandermondeLikelihood (C := C) x X τ T ω))) := by
  let W := vandermondeLikelihood (C := C) x X τ
  let γ (p : ℝ × (Fin N → ℝ)) := Real.exp (-p.1 * vandermondeEigenvalue C N) *
    vandermonde p.2 / vandermonde x.val
  let G := realRepulsiveGenerator C f
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hγ : Continuous γ := by
    have hV : Continuous (vandermonde : (Fin N → ℝ) → ℝ) :=
      (contDiff_vandermonde_generator 0).continuous
    exact ((Real.continuous_exp.comp (continuous_fst.neg.mul continuous_const)).mul
      (hV.comp continuous_snd)).div_const _
  have hJ : L ⊆ Prod.snd ⁻¹' {z | StrictMono z} := hStrict
  have hG : ContinuousOn (G ∘ Prod.snd) L :=
    (realRepulsiveGenerator_continuousOn_strict C hf2).comp continuous_snd.continuousOn hJ
  obtain ⟨Cf,hCf⟩ := hL.exists_bound_of_continuousOn
    (hf.continuous.comp continuous_snd).continuousOn
  obtain ⟨Cg,hCg⟩ := hL.exists_bound_of_continuousOn hG
  obtain ⟨Cw,hCw⟩ := hL.exists_bound_of_continuousOn hγ.continuousOn
  have hWγ : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      W t ω = γ ((t : ℝ), X t ω) := by
    filter_upwards [hX0,hLive] with ω h0 hω t ht
    rw [show W t ω = vandermondeLikelihood (C := C) x X τ t ω by rfl,
      vandermondeLikelihood_eq x X τ t ω h0 (hω t), ite_eq_left ht]
  have hWr : ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ContinuousWithinAt (fun t => W t ω) (Ici s) s := by
    filter_upwards [hXc,hWγ,hρτ] with ω hc hγ' hρ' s hs
    have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ ω} :=
      isOpen_lt WithTop.continuous_coe continuous_const
    have hin : s ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ ω} :=
      (WithTop.coe_le_coe.mpr hs).trans_lt hρ'
    have hEq : (fun t => W t ω) =ᶠ[𝓝 s] (fun t : ℝ≥0 => γ (t, X t ω)) := by
      filter_upwards [hopen.mem_nhds hin] with t ht
      exact hγ' t ht
    have hAt : ContinuousAt (fun t => W t ω) s :=
      (hγ.comp (NNReal.continuous_coe.prodMk hc)).continuousAt.congr_of_eventuallyEq hEq
    exact hAt.continuousWithinAt
  have hWT : 0 ≤ᵐ[μ] W T := .of_forall fun _ => ENNReal.toReal_nonneg
  have hfP : IsStronglyProgressive F (fun t ω => f (X t ω)) :=
    fun t => (hf.continuous.measurable.comp (hXp t).measurable).stronglyMeasurable
  have hgP : IsStronglyProgressive F (fun t ω => G (X t ω)) :=
    fun t => ((realRepulsiveGenerator_measurable C hf2).comp (hXp t).measurable).stronglyMeasurable
  apply terminalDensity_stopped_test_martingale W _ _ hW
    (vandermondeLikelihood_stronglyProgressive C x X hXp τ hτ) hfP hgP ρ hρ T hρT hWT hWr
    Cf.toNNReal Cg.toNNReal Cw.toNNReal
  · filter_upwards [hTrace] with ω hω t ht
    exact (hCf ((t : ℝ), X t ω) (hω t ht)).trans (Real.le_coe_toNNReal Cf)
  · filter_upwards [hTrace] with ω hω t ht
    exact (hCg ((t : ℝ), X t ω) (hω t ht)).trans (Real.le_coe_toNNReal Cg)
  · filter_upwards [hTrace,hWγ,hρτ] with ω hω hw hτρ t ht
    rw [hw t ((WithTop.coe_le_coe.mpr ht).trans_lt hτρ)]
    exact (hCw ((t : ℝ), X t ω) (hω t ht)).trans (Real.le_coe_toNNReal Cw)
  · intro σ hσ hσρ
    have hm := (vandermondeWeighted_compact_stopped_mean B hB F hBa hind hcross hjoint
      C X hXp.stronglyAdapted hXc hEq hf σ hσ T (fun ω => (hσρ ω).trans (hρT ω))
      hL hStrict hPos (hTrace.mono fun ω hω s hs => hω s (hs.trans (hσρ ω)))).2
    dsimp only at hm
    have hRead : (fun ω => W (σ ω) ω * f (X (σ ω) ω) - W 0 ω * f (X 0 ω) -
        ∫ r in Ioc (0 : ℝ) (σ ω : ℝ), W r.toNNReal ω * G (X r.toNNReal ω)) =ᵐ[μ]
        (fun ω => (weightedVandermondeTest C f (σ ω) (X (σ ω) ω) -
          weightedVandermondeTest C f 0 (X 0 ω) -
          ∫ r in Ioc (0 : ℝ) (σ ω : ℝ), weightedVandermondeTest C G r.toNNReal (X r.toNNReal ω))
            / vandermonde x.val) := by
      filter_upwards [hWγ,hρτ] with ω hw hτρ
      have hw' (s : ℝ≥0) (hs : s ≤ σ ω) (k : (Fin N → ℝ) → ℝ) :
          W s ω * k (X s ω) = weightedVandermondeTest C k s (X s ω) / vandermonde x.val := by
        rw [hw s ((WithTop.coe_le_coe.mpr (hs.trans (hσρ ω))).trans_lt hτρ)]
        unfold γ weightedVandermondeTest
        ring
      rw [hw' _ le_rfl f, hw' 0 bot_le f, sub_div, sub_div, ← integral_div]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact hw' _ (Real.toNNReal_le_iff_le_coe.mpr hr.2) _
    rw [integral_congr_ae hRead, integral_div, hm, zero_div]

#print axioms vandermondeLikelihood_stronglyProgressive
#print axioms realRepulsiveGenerator_measurable
#print axioms realRepulsiveGenerator_continuousOn_strict
#print axioms vandermonde_compact_stopped_test_martingale

end ExactSolIPS
