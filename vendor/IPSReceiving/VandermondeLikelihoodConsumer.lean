import CanonicalCommonEntranceConsumer
import InterlacingDiffusions.Stochastic.KilledRandomInitialDensityMartingale
import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! Terminal likelihood for the actual collision-killed Vandermonde tilt. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}
  {I : Interval} {C : Coefficients} {N : ℕ}

local notation "J" => interiorStrictChamber I.carrier N

private def vandermondeWeight (y : J) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde y.val)

private theorem vandermondeWeight_pos_finite (y : J) :
    0 < vandermondeWeight y ∧ vandermondeWeight y < ⊤ :=
  ⟨ENNReal.ofReal_pos.mpr (vandermonde_pos_of_strictMono y.property.1), ENNReal.ofReal_lt_top⟩

/-- The original killed row tilted by the IPS Vandermonde eigenfunction. -/
def vandermondeLikelihood (x : J) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (τ : Ω → WithTop ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  nnrealKilledRandomInitialDoobDensity x X τ vandermondeWeight
    (fellerDoobEigenvalue (vandermondeEigenvalue C N))

omit mΩ in
/-- The terminal weight has the exact real normalization used in
the timed weighted tests. It vanishes on killed trajectories. -/
theorem vandermondeLikelihood_eq
    (x : J) (X : ℝ≥0 → Ω → Fin N → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) (h0 : X 0 ω = x.val)
    (hLive : (t : WithTop ℝ≥0) < τ ω → X t ω ∈ J) :
    vandermondeLikelihood (C := C) x X τ t ω =
      if (t : WithTop ℝ≥0) < τ ω then
        Real.exp (-(t : ℝ) * vandermondeEigenvalue C N) *
          vandermonde (X t ω) / vandermonde x.val else 0 := by
  unfold vandermondeLikelihood nnrealKilledRandomInitialDoobDensity
  by_cases ht : (t : WithTop ℝ≥0) < τ ω
  · have hInitial : (liveCarrierPath x X 0 ω).val = x.val := by
      rw [liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,h0] using x.property),
        Real.toNNReal_zero, h0]
    have hTerminal : (liveCarrierPath x X (t : ℝ) ω).val = X t ω := by
      rw [liveCarrierPath_coe_of_mem x X (t : ℝ) ω
        (by simpa only [Real.toNNReal_coe] using hLive ht), Real.toNNReal_coe]
    have hm : ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω} := ht
    rw [indicator_of_mem hm, ite_eq_left ht, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
    unfold vandermondeWeight fellerDoobEigenvalue
    rw [hInitial, hTerminal, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (vandermonde_pos_of_strictMono x.property.1).le,
      ENNReal.toReal_ofReal (vandermonde_pos_of_strictMono (hLive ht).1).le,
      ← Real.exp_neg, show -(vandermondeEigenvalue C N * (t : ℝ)) =
        -(t : ℝ) * vandermondeEigenvalue C N by ring, div_mul_eq_mul_div]
  · have hm : ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} := ht
    rw [indicator_of_notMem hm, ite_eq_right ht, ENNReal.toReal_zero]

/-- The same likelihood is jointly measurable for the terminal-density
time-integral transfer. -/
theorem vandermondeLikelihood_jointlyMeasurable
    (x : J) (X : ℝ≥0 → Ω → Fin N → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hX : Measurable (Function.uncurry X)) (hτ : Measurable τ) :
    Measurable (Function.uncurry (vandermondeLikelihood (C := C) x X τ)) := by
  have hJ := (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet
  have hW : Measurable (vandermondeWeight (I := I) (N := N)) :=
    (CanonicalCommonEntrance.measurable_vandermonde_typed I N).ennreal_ofReal
  have hObserve (r : ℝ) (ω : Ω) :
      liveCarrierPath x X r ω = observationIn x (Function.uncurry X) (r.toNNReal,ω) := rfl
  have hObs := measurable_observationIn hJ x hX
  have hInitial : Measurable (fun p : ℝ≥0 × Ω => liveCarrierPath x X 0 p.2) := by
    have hZero : (fun p : ℝ≥0 × Ω => liveCarrierPath x X 0 p.2) =
        fun p => observationIn x (Function.uncurry X) (0,p.2) := by
      funext p
      rw [hObserve, Real.toNNReal_zero]
    rw [hZero]
    exact hObs.comp (measurable_const.prodMk measurable_snd)
  have hCurrent : Measurable (fun p : ℝ≥0 × Ω => liveCarrierPath x X (p.1 : ℝ) p.2) := by
    have hEq : (fun p : ℝ≥0 × Ω => liveCarrierPath x X (p.1 : ℝ) p.2) =
        observationIn x (Function.uncurry X) := by
      funext p
      rw [hObserve, Real.toNNReal_coe]
    rw [hEq]
    exact hObs
  let V : ℝ≥0 × Ω → ℝ≥0∞ := fun p =>
    (fellerDoobEigenvalue (vandermondeEigenvalue C N) p.1)⁻¹ /
      vandermondeWeight (liveCarrierPath x X 0 p.2) *
      vandermondeWeight (liveCarrierPath x X (p.1 : ℝ) p.2)
  have hExp : Measurable (fun p : ℝ≥0 × Ω => fellerDoobEigenvalue (vandermondeEigenvalue C N) p.1) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).ennreal_ofReal
  have hV : Measurable V :=
    (hExp.inv.div (hW.comp hInitial)).mul (hW.comp hCurrent)
  have hS : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < τ p.2} :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst) (hτ.comp measurable_snd)
  convert (hV.indicator hS).ennreal_toReal using 1
  funext p
  rfl

/-- The checked all-time killed eigenrelation and conditional killed laws
give a true likelihood martingale, with the same terminal tilt measure
used in the finite-horizon continuous path construction. -/
theorem vandermondeLikelihood_martingale
    (x : J) (X : ℝ≥0 → Ω → Fin N → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hStop : IsStoppingTime F τ)
    (hAdapt : ∀ u : ℝ≥0, Measurable[F u] (liveCarrierPath x X u))
    (K : ℝ≥0 → Kernel J J)
    (heigen : ∀ d z, ∫⁻ y, ENNReal.ofReal (vandermonde y.val) ∂K d z =
      fellerDoobEigenvalue (vandermondeEigenvalue C N) d * ENNReal.ofReal (vandermonde z.val))
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[F s] A →
      nnrealKilledCarrierMeasure (μ.restrict A) x X τ t =
        (nnrealKilledCarrierMeasure (μ.restrict A) x X τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂μ, 0 < τ ω) :
    let W := vandermondeLikelihood (C := C) x X τ
    Martingale W F μ ∧ W 0 =ᵐ[μ] 1 ∧ ∀ t,
      IsProbabilityMeasure (μ.withDensity (fun ω => ENNReal.ofReal (W t ω))) ∧
      nnrealKilledRandomInitialDoobMeasure μ x X τ vandermondeWeight
        (fellerDoobEigenvalue (vandermondeEigenvalue C N)) t =
          μ.withDensity (fun ω => ENNReal.ofReal (W t ω)) := by
  let η := fellerDoobEigenvalue (vandermondeEigenvalue C N)
  have hW : Measurable (vandermondeWeight (I := I) (N := N)) :=
    (CanonicalCommonEntrance.measurable_vandermonde_typed I N).ennreal_ofReal
  obtain ⟨hM, hZero, hProb⟩ :=
    nnrealKilledRandomInitialDoobDensity_martingale μ x X τ F hStop hAdapt K
      vandermondeWeight hW vandermondeWeight_pos_finite η
      (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _)
      (fellerDoobEigenvalue_add _) heigen hTransition hAlive
  exact ⟨hM, hZero, fun t => ⟨hProb t,
    nnrealKilledRandomInitialDoobMeasure_eq_withDensity_real μ x X τ vandermondeWeight
      vandermondeWeight_pos_finite η (fun s => (fellerDoobEigenvalue_pos_finite _ s).1) t⟩⟩

#print axioms vandermondeLikelihood_eq
#print axioms vandermondeLikelihood_jointlyMeasurable
#print axioms vandermondeLikelihood_martingale

end ExactSolIPS
