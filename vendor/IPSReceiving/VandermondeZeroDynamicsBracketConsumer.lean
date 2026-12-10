import VandermondeZeroDynamicsFiniteVariationConsumer

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- The stopped local martingale part read out from a linear Dynkin test. -/
def vandermondeCoordinateResidual {Ω : Type*} {N : ℕ}
    (Y : ℝ≥0 → Ω → Fin N → ℝ) (β : Fin N → ℝ≥0 → Ω → ℝ) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y t ω i - Y 0 ω i - vandermondeTimePrimitive (β i) t ω

/-- Linear and quadratic stopped Dynkin tests give the actual compensated
product of the centered coordinate residuals. This uses the absolutely
continuous product rule and the earlier-event finite-variation compensation. -/
theorem vandermonde_martingale_compensated_product_of_dynkin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (Y : ℝ≥0 → Ω → Fin N → ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (β : Fin N → ℝ≥0 → Ω → ℝ) (hβp : ∀ i, IsStronglyProgressive F (β i))
    (hβm : ∀ i, Measurable (uncurry (β i)))
    (i j : Fin N) (Γ : ℝ≥0 → Ω → ℝ) (hΓm : Measurable (uncurry Γ))
    {K B E D : ℝ} (hB : 0 ≤ B)
    (hYB : ∀ k t ω, ‖Y t ω k‖ ≤ K) (hβB : ∀ k t ω, ‖β k t ω‖ ≤ B)
    (hΓB : ∀ t ω, ‖Γ t ω‖ ≤ E)
    (hMB : ∀ k t ω, ‖vandermondeCoordinateResidual Y β k t ω‖ ≤ D)
    (hMart : ∀ k, Martingale (vandermondeCoordinateResidual Y β k) F μ)
    (hQuad : Martingale (fun t ω => Y t ω i * Y t ω j - Y 0 ω i * Y 0 ω j -
      vandermondeTimePrimitive (fun r ξ => β i r ξ * Y r ξ j + Y r ξ i * β j r ξ + Γ r ξ) t ω) F μ) :
    Martingale (fun t ω => vandermondeCoordinateResidual Y β i t ω *
      vandermondeCoordinateResidual Y β j t ω - vandermondeTimePrimitive Γ t ω) F μ := by
  let M := vandermondeCoordinateResidual Y β
  let H (k : Fin N) (t : ℝ≥0) (ω : Ω) := Y 0 ω k + vandermondeTimePrimitive (β k) t ω
  have hYM (k : Fin N) (t : ℝ≥0) (ω : Ω) : Y t ω k = H k t ω + M k t ω := by
    dsimp only [H,M,vandermondeCoordinateResidual]
    ring
  have hβI (k : Fin N) (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun r : ℝ => β k r.toNNReal ω) volume 0 (t : ℝ) :=
    vandermonde_intervalIntegrable_of_measurable_of_bound
      ((hβm k).comp (measurable_real_toNNReal.prodMk measurable_const)) t.coe_nonneg
      (fun r _ => hβB k r.toNNReal ω)
  have hΓI (ω : Ω) (t : ℝ≥0) : IntervalIntegrable (fun r : ℝ => Γ r.toNNReal ω) volume 0 (t : ℝ) :=
    vandermonde_intervalIntegrable_of_measurable_of_bound
      (hΓm.comp (measurable_real_toNNReal.prodMk measurable_const)) t.coe_nonneg
      (fun r _ => hΓB r.toNNReal ω)
  have hHc (k : Fin N) (ω : Ω) : Continuous (fun t => H k t ω) :=
    continuous_const.add (vandermondeTimePrimitive_continuous (hβI k ω))
  have hMc (k : Fin N) (ω : Ω) : Continuous (fun t => M k t ω) :=
    (((continuous_apply k).comp (hYc ω)).sub continuous_const).sub
      (vandermondeTimePrimitive_continuous (hβI k ω))
  let J₁ (t : ℝ≥0) (ω : Ω) := H j t ω * M i t ω -
    vandermondeTimePrimitive (fun r ξ => β j r ξ * M i r ξ) t ω
  let J₂ (t : ℝ≥0) (ω : Ω) := H i t ω * M j t ω -
    vandermondeTimePrimitive (fun r ξ => β i r ξ * M j r ξ) t ω
  have hJ₁ : Martingale J₁ F μ := martingale_mul_finiteVariation_sub_integral
    (hMart i) (hMc i) (hβp j) (hβm j) hB (hMB i) (hβB j)
    ((continuous_apply j).comp_stronglyMeasurable (hYa 0)) (hYB j 0)
  have hJ₂ : Martingale J₂ F μ := martingale_mul_finiteVariation_sub_integral
    (hMart j) (hMc j) (hβp i) (hβm i) hB (hMB j) (hβB i)
    ((continuous_apply i).comp_stronglyMeasurable (hYa 0)) (hYB i 0)
  have hResult := (hQuad.sub hJ₁).sub hJ₂
  convert hResult using 1
  funext t ω
  let q (r : ℝ) := β i r.toNNReal ω * Y r.toNNReal ω j + Y r.toNNReal ω i * β j r.toNNReal ω + Γ r.toNNReal ω
  let h (r : ℝ) := β i r.toNNReal ω * H j r.toNNReal ω + H i r.toNNReal ω * β j r.toNNReal ω
  let d₁ (r : ℝ) := β j r.toNNReal ω * M i r.toNNReal ω
  let d₂ (r : ℝ) := β i r.toNNReal ω * M j r.toNNReal ω
  let a (r : ℝ) := Γ r.toNNReal ω
  have hD₁I : IntervalIntegrable d₁ volume 0 (t : ℝ) :=
    (hβI j ω t).mul_continuousOn ((hMc i ω).comp continuous_real_toNNReal).continuousOn
  have hD₂I : IntervalIntegrable d₂ volume 0 (t : ℝ) :=
    (hβI i ω t).mul_continuousOn ((hMc j ω).comp continuous_real_toNNReal).continuousOn
  have hHI : IntervalIntegrable h volume 0 (t : ℝ) :=
    ((hβI i ω t).mul_continuousOn ((hHc j ω).comp continuous_real_toNNReal).continuousOn).add
      ((hβI j ω t).continuousOn_mul ((hHc i ω).comp continuous_real_toNNReal).continuousOn)
  have hQ : (∫ r in (0 : ℝ)..(t : ℝ), q r) = (∫ r in (0 : ℝ)..(t : ℝ), h r) +
      (∫ r in (0 : ℝ)..(t : ℝ), d₁ r) + (∫ r in (0 : ℝ)..(t : ℝ), d₂ r) +
      (∫ r in (0 : ℝ)..(t : ℝ), a r) := by
    rw [← intervalIntegral.integral_add hHI hD₁I,
      ← intervalIntegral.integral_add (hHI.add hD₁I) hD₂I,
      ← intervalIntegral.integral_add ((hHI.add hD₁I).add hD₂I) (hΓI ω t)]
    apply intervalIntegral.integral_congr
    intro r _
    change q r = h r + d₁ r + d₂ r + a r
    dsimp only [q,h,d₁,d₂,a]
    rw [hYM i,hYM j]
    ring
  have hH : (∫ r in (0 : ℝ)..(t : ℝ), h r) = H i t ω * H j t ω - Y 0 ω i * Y 0 ω j := by
    refine Eq.trans ?_ (integral_product_primitive_rule (hβI i ω t) (hβI j ω t) (Y 0 ω i) (Y 0 ω j))
    apply intervalIntegral.integral_congr
    intro r hr
    have hp : 0 ≤ r := (uIcc_of_le t.coe_nonneg ▸ hr).1
    change β i r.toNNReal ω * (Y 0 ω j + (∫ v in (0 : ℝ)..(r.toNNReal : ℝ), β j v.toNNReal ω)) +
      (Y 0 ω i + (∫ v in (0 : ℝ)..(r.toNNReal : ℝ), β i v.toNNReal ω))*β j r.toNNReal ω = _
    rw [Real.coe_toNNReal _ hp]
  change M i t ω * M j t ω - (∫ r in (0 : ℝ)..(t : ℝ), a r) =
    (Y t ω i * Y t ω j - Y 0 ω i * Y 0 ω j - (∫ r in (0 : ℝ)..(t : ℝ), q r)) -
    (H j t ω * M i t ω - (∫ r in (0 : ℝ)..(t : ℝ), d₁ r)) -
    (H i t ω * M j t ω - (∫ r in (0 : ℝ)..(t : ℝ), d₂ r))
  rw [hQ,hH,hYM i t,hYM j t]
  ring

#print axioms vandermonde_martingale_compensated_product_of_dynkin

end ExactSolIPS
