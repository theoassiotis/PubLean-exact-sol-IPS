import ActualHeatAnalyticProfilesConsumer
import IntrinsicPaperEndpointsConsumer
import CanonicalNewtonInputsConsumer
import ExactSolIPS.HolomorphicExtension
import ExactSolIPS.AnalyticHeatPearsonODE

/-! Starting-variable analyticity of the actual Pearson transition density
in §1.1. The receiving density is identified pointwise with the canonical
speed-L² law. At fixed positive time the local radius can be used for
all interior terminal points. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw constructedBrownianDriverMeasure_probability

section Canonical

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) μ}
  {C : Coefficients} {J : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion J c}
  (F : LifetimeScalarKernelFamily C.a C.b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn C.a C.b J)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
  (hc : c ∈ J) {k : ℝ} (hk : 0 < k)

include F R hNull hc hk in
/-- The literal positive-time Lebesgue density has a real Taylor series
with a radius independent of the interior terminal point. -/
theorem actualLifetimeDensity_start_powerSeries {t x : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    ∃ r : ℝ≥0, 0 < r ∧ Metric.ball x r ⊆ J ∧ ∀ y : J,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
        HasFPowerSeriesOnBall (fun w => actualLifetimeRegularDensityReal F R hNull hc hk t w y.val)
          p x r := by
  obtain ⟨l,p,q,u,hlp,hpq,hqu,hJ,hx'⟩ := exists_Icc_in_open_with_inner_points R.isOpen hx
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx'
  have hT : 0 ≤ (t/2)⁻¹ := inv_nonneg.mpr (by positivity)
  obtain ⟨r,hr,_,hBall,hTaylor⟩ := heatPearsonPowerSeriesOnBall_of_timeFactorial
    R.isOpen C R.positive hx hε hT
  refine ⟨r,hr,hBall,fun y => ?_⟩
  obtain ⟨g,h0,hg,hL,hEst⟩ := actualLifetimeDensity_heatProfiles F R hNull hc hk ht y
  obtain ⟨K,hK,hBnd⟩ := hEst (hlp.trans (hpq.trans hqu)) hJ
  have hEq (n : ℕ) : EqOn (g (n+1))
      (fun w => C.a w * iteratedDeriv 2 (g n) w + C.b w * deriv (g n) w) J := by
    intro w hw
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hL n hw).symm
  refine ⟨_, (hTaylor hg hEq hK (fun n w hw => hBnd n w (hSmall hw))).congr ?_⟩
  intro w hw
  have hw' : w ∈ Metric.ball x (r : ℝ) := by
    simpa only [Metric.eball_coe] using hw
  exact h0 (hBall hw')

include F R hNull hc hk in
/-- §1.1, real analyticity in the starting coordinate of the actual
canonical scalar density. -/
theorem actualLifetimeDensity_analyticOnNhd_start {t : ℝ} (ht : 0 < t) (y : J) :
    AnalyticOnNhd ℝ (fun x => actualLifetimeRegularDensityReal F R hNull hc hk t x y.val) J := by
  intro x hx
  obtain ⟨r,_,_,h⟩ := actualLifetimeDensity_start_powerSeries F R hNull hc hk ht hx
  exact (h y).choose_spec.analyticAt

end Canonical

section Version

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

private theorem receiving_start_powerSeries_of_coordinateLaw (p : ScalarTransitions I C)
    (H : LifetimeScalarKernelFamily C.a C.b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (s : ℝ≥0), 0 < s → ∀ x : I.carrier, p.coordinateKernel s x.val = H.kernel R (x,s))
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ y : I.carrier, ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (fun w => p.density t w y.val) q x r := by
  obtain ⟨r,hr,hBall,h⟩ := actualLifetimeDensity_start_powerSeries H R hNull hc hk ht hx
  refine ⟨r,hr,fun y => ?_⟩
  obtain ⟨q,hq⟩ := h y
  refine ⟨q,hq.congr ?_⟩
  intro w hw
  have hw' : w ∈ Metric.ball x (r : ℝ) := by
    simpa only [Metric.eball_coe] using hw
  have hi := hBall hw'
  have he := scalarDensity_eq_canonical_of_coordinateLaw p H R hNull hc hk
    hLaw t.toNNReal (Real.toNNReal_pos.mpr ht) w y.val hi y.property
  rw [Real.coe_toNNReal _ ht.le] at he
  exact he.symm

end Version

set_option maxHeartbeats 4000000 in
/-- The receiving transition density at any level has a starting-variable
Taylor series. The radius is shared by its entire interior terminal family. -/
theorem ScalarTransitions.start_powerSeries_of_standing_atLevel
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) (i : Fin (n+1))
    (p : ScalarTransitions I (C.atLevel (n+1) (i.val+1))) (t : ℝ) (ht : 0 < t)
    (x : ℝ) (hx : x ∈ I.carrier) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ y : I.carrier, ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (fun w => p.density t w y.val) q x r := by
  let D := ipsEdgeSourceData_of_standing h
  let H := constructedRankFamily D i
  exact receiving_start_powerSeries_of_coordinateLaw p H
    (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1)
    (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos
    (fun s _ z => p.coordinateKernel_eq_actual_of_intrinsicLaw h i H
      (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos s z)
    t ht x hx

/-- The actual top-level scalar transition density satisfies the shared
Taylor radius property for all positive observation times. -/
theorem ScalarTransitions.start_powerSeries_of_standing
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (h : Standing I C N)
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ y : I.carrier, ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (fun w => p.density t w y.val) q x r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let i : Fin (n+1) := Fin.last n
  have hTop : C.atLevel (n+1) (i.val+1) = C := by
    dsimp [i]
    cases C
    simp [Coefficients.atLevel]
  have hThen := ScalarTransitions.start_powerSeries_of_standing_atLevel h i
  rw [hTop] at hThen
  exact hThen p t ht x hx

theorem ScalarTransitions.analyticOnNhd_start_of_standing
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (h : Standing I C N)
    (p : ScalarTransitions I C) :
    ∀ t > 0, ∀ y ∈ I.carrier, AnalyticOnNhd ℝ (fun x => p.density t x y) I.carrier := by
  intro t ht y hy x hx
  obtain ⟨r,_,hP⟩ := p.start_powerSeries_of_standing hN h t ht x hx
  exact (hP ⟨y,hy⟩).choose_spec.analyticAt

private theorem ScalarTransitions.exists_densityExtension_of_shared_start_powerSeries
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (hSeries : ∀ t > 0, ∀ x ∈ I.carrier,
      ∃ r : ℝ≥0, 0 < r ∧ ∀ y : I.carrier, ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
        HasFPowerSeriesOnBall (fun w => p.density t w y.val) q x r) :
    ∃ e : DensityExtension p, ∀ t y, e.region t y = e.region t 0 := by
  classical
  have he (t : ℝ) : ∃ V : Set ℂ,
      0 < t → IsOpen V ∧ (∀ x ∈ I.carrier, (x:ℂ) ∈ V) ∧
        ∀ y : I.carrier, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G V ∧
          ∀ x ∈ I.carrier, G x = (p.density t x y.val : ℂ) := by
    by_cases ht : 0 < t
    · obtain ⟨V,hV,hIncl,hF⟩ := exists_common_holomorphic_neighbourhood_of_powerSeries
        (fun y : I.carrier => fun x => p.density t x y.val)
        (hSeries t ht)
      exact ⟨V,fun _ => ⟨hV,hIncl,hF⟩⟩
    · exact ⟨∅,fun h => (ht h).elim⟩
  choose V hV using he
  have hh (t y : ℝ) : ∃ G : ℂ → ℂ,
      0 < t → y ∈ I.carrier → AnalyticOnNhd ℂ G (V t) ∧
        ∀ x ∈ I.carrier, G x = (p.density t x y : ℂ) := by
    by_cases ht : 0 < t
    · by_cases hy : y ∈ I.carrier
      · obtain ⟨G,hG,hEq⟩ := (hV t ht).2.2 ⟨y,hy⟩
        exact ⟨G,fun _ _ => ⟨hG,hEq⟩⟩
      · exact ⟨0,fun _ h => (hy h).elim⟩
    · exact ⟨0,fun h _ => (ht h).elim⟩
  choose G hG using hh
  exact ⟨{ density := fun t z y => G t y z
           region := fun t _ => V t
           analytic := fun t ht y hy => ⟨(hV t ht).1,(hG t y ht hy).1⟩
           restricts := fun t ht y hy x hx => ⟨(hV t ht).2.1 x hx,(hG t y ht hy).2 x hx⟩ },
    fun _ _ => rfl⟩

/-- The holomorphic extension for each level generator. At fixed
positive time its region serves every interior terminal coordinate. -/
theorem ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) (i : Fin (n+1))
    (p : ScalarTransitions I (C.atLevel (n+1) (i.val+1))) :
    ∃ e : DensityExtension p, ∀ t y, e.region t y = e.region t 0 :=
  p.exists_densityExtension_of_shared_start_powerSeries
    (ScalarTransitions.start_powerSeries_of_standing_atLevel h i p)

                                                                      
                                                                          
                                      
theorem ScalarTransitions.exists_densityExtension_region_independent_of_terminal
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (h : Standing I C N)
    (p : ScalarTransitions I C) :
    ∃ e : DensityExtension p, ∀ t y, e.region t y = e.region t 0 :=
  p.exists_densityExtension_of_shared_start_powerSeries (p.start_powerSeries_of_standing hN h)

theorem ScalarTransitions.nonempty_densityExtension_of_standing
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (h : Standing I C N)
    (p : ScalarTransitions I C) : Nonempty (DensityExtension p) :=
  (p.exists_densityExtension_region_independent_of_terminal hN h).elim fun e _ => ⟨e⟩

#print axioms actualLifetimeDensity_analyticOnNhd_start
#print axioms ScalarTransitions.start_powerSeries_of_standing_atLevel
#print axioms ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
#print axioms ScalarTransitions.nonempty_densityExtension_of_standing
#print axioms ScalarTransitions.exists_densityExtension_region_independent_of_terminal

end ExactSolIPS
