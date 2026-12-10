import StrictDoobSourceConsumer
import StrictDoobHorizonTransportConsumer

/-! Genuine stopped Dynkin martingales on the continuous strict-start
Karlin–McGregor Doob law. Compact chart exits are evaluated on the same
original independent Brownian row as the terminal likelihood. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ExactSolIPS

variable {N : ℕ}

local notation "Path" => C(ℝ≥0, Fin N → ℝ)
local notation "G" => continuousPositionFiltration (Fin N → ℝ)

/-- The literal stopped generator compensation on continuous position
paths, including the absolute time cutoff in its ordinary integral. -/
def vandermondeStoppedDynkinTest (D : Coefficients) (f : (Fin N → ℝ) → ℝ)
    (u : C((Fin N → ℝ),ℝ)) (T t : ℝ≥0) (p : Path) : ℝ :=
  let v := min t (continuousChartExit u T p)
  f (p v) - f (p 0) -
    ∫ r in Ioc (0 : ℝ) (v : ℝ), realRepulsiveGenerator D f (p r.toNNReal)

theorem vandermondeStoppedDynkinTest_adapted
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0) : StronglyAdapted G (vandermondeStoppedDynkinTest D f u T) := by
  let R (t : ℝ≥0) (p : Path) := p t
  have hRa : StronglyAdapted G R := continuousPositionFiltration_adapted
  have hRp : IsStronglyProgressive G R := hRa.isStronglyProgressive_of_continuous fun p => p.continuous
  let ρ := continuousChartExit u T
  have hρ : IsStoppingTime G (fun p => (ρ p : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous G (fun t p => u (p t))
      (fun t => u.continuous.comp_stronglyMeasurable (hRa t)) (fun p => u.continuous.comp p.continuous) T
  have hF : IsStronglyProgressive G (fun t p => f (p t)) :=
    fun t => (hf.continuous.measurable.comp (hRp t).measurable).stronglyMeasurable
  have hI : IsStronglyProgressive G (fun t p => realRepulsiveGenerator D f (p t)) :=
    fun t => ((realRepulsiveGenerator_measurable D hf).comp (hRp t).measurable).stronglyMeasurable
  have hStop : StronglyAdapted G (fun t p => f (p (min t (ρ p)))) := by
    have he : stoppedProcess (fun t (p : Path) => f (p t)) (fun p => (ρ p : WithTop ℝ≥0)) =
        (fun t p => f (p (min t (ρ p)))) := by
      funext t p
      simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact (hF.stoppedProcess hρ).stronglyAdapted
  exact fun t => ((hStop t).sub ((hF.stronglyAdapted 0).mono ((continuousPositionFiltration (Fin N → ℝ)).mono bot_le))).sub
    (stoppedTestIntegral_stronglyAdapted hI ρ hρ t)

private theorem vandermondeStoppedDynkinTest_eq_of_prefix
    (D : Coefficients) (f : (Fin N → ℝ) → ℝ) (u : C((Fin N → ℝ),ℝ)) (T t : ℝ≥0)
    (p q : Path) (hpq : ∀ r ≤ T, p r = q r) :
    vandermondeStoppedDynkinTest D f u T t p = vandermondeStoppedDynkinTest D f u T t q := by
  have he : continuousChartExit u T p = continuousChartExit u T q :=
    boundedClosedExitTime_eq_of_prefix (fun r (p : Path) => u (p r)) (fun r _ => u (q r)) T p
      (u.continuous.comp p.continuous) (u.continuous.comp q.continuous)
      (fun r hr => by rw [hpq r (hr.trans (continuousChartExit_le u T p))])
  unfold vandermondeStoppedDynkinTest
  dsimp only
  rw [he, hpq 0 bot_le, hpq _ ((min_le_right _ _).trans (continuousChartExit_le u T q))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (realRepulsiveGenerator D f) (hpq _ ((Real.toNNReal_le_iff_le_coe.mpr
    hr.2).trans ((min_le_right _ _).trans (continuousChartExit_le u T q))))

private theorem vandermondeStoppedDynkinTest_eq_after
    (D : Coefficients) (f : (Fin N → ℝ) → ℝ) (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0)
    {s t : ℝ≥0} (hs : T ≤ s) (ht : T ≤ t) (p : Path) :
    vandermondeStoppedDynkinTest D f u T s p = vandermondeStoppedDynkinTest D f u T t p := by
  unfold vandermondeStoppedDynkinTest
  rw [min_eq_right ((continuousChartExit_le u T p).trans hs),
    min_eq_right ((continuousChartExit_le u T p).trans ht)]

/-- If the starting point lies outside the positive chart, the capped
closed exit is zero and so is its Dynkin payoff. -/
theorem vandermondeStoppedDynkinTest_eq_zero
    (D : Coefficients) (f : (Fin N → ℝ) → ℝ) (u : C((Fin N → ℝ),ℝ)) (T t : ℝ≥0)
    (p : Path) (hInit : u (p 0) ≤ 0) : vandermondeStoppedDynkinTest D f u T t p = 0 := by
  have he : continuousChartExit u T p = 0 := by
    apply le_antisymm _ bot_le
    apply csInf_le ⟨0,fun _ _ => bot_le⟩
    exact Or.inl ⟨bot_le,hInit⟩
  simp [vandermondeStoppedDynkinTest,he]

/-- A compact chart away from coordinate coincidences bounds every
capped Dynkin payoff, including paths starting outside the chart. -/
theorem exists_bound_vandermondeStoppedDynkinTest
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0)
    (hCompact : IsCompact {z : Fin N → ℝ | 0 ≤ u z})
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t p, ‖vandermondeStoppedDynkinTest D f u T t p‖ ≤ B := by
  obtain ⟨B,hB⟩ := hCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L,hL⟩ := hCompact.exists_bound_of_continuousOn
    ((realRepulsiveGenerator_continuousOn_injective D hf).mono hDistinct)
  let U := max L 0
  let M := 2 * max B 0 + U * (T : ℝ)
  have hU : 0 ≤ U := le_max_right _ _
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
    (mul_nonneg hU T.coe_nonneg)
  refine ⟨M,hM,fun t p => ?_⟩
  by_cases hInit : 0 ≤ u (p 0)
  · let v := min t (continuousChartExit u T p)
    have hv : v ≤ T := (min_le_right _ _).trans (continuousChartExit_le u T p)
    have hV (s : ℝ≥0) (hs : s ≤ v) : 0 ≤ u (p s) :=
      continuousChartExit_nonneg_through u T p hInit (hs.trans (min_le_right _ _))
    have hInt : ‖∫ r in Ioc (0 : ℝ) (v : ℝ), realRepulsiveGenerator D f (p r.toNNReal)‖ ≤ U * (T : ℝ) := by
      rw [← intervalIntegral.integral_of_le v.coe_nonneg]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (v : ℝ)) (C := U)
        (f := fun r => realRepulsiveGenerator D f (p r.toNNReal)) (by
          intro r hr
          rw [uIoc_of_le v.coe_nonneg] at hr
          exact (hL _ (hV r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))).trans (le_max_left _ _))
      rw [sub_zero,abs_of_nonneg v.coe_nonneg] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hv) hU)
    calc
      _ ≤ (‖f (p v)‖ + ‖f (p 0)‖) + ‖∫ r in Ioc (0 : ℝ) (v : ℝ),
          realRepulsiveGenerator D f (p r.toNNReal)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M := by
        unfold M
        rw [two_mul]
        exact add_le_add (add_le_add ((hB _ (hV v le_rfl)).trans (le_max_left _ _))
          ((hB _ hInit).trans (le_max_left _ _))) hInt
  · rw [vandermondeStoppedDynkinTest_eq_zero D f u T t p (le_of_not_ge hInit),norm_zero]
    exact hM

/-- Dynamic identification on the actual assembled continuous law. It
requires only a compact nonnegative sensor region inside the physical
interval with no coinciding coordinates. A restart outside that region
gives an immediate zero stop. -/
theorem StrictVandermondeBrownianRow.stoppedDynkin_martingale
    {I : Interval} {D : Coefficients} {x : interiorStrictChamber I.carrier N}
    (A : StrictVandermondeBrownianRow D x) (ν : Measure Path) [IsProbabilityMeasure ν]
    (hRead : ∀ n : ℕ, IsProbabilityMeasure (A.tilt n) ∧
      ν.map (ContinuousPathHorizon.restrict n) = (A.tilt n).map
        (ContinuousPathHorizon.restrict n ∘ A.continuousPath))
    (hPos : ∀ z ∈ I.carrier, 0 ≤ D.a z)
    (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0)
    (hCompact : IsCompact {z : Fin N → ℝ | 0 ≤ u z})
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z)
    (hPhysical : ∀ z, 0 ≤ u z → ∀ i, z i ∈ I.carrier)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Martingale (vandermondeStoppedDynkinTest D f u T) G ν := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, T < n := exists_nat_gt T
  let F := constructedBrownianDriverFiltration (Fin N)
  let P := constructedBrownianDriverMeasure (Fin N)
  let Q := A.tilt n
  let X := A.path
  let U := vandermondeStoppedDynkinTest D f u T
  have hUa : StronglyAdapted G U := vandermondeStoppedDynkinTest_adapted D (hf.of_le (by decide)) u T
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability _
  let : IsProbabilityMeasure Q := (hRead n).1
  have hMeas : Measurable A.continuousPath := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((A.progressive.stronglyAdapted t).mono (F.le t)).measurable
  have hPast := continuousPositionFiltration_map_measurable F A.continuousPath A.progressive.stronglyAdapted
  have hUm : Martingale (fun t ω => U t (A.continuousPath ω)) F Q := by
    by_cases h0 : 0 ≤ u x.val
    · let ρ ω := continuousChartExit u T (A.continuousPath ω)
      have hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)) := by
        let g (t : ℝ≥0) (ω : ConstructedBrownianDriverSpace (Fin N)) := u (X t ω)
        exact boundedClosedExitTime_isStoppingTime_of_continuous F g
          (fun t => u.continuous.comp_stronglyMeasurable (A.progressive.stronglyAdapted t))
          (fun ω => u.continuous.comp (A.continuous ω)) T
      have hρT (ω : ConstructedBrownianDriverSpace (Fin N)) : ρ ω ≤ T :=
        continuousChartExit_le u T (A.continuousPath ω)
      have hNonneg : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, 0 ≤ u (X r ω) := by
        filter_upwards [A.initial] with ω hω r hr
        exact continuousChartExit_nonneg_through u T (A.continuousPath ω)
          (show 0 ≤ u (X 0 ω) by change 0 ≤ u (A.path 0 ω); rwa [hω]) hr
      have hρτ : ∀ᵐ ω ∂P, (ρ ω : WithTop ℝ≥0) < A.death ω := by
        filter_upwards [A.death_collision,hNonneg] with ω hω hu
        apply (hω _).mpr
        rintro ⟨r,hr,hc⟩
        exact hc (hDistinct _ (hu r hr))
      let K : Set (Fin N → ℝ) := {z | 0 ≤ u z} ∩ {z | Monotone z}
      let L : Set (ℝ × (Fin N → ℝ)) := Icc 0 (T : ℝ) ×ˢ K
      have hK : IsCompact K := hCompact.inter_right isClosed_monotone
      have hL : IsCompact L := isCompact_Icc.prod hK
      have hLstrict (p : ℝ × (Fin N → ℝ)) (hp : p ∈ L) : StrictMono p.2 :=
        hp.2.2.strictMono_of_injective (hDistinct _ hp.2.1)
      have hLa (p : ℝ × (Fin N → ℝ)) (hp : p ∈ L) (i : Fin N) : 0 ≤ D.a (p.2 i) :=
        hPos _ (hPhysical _ hp.2.1 i)
      have hTrace : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ),X r ω) ∈ L := by
        filter_upwards [hNonneg,hρτ,A.live] with ω hu hω hl r hr
        exact ⟨⟨r.coe_nonneg,NNReal.coe_le_coe.mpr (hr.trans (hρT ω))⟩,
          hu r hr,(hl r ((WithTop.coe_le_coe.mpr hr).trans_lt hω)).1.monotone⟩
      obtain ⟨hB,hBa,hInd,hCross,hJoint,_⟩ := constructedBrownianDrivers_contract (Fin N)
      exact vandermonde_compact_stopped_test_martingale (constructedBrownianDriver (Fin N)) hB F hBa
        hInd hCross hJoint D x X A.progressive (ae_of_all _ A.continuous)
        A.original_equation A.death A.death_stopping A.initial A.live A.likelihood_martingale
        hf ρ hρ n (fun ω => (hρT ω).trans hn.le) hρτ hL hLstrict hLa hTrace
    · apply (martingale_const F Q (0 : ℝ)).congr (fun t => (hUa t).comp_measurable (hPast t))
      intro t
      apply (withDensity_absolutelyContinuous _ _ : Q ≪ P).ae_le
      filter_upwards [A.initial] with ω hω
      exact (vandermondeStoppedDynkinTest_eq_zero D f u T t (A.continuousPath ω)
        (show u (X 0 ω) ≤ 0 by
          change u (A.path 0 ω) ≤ 0
          rw [hω]
          exact le_of_not_ge h0)).symm
  let ν' := Q.map A.continuousPath
  let : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  have hTransferred : Martingale U G ν' := Martingale.of_measurable_map A.continuousPath hMeas hPast hUa hUm
  have hRead' : ν'.map (ContinuousPathHorizon.restrict n) = ν.map (ContinuousPathHorizon.restrict n) := by
    rw [show ν' = Q.map A.continuousPath from rfl,Measure.map_map (measurable_restrict n) hMeas]
    exact (hRead n).2.symm
  exact martingale_of_equal_continuous_prefix_law n hRead'
    (fun t p q hpq => vandermondeStoppedDynkinTest_eq_of_prefix D f u T t p q
      fun r hr => hpq r (hr.trans hn.le))
    (fun t ht p => vandermondeStoppedDynkinTest_eq_after D f u T (hn.le.trans ht) hn.le p)
    hTransferred

#print axioms vandermondeStoppedDynkinTest_eq_zero
#print axioms StrictVandermondeBrownianRow.stoppedDynkin_martingale

end ExactSolIPS
