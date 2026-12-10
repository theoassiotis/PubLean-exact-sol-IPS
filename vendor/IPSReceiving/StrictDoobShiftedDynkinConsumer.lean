import StrictDoobRestartLawConsumer
import MatrixBougerol.CanonicalItoTimeShiftBase
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Whole-path restart, retaining the original earlier event, transports
a compact stopped Dynkin martingale to every positive deterministic tail. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open scoped NNReal ENNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

namespace ExactSolIPS

variable {N : ℕ}

local notation "Path" => C(ℝ≥0,Fin N → ℝ)
local notation "G" => continuousPositionFiltration (Fin N → ℝ)

/-- Ordinary time translation for the exact real Lebesgue integral on a
nonnegative elapsed interval. -/
theorem vandermonde_setIntegral_shift (g : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), g (s+r.toNNReal)) =
      ∫ r in Ioc (s : ℝ) ((s+t : ℝ≥0) : ℝ), g r.toNNReal := by
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  have hu : (s : ℝ) ≤ (s+t : ℝ≥0) := by exact_mod_cast (show s ≤ s+t from le_self_add)
  rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le hu]
  calc
    _ = ∫ r in (0 : ℝ)..(t : ℝ), g (((s : ℝ)+r).toNNReal) := by
      rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change g (s+r.toNNReal) = g (((s : ℝ)+r).toNNReal)
      rw [Real.toNNReal_add s.coe_nonneg hr.1.le,Real.toNNReal_coe]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left (f := fun r => g r.toNNReal), add_zero, NNReal.coe_add]

/-- On a surviving stopped prefix, the literal generator is continuous
through the closed chart boundary, which is still away from collisions. -/
private theorem vandermondeGenerator_integrable_on_chartPrefix
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0)
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z)
    (p : Path) (hStart : 0 ≤ u (p 0)) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ continuousChartExit u T p) :
    IntervalIntegrable (fun r : ℝ => realRepulsiveGenerator D f (p r.toNNReal)) volume (a : ℝ) (b : ℝ) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (NNReal.coe_le_coe.mpr hab)
  apply (realRepulsiveGenerator_continuousOn_injective D hf).comp
    (p.continuous.comp continuous_real_toNNReal).continuousOn
  intro r hr
  exact hDistinct _ (continuousChartExit_nonneg_through u T p hStart
    ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hb))

private theorem vandermondeStoppedDynkinTest_increment
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (u : C((Fin N → ℝ),ℝ)) (T : ℝ≥0)
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z) (p : Path)
    {r t : ℝ≥0} (hrt : r ≤ t) (hr : r < continuousChartExit u T p) :
    vandermondeStoppedDynkinTest D f u T t p - vandermondeStoppedDynkinTest D f u T r p =
      vandermondeStoppedDynkinTest D f u (T-r) (t-r) (shift r p) := by
  let ρ := continuousChartExit u T p
  let b := min t ρ
  have hrb : r ≤ b := le_min hrt hr.le
  have hStart : 0 ≤ u (p 0) :=
    (boundedClosedExitTime_before (fun t (p : Path) => u (p t)) T p 0 (bot_le.trans_lt hr)).le
  have hB (a : ℝ≥0) (ha : a ≤ b) :=
    vandermondeGenerator_integrable_on_chartPrefix D hf u T hDistinct p hStart ha (min_le_right t ρ)
  have hBr := vandermondeGenerator_integrable_on_chartPrefix D hf u T hDistinct p hStart
    (show (0 : ℝ≥0) ≤ r from bot_le) hr.le
  let v := min (t-r) (continuousChartExit u (T-r) (shift r p))
  have hv : r+v = b := by
    unfold v b
    rw [continuousChartExit_shift_eq u p hr, add_min,add_tsub_cancel_of_le hrt,add_tsub_cancel_of_le hr.le]
  let g (a : ℝ≥0) := realRepulsiveGenerator D f (p a)
  have hI : (∫ q in Ioc (0:ℝ) (b:ℝ), g q.toNNReal) =
      (∫ q in Ioc (0:ℝ) (r:ℝ), g q.toNNReal) + ∫ q in Ioc (r:ℝ) (b:ℝ), g q.toNNReal := by
    change IntervalIntegrable (fun q : ℝ => g q.toNNReal) volume (0 : ℝ) (r : ℝ) at hBr
    have h := intervalIntegral.integral_add_adjacent_intervals hBr (hB r hrb)
    rw [intervalIntegral.integral_of_le r.coe_nonneg,intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hrb),
      intervalIntegral.integral_of_le b.coe_nonneg] at h
    exact h.symm
  have htI := vandermonde_setIntegral_shift g r v
  rw [hv] at htI
  unfold vandermondeStoppedDynkinTest
  change (f (p b) - f (p 0) - ∫ z in Ioc (0:ℝ) (b:ℝ), g z.toNNReal) -
    (f (p (min r ρ)) - f (p 0) - ∫ z in Ioc (0:ℝ) ((min r ρ : ℝ≥0):ℝ), g z.toNNReal) =
    f (p (r+v)) - f (p (r+0)) - ∫ z in Ioc (0:ℝ) (v:ℝ), g (r+z.toNNReal)
  rw [min_eq_left hr.le,hv,add_zero,htI,hI]
  ring

/-- A compact-chart stopped test restarted at a deterministic positive
time is a martingale in the original shifted natural filtration. The
earlier event is retained along with survival through its observation
time, so this does not reduce to the marginal tail law. -/
theorem shifted_vandermondeStoppedDynkin_martingale
    {J : Type*} [MeasurableSpace J]
    (ν : Measure Path) [IsProbabilityMeasure ν] (κ : Kernel J Path) [IsMarkovKernel κ]
    (Z : ℝ≥0 → Path → J)
    (hRestart : HasVandermondePositionRestarts ν κ Z)
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (u : C((Fin N → ℝ),ℝ)) (T s : ℝ≥0) (hs : 0 < s)
    (hCompact : IsCompact {z : Fin N → ℝ | 0 ≤ u z})
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z)
    (hRows : ∀ z d, Martingale (vandermondeStoppedDynkinTest D f u d) G (κ z)) :
    Martingale (fun t p => vandermondeStoppedDynkinTest D f u T t (shift s p))
      (shiftedFiltration G s) ν := by
  let F := shiftedFiltration G s
  let X (t : ℝ≥0) (p : Path) := shift s p t
  let U (t : ℝ≥0) (p : Path) := vandermondeStoppedDynkinTest D f u T t (shift s p)
  have hXa : StronglyAdapted F X := fun t => continuousPositionFiltration_adapted (s+t)
  have hPull := continuousPositionFiltration_map_measurable F (shift s) hXa
  have hUa : StronglyAdapted F U := fun t =>
    (vandermondeStoppedDynkinTest_adapted D hf u T t).comp_measurable (hPull t)
  obtain ⟨B,_,hBound⟩ := exists_bound_vandermondeStoppedDynkinTest D hf u T hCompact hDistinct
  have hUi (t : ℝ≥0) : Integrable (U t) ν :=
    Integrable.of_bound ((hUa t).mono (F.le t)).aestronglyMeasurable B
      (ae_of_all _ fun p => hBound t (shift s p))
  refine ⟨hUa,fun r t hrt => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le r) (hUi t)
    (fun _ _ _ => (hUi r).integrableOn) ?_ (hUa r).aestronglyMeasurable
  intro A hA _
  let ρ (p : Path) := continuousChartExit u T (shift s p)
  have hStop : IsStoppingTime F (fun p => (ρ p : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous F (fun t (p : Path) => u (X t p))
      (fun t => u.continuous.comp_stronglyMeasurable (hXa t))
      (fun p => u.continuous.comp (shift s p).continuous) T
  let S : Set Path := {p | r < ρ p}
  have hS : MeasurableSet[F r] S := by
    have h := hStop.measurableSet_gt r
    simpa only [WithTop.coe_lt_coe] using h
  let W := vandermondeStoppedDynkinTest D f u (T-r) (t-r)
  have hWm : Measurable W := ((vandermondeStoppedDynkinTest_adapted D hf u (T-r) (t-r)).mono
    ((continuousPositionFiltration (Fin N → ℝ)).le (t-r))).measurable
  have hDelta (p : Path) : U t p - U r p = S.indicator (W ∘ shift (s+r)) p := by
    by_cases hρ : p ∈ S
    · rw [indicator_of_mem hρ]
      have he := vandermondeStoppedDynkinTest_increment D hf u T hDistinct (shift s p) hrt hρ
      rwa [shift_shift] at he
    · rw [indicator_of_notMem hρ]
      have hh : ρ p ≤ r := le_of_not_gt hρ
      simp only [U,vandermondeStoppedDynkinTest,show continuousChartExit u T (shift s p) = ρ p from rfl,
        min_eq_right hh,min_eq_right (hh.trans hrt),sub_self]
  have hRead := hRestart (s+r) (hs.trans_le le_self_add) (A ∩ S) (hA.inter hS)
  have hS' : MeasurableSet S := F.le r _ hS
  have hZero (z : J) : (∫ p, W p ∂κ z) = 0 := by
    have hh := (hRows z (T-r)).setIntegral_eq (show (0 : ℝ≥0) ≤ t-r from bot_le)
      (@MeasurableSet.univ Path (continuousPositionFiltration (Fin N → ℝ) 0))
    rw [setIntegral_univ,setIntegral_univ] at hh
    rw [← hh]
    simp [vandermondeStoppedDynkinTest]
  obtain ⟨K,_,hBound'⟩ := exists_bound_vandermondeStoppedDynkinTest D hf u (T-r) hCompact hDistinct
  let η := (ν.restrict (A ∩ S)).map (Z (s+r))
  have hInt : Integrable W (κ ∘ₘ η) :=
    Integrable.of_bound hWm.aestronglyMeasurable K (ae_of_all _ (hBound' (t-r)))
  have hComp : (∫ p, W p ∂(κ ∘ₘ η)) = ∫ z, (∫ p, W p ∂κ z) ∂η := by
    rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
    exact Kernel.integral_comp hInt
  have hI : (∫ p in A, (U t p - U r p) ∂ν) = 0 := by
    simp only [hDelta,setIntegral_indicator hS']
    change (∫ p, W (shift (s+r) p) ∂ν.restrict (A ∩ S)) = 0
    rw [← integral_map (measurable_shift (s+r)).aemeasurable hWm.aestronglyMeasurable,hRead,hComp]
    simp only [hZero,integral_zero]
  have hSInt := integral_sub (μ := ν.restrict A) (hUi t).integrableOn (hUi r).integrableOn
  rw [hSInt] at hI
  linarith only [hI]

#print axioms shifted_vandermondeStoppedDynkin_martingale

end ExactSolIPS
