import StrictDoobShiftedDynkinConsumer
import VandermondeOccupationCutsConsumer
import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks

/-! The exact chart and gap stopping times for the weak-start occupation
argument are the compact stopped tests after each positive restart. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace ExactSolIPS

variable {N : ℕ}
local notation "Path" => C(ℝ≥0,Fin N → ℝ)
local notation "G" => continuousPositionFiltration (Fin N → ℝ)
local notation "readPosition" => (fun t (p : Path) => p t)

private def physicalSensor (l u : ℝ) : C((Fin N → ℝ),ℝ) :=
  ⟨vandermondeChartSensor l u,vandermondeChartSensor_continuous l u⟩

private def gapSensor (m : ℕ) : C((Fin N → ℝ),ℝ) :=
  ⟨fun z => vandermonde z - vandermondeOccupationThreshold m,
    (contDiff_vandermonde_generator 0).continuous.sub continuous_const⟩

/-- The joint sensor cuts off both the physical chart and the
positive Vandermonde threshold. -/
def vandermondeStrictChartSensor (l u : ℝ) (m : ℕ) : C((Fin N → ℝ),ℝ) :=
  ⟨fun z => min (physicalSensor l u z) (gapSensor m z),
    (physicalSensor l u).continuous.min (gapSensor m).continuous⟩

theorem vandermondeStrictChartSensor_in_Icc {l u : ℝ} (hlu : l ≤ u)
    (m : ℕ) (z : Fin N → ℝ) (hz : 0 ≤ vandermondeStrictChartSensor l u m z) (i : Fin N) :
    z i ∈ Icc l u :=
  mem_Icc_of_vandermondeChartSensor_nonneg hlu ((le_min_iff.mp hz).1) i

theorem vandermondeStrictChartSensor_isCompact {l u : ℝ} (hlu : l ≤ u) (m : ℕ) :
    IsCompact {z : Fin N → ℝ | 0 ≤ vandermondeStrictChartSensor l u m z} := by
  have hBox : IsCompact {z : Fin N → ℝ | ∀ i, z i ∈ Icc l u} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  exact hBox.of_isClosed_subset
    (isClosed_Ici.preimage (vandermondeStrictChartSensor l u m).continuous)
    fun z hz i => vandermondeStrictChartSensor_in_Icc hlu m z hz i

theorem vandermondeStrictChartSensor_injective (l u : ℝ) (m : ℕ) (z : Fin N → ℝ)
    (hz : 0 ≤ vandermondeStrictChartSensor l u m z) : Function.Injective z := by
  have hGap : 0 ≤ vandermonde z - vandermondeOccupationThreshold m := (le_min_iff.mp hz).2
  have hε : 0 < vandermondeOccupationThreshold m := by
    unfold vandermondeOccupationThreshold
    positivity
  have hV : 0 < vandermonde z := hε.trans_le (sub_nonneg.mp hGap)
  rw [← collisionSensor_pos_iff,collisionSensor,← ipsVandermonde_eq_upstream]
  positivity

private theorem vandermondeStrictOccupationClock_eq_shift_of_survival
    (l u : ℝ) (T s : ℝ≥0) (m : ℕ) (p : Path)
    (hs : s < vandermondeChartClock readPosition l u T p) :
    vandermondeStrictOccupationClock readPosition (vandermondeChartClock readPosition l u T) T s m p =
      s + continuousChartExit (vandermondeStrictChartSensor l u m) (T-s) (shift s p) := by
  change s < continuousChartExit (physicalSensor l u) T p at hs
  have hs' := continuousChartExit_shift_eq (physicalSensor l u) p hs
  have hh : s + continuousChartExit (physicalSensor l u) (T-s) (shift s p) =
      continuousChartExit (physicalSensor l u) T p := by
    rw [hs',add_tsub_cancel_of_le hs.le]
  have hMin : continuousChartExit (vandermondeStrictChartSensor l u m) (T-s) (shift s p) =
      min (continuousChartExit (physicalSensor l u) (T-s) (shift s p))
        (continuousChartExit (gapSensor m) T (shift s p)) := by
    have he := boundedClosedExitTime_min_sensor_horizon
      (fun t (p : Path) => physicalSensor l u (p t)) (fun t (p : Path) => gapSensor m (p t))
      (T-s) T (shift s p)
    change boundedClosedExitTime (fun t (p : Path) => min (physicalSensor l u (p t)) (gapSensor m (p t)))
      (T-s) (shift s p) = min (boundedClosedExitTime (fun t (p : Path) => physicalSensor l u (p t))
        (T-s) (shift s p)) (boundedClosedExitTime (fun t (p : Path) => gapSensor m (p t)) T (shift s p))
    simpa only [min_eq_left (tsub_le_self : T-s ≤ T)] using he
  change min (continuousChartExit (physicalSensor l u) T p)
    (s + continuousChartExit (gapSensor m) T (shift s p)) = _
  rw [← hh,min_add_add_left,hMin]

private theorem martingale_indicator_of_initial_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (A : Set Ω) (hA : MeasurableSet[F 0] A) :
    Martingale (fun t => A.indicator (M t)) F μ := by
  have hAm : MeasurableSet A := F.le 0 _ hA
  have hAa (t : ℝ≥0) : MeasurableSet[F t] A := F.mono bot_le _ hA
  have hI (t : ℝ≥0) := (hM.integrable t).indicator hAm
  have hAdapt : StronglyAdapted F (fun t => A.indicator (M t)) :=
    fun t => (hM.stronglyAdapted t).indicator (hAa t)
  refine ⟨hAdapt,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hI t)
    (fun _ _ _ => (hI s).integrableOn) ?_ (hAdapt s).aestronglyMeasurable
  intro B hB _
  simp only [setIntegral_indicator hAm]
  exact hM.setIntegral_eq hst (hB.inter (hAa s))

/-- The actual positive-time local Dynkin test used in the weak entrance
argument. Its clock is the physical chart exit cut by the positive-gap
exit; if the physical exit precedes the restart, the entire increment
and its generator integral are zero. -/
theorem vandermondeShiftedChartDynkin_martingale
    {J : Type*} [MeasurableSpace J]
    (ν : Measure Path) [IsProbabilityMeasure ν] (κ : Kernel J Path) [IsMarkovKernel κ]
    (Z : ℝ≥0 → Path → J) (hRestart : HasVandermondePositionRestarts ν κ Z)
    (D : Coefficients) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {l u : ℝ} (hlu : l ≤ u) (T s : ℝ≥0) (hs : 0 < s)
    (m : ℕ)
    (hRows : ∀ z d, Martingale (vandermondeStoppedDynkinTest D f (vandermondeStrictChartSensor l u m) d)
      G (κ z)) :
    let τ := vandermondeChartClock readPosition l u T
    let η := vandermondeStrictOccupationClock readPosition τ T s m
    Martingale (fun t p => f (p (min (s+t) (η p))) - f (p (min s (η p))) -
      ∫ r in Ioc (s : ℝ) ((min (s+t) (η p) : ℝ≥0) : ℝ), realRepulsiveGenerator D f (p r.toNNReal))
      (shiftedFiltration G s) ν := by
  intro τ η
  let φ := vandermondeStrictChartSensor (N := N) l u m
  let M (t : ℝ≥0) (p : Path) := vandermondeStoppedDynkinTest D f φ (T-s) t (shift s p)
  have hM : Martingale M (shiftedFiltration G s) ν :=
    shifted_vandermondeStoppedDynkin_martingale ν κ Z hRestart D hf φ (T-s) s hs
      (vandermondeStrictChartSensor_isCompact hlu m) (vandermondeStrictChartSensor_injective l u m) hRows
  let A : Set Path := {p | s < τ p}
  have hA : MeasurableSet[shiftedFiltration G s 0] A := by
    have hStop := vandermondeChartClock_isStoppingTime
      (X := readPosition) continuousPositionFiltration_adapted (fun p => p.continuous) l u T
    change MeasurableSet[continuousPositionFiltration (Fin N → ℝ) (s+0)] A
    rw [add_zero]
    simpa only [WithTop.coe_lt_coe] using hStop.measurableSet_gt s
  have hEq : (fun t p => f (p (min (s+t) (η p))) - f (p (min s (η p))) -
      ∫ r in Ioc (s : ℝ) ((min (s+t) (η p) : ℝ≥0) : ℝ), realRepulsiveGenerator D f (p r.toNNReal)) =
      fun t => A.indicator (M t) := by
    funext t p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]
      have hη : η p = s + continuousChartExit φ (T-s) (shift s p) :=
        vandermondeStrictOccupationClock_eq_shift_of_survival l u T s m p hp
      let v := min t (continuousChartExit φ (T-s) (shift s p))
      have hsm : min (s+t) (η p) = s+v := by rw [hη,min_add_add_left]
      have hsu : min s (η p) = s := min_eq_left (hη ▸ le_self_add)
      rw [hsm,hsu,← vandermonde_setIntegral_shift (fun r => realRepulsiveGenerator D f (p r)) s v]
      simp only [M,vandermondeStoppedDynkinTest,shift_apply,add_zero,v]
    · rw [indicator_of_notMem hp]
      have hη : η p ≤ s :=
        (vandermondeStrictOccupationClock_le readPosition τ T s m p).trans (le_of_not_gt hp)
      rw [min_eq_right hη,min_eq_right (hη.trans le_self_add)]
      have hE : Ioc (s : ℝ) (η p : ℝ) = ∅ := Ioc_eq_empty (not_lt.mpr (NNReal.coe_le_coe.mpr hη))
      simp only [hE,setIntegral_empty,sub_self]
  rw [hEq]
  exact martingale_indicator_of_initial_event hM A hA

#print axioms vandermondeShiftedChartDynkin_martingale

end ExactSolIPS
