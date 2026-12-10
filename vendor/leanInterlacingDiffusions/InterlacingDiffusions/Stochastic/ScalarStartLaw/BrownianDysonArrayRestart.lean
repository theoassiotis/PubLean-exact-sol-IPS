module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayRestartBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayRestartMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayClosedMap

/-! Restart the physical Brownian array from a deterministic-time strict Gibbs observation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}

local notation "GRow" => GTInteriorRow (univ : Set ℝ)

/-- A process that agrees almost surely with an adapted one is adapted when
all null sets are initially in the original filtration. -/
theorem adapted_of_ae_eq_with_initial_nulls {E : Type*} [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} (hY : Adapted ℱ Y)
    (hXY : ∀ t, X t =ᵐ[μ] Y t)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) : Adapted ℱ X := by
  intro t A hA
  let Z : Set Ω := {ω | X t ω ≠ Y t ω}
  have hZ : μ Z = 0 := ae_iff.mp (hXY t)
  have ht : (0 : ℝ≥0) ≤ t := bot_le
  have hZt : MeasurableSet[ℱ t] Z := ℱ.mono ht _ (hNull _ hZ)
  have hSmall : MeasurableSet[ℱ t] ((X t ⁻¹' A) ∩ Z) :=
    ℱ.mono ht _ (hNull _ (measure_mono_null inter_subset_right hZ))
  have he : X t ⁻¹' A = ((X t ⁻¹' A) ∩ Z) ∪ ((Y t ⁻¹' A) \ Z) := by
    ext ω
    by_cases h : X t ω = Y t ω <;> simp [Z,h]
  rw [he]
  exact hSmall.union ((hY t hA).diff hZt)

/-- The closed map is adapted on the original completed filtration when
its pathwise version of each input agrees with the original adapted process. -/
theorem adapted_closedGTMap_of_ae_inputs (D : Ω → ClosedGTInputs)
    (V : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hV : ∀ n i, Adapted ℱ (V n i))
    (hDrive : ∀ᵐ ω ∂μ, ∀ n i t, (D ω).path n i t = V n i t ω)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) :
    ∀ n i, Adapted ℱ (fun t ω => closedGTMap (D ω) n i t) :=
  adapted_closedGTMap ℱ D fun n i =>
    adapted_of_ae_eq_with_initial_nulls (hV n i) (fun t => hDrive.mono fun _ h => h n i t) hNull

variable [IsProbabilityMeasure μ]

/-- If the current strict array has the Gibbs law, its actual path from
that deterministic time on equals the reflected Brownian array constructed
on the very same recentered drivers. Its law is the shifted source conclusion. -/
theorem exists_brownianGTArray_restart_closedGTMap {N : ℕ} {s : ℝ≥0}
    (H : BrownianGTShiftedBasis B ℱ μ N s) (D : Ω → ClosedGTInputs)
    (ξ : ∀ n, Ω → GRow n) (ν : Measure (GRow N)) [IsProbabilityMeasure ν]
    (hξ : ∀ n, Measurable[ℱ s] (ξ n))
    (hGibbs : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink brownianGTLink N)
    (hRead : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i, (ξ n ω).val i = closedGTMap (D ω) n i s)
    (hDrive : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i t,
      (D ω).path n i (s+t) - (D ω).path n i s = brownianGTShiftDriver B s n i t ω) :
    ∃ G : BrownianGTArrayOnBasis (B := brownianGTShiftDriver B s)
      H.brownian H.adapted H.increment_indep ξ N ν,
      ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ t, (G.ref n).path t ω = fun i => closedGTMap (D ω) n i (s+t) := by
  have hξ' (n : ℕ) : Measurable[brownianGTShiftFiltration ℱ s 0] (ξ n) := by
    rw [brownianGTShiftFiltration_apply,add_zero]
    exact hξ n
  have hArrayMeas : Measurable[ℱ s] (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) :=
    (hξ N).prodMk (@measurable_lowerRowsAt GRow _ Ω (ℱ s) (fun n _ => ξ n) (fun n _ => hξ n) 0 N)
  obtain ⟨G⟩ := exists_brownianGTArrayOnBasis
    (hB := H.brownian) (hBa := H.adapted) (hind := H.increment_indep)
    ξ N hξ' ν hGibbs H.paths_indep (H.indepFun_start hArrayMeas) H.null_initial
  let D' (ω : Ω) := closedGTRestartInputs (D ω) s
  have hD : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i t,
      (D' ω).path n i t = (ξ n ω).val i + brownianGTShiftDriver B s n i t ω := by
    filter_upwards [hRead,hDrive] with ω hR hB n hn i t
    change restartInput ((D ω).path n i) (closedGTMap (D ω) n i s) s t = _
    rw [restartInput_apply,hB n hn i t,← hR n hn i,add_comm]
  refine ⟨G,(G.ae_eq_closedGTMap D' hD).mono fun ω h n hn t => ?_⟩
  funext i
  rw [h n hn t i,closedGTMap_restart_eq,restartContinuous_apply]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
