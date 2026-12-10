module

public import ExactSolIPS.ReflectedArrayMirror
public import ExactSolIPS.ReflectedEdgeLaws

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ExactSolIPS

noncomputable section

/-- The positive-time terminal chamber for each reflected edge law. -/
def strictReflectedTransitionChamber (d : Direction) (I : Interval) (N : ℕ) :
    Set (Fin N → ℝ) :=
  {y | (∀ i, y i ∈ I.carrier) ∧
    match d with
    | .up => StrictMono y
    | .down => StrictAnti y}

theorem measurableSet_strictReflectedTransitionChamber (d : Direction) (I : Interval) (N : ℕ) :
    MeasurableSet (strictReflectedTransitionChamber d I N) := by
  have hI : MeasurableSet {y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) I.measurableSet_carrier)
  cases d
  · change MeasurableSet ({y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} ∩ {y | StrictMono y})
    refine hI.inter ?_
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · change MeasurableSet ({y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} ∩ {y | StrictAnti y})
    refine hI.inter ?_
    simp only [StrictAnti, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- Coordinate contact planes have zero Lebesgue measure. The strict
terminal carrier therefore gives the weak-chamber measure used in IPS. -/
theorem reflectedTransitionMeasure_eq_strict (d : Direction) (I : Interval) (N : ℕ) :
    reflectedTransitionMeasure d I N =
      volume.restrict (strictReflectedTransitionChamber d I N) := by
  rw [reflectedTransitionMeasure, volume_pi]
  apply Measure.restrict_congr_set
  filter_upwards [ae_injective_pi_fin_real (volume : Measure ℝ) N] with y hy
  apply propext
  cases d
  · change ((∀ i, y i ∈ I.carrier) ∧ Monotone y) ↔
      ((∀ i, y i ∈ I.carrier) ∧ StrictMono y)
    exact ⟨fun h => ⟨h.1, h.2.strictMono_of_injective hy⟩, fun h => ⟨h.1, h.2.monotone⟩⟩
  · change ((∀ i, y i ∈ I.carrier) ∧ Antitone y) ↔
      ((∀ i, y i ∈ I.carrier) ∧ StrictAnti y)
    exact ⟨fun h => ⟨h.1, h.2.strictAnti_of_injective hy⟩, fun h => ⟨h.1, h.2.antitone⟩⟩

/-- The lower primitive can use the closed cutoff of the source edge kernel. -/
theorem leftIntegral_eq_closedTail (I : Interval) {m : ℕ} (hm : 0 < m)
    (f : ℝ → ℝ) (y : ℝ) :
    leftIntegral I m f y =
      ∫ z in I.carrier ∩ Iic y, (y-z) ^ (m-1) / ((m-1).factorial : ℝ) * f z := by
  let g := fun z : ℝ => (y-z) ^ (m-1) / ((m-1).factorial : ℝ) * f z
  have h : (fun z => leftIntegralKernel m y z * f z) = (Iio y).indicator g := by
    funext z
    by_cases hz : z < y <;> simp [leftIntegralKernel, Set.indicator, hz, g]
  rw [leftIntegral, ite_eq_right hm.ne', h, integral_indicator measurableSet_Iio]
  rw [Measure.restrict_restrict measurableSet_Iio, inter_comm]
  apply congrArg (fun μ : Measure ℝ => ∫ z, g z ∂μ)
  apply Measure.restrict_congr_set
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) y] with z hz
  exact propext (and_congr_right' (lt_iff_le_and_ne.trans (and_iff_left hz)))

/-- The signed upper primitive equals the negative closed integral
of powers of the terminal point minus the integration variable. -/
theorem rightIntegral_eq_closedTail (I : Interval) {m : ℕ} (hm : 0 < m)
    (f : ℝ → ℝ) (y : ℝ) :
    rightIntegral I m f y =
      -(∫ z in I.carrier ∩ Ici y, (y-z) ^ (m-1) / ((m-1).factorial : ℝ) * f z) := by
  let g := fun z : ℝ => (z-y) ^ (m-1) / ((m-1).factorial : ℝ) * f z
  have hMeasure : (volume : Measure ℝ).restrict (I.carrier ∩ Ioi y) =
      volume.restrict (I.carrier ∩ Ici y) := by
    apply Measure.restrict_congr_set
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) y] with z hz
    exact propext (and_congr_right' (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm hz))))
  have hNeg (z : ℝ) :
      (y-z) ^ (m-1) / ((m-1).factorial : ℝ) * f z = (-1 : ℝ) ^ (m-1) * g z := by
    rw [show y-z = -(z-y) by ring, neg_pow]
    unfold g
    ring
  rw [rightIntegral, ite_eq_right hm.ne', hMeasure]
  simp_rw [hNeg, integral_const_mul]
  have hPow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m-1)) := by
    calc
      (-1 : ℝ) ^ m = (-1 : ℝ) ^ ((m-1)+1) := congrArg ((-1 : ℝ) ^ ·) (by omega)
      _ = -((-1 : ℝ) ^ (m-1)) := by rw [pow_succ]; ring
  rw [hPow, neg_mul]

/-- Terminal entries depend only on the density on the open physical
interval, including for arrival derivatives of arbitrary finite order. -/
theorem reflectedDifferintegral_congr_on (d : Direction) (I : Interval)
    (j i : ℕ) {f g : ℝ → ℝ} (hfg : EqOn f g I.carrier) {y : ℝ} (hy : y ∈ I.carrier) :
    reflectedDifferintegral d I j i f y = reflectedDifferintegral d I j i g y := by
  have hd : ∀ k, iteratedDeriv k f y = iteratedDeriv k g y := by
    have he : f =ᶠ[𝓝 y] g := by
      filter_upwards [I.isOpen_carrier.mem_nhds hy] with z hz using hfg hz
    exact fun k => he.iteratedDeriv_eq k
  cases d
  · simp only [reflectedDifferintegral, leftDifferintegral]
    split
    · exact leftIntegral_congr_on I hfg _ y hy
    · exact hd _
  · simp only [reflectedDifferintegral]
    split
    · by_cases h : i-j = 0
      · simpa only [rightIntegral, h, ite_true] using hfg hy
      · rw [rightIntegral_eq_closedTail I (Nat.pos_of_ne_zero h),
          rightIntegral_eq_closedTail I (Nat.pos_of_ne_zero h)]
        congr 1
        apply setIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Ici)
        intro z hz
        simp only [hfg hz.1]
    · exact hd _

/-- A nonnegative Lebesgue determinant law on the strict terminal
carrier supplies the signed Borel-set identity required by IPS. -/
theorem hasReflectedDeterminantLaw_of_strict_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N : ℕ}
    (d : Direction) (p : LevelTransitions I C N) (x : Fin N → ℝ)
    (P : Process Ω N) (t : ℝ≥0)
    (hD : AEMeasurable (reflectedTransitionDeterminant d p t x)
      (volume.restrict (strictReflectedTransitionChamber d I N)))
    (hn : ∀ y ∈ strictReflectedTransitionChamber d I N, 0 ≤ reflectedTransitionDeterminant d p t x y)
    (hLaw : P.law.map (P.path t) = (volume.restrict (strictReflectedTransitionChamber d I N)).withDensity
      (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d p t x y))) :
    HasReflectedDeterminantLaw d p x P t := by
  let S := strictReflectedTransitionChamber d I N
  let μ : Measure (Fin N → ℝ) := volume.restrict S
  let D := reflectedTransitionDeterminant d p t x
  let r := fun y => ENNReal.ofReal (D y)
  have hr : AEMeasurable r μ := hD.ennreal_ofReal
  have hf : ∀ᵐ y ∂μ, r y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hNonneg : ∀ᵐ y ∂μ, 0 ≤ D y :=
    (ae_restrict_mem (measurableSet_strictReflectedTransitionChamber d I N)).mono hn
  have hReal : ∀ᵐ y ∂μ, (r y).toReal • (1 : ℝ) = D y :=
    hNonneg.mono fun _ hy => by simp [r, ENNReal.toReal_ofReal hy]
  have hAdapted := (P.adapted t).mono (P.filtration.le t)
  have hPath : Measurable (P.path t) := hAdapted.measurable
  have hProbability := (Measure.isProbabilityMeasure_map_iff hPath.aemeasurable).2
    P.probabilityLaw
  have hi : Integrable (fun _ : Fin N → ℝ => (1 : ℝ)) (μ.withDensity r) := by
    rw [← hLaw]
    let : IsProbabilityMeasure (P.law.map (P.path t)) := hProbability
    exact integrable_const _
  unfold HasReflectedDeterminantLaw
  rw [reflectedTransitionMeasure_eq_strict]
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hr hf).1 hi).congr hReal, hNonneg, ?_⟩
  intro B hB
  calc
    (P.law (P.path t ⁻¹' B)).toReal = ∫ _ in B, (1 : ℝ) ∂(μ.withDensity r) := by
      rw [setIntegral_one_eq_measureReal, measureReal_def, ← hLaw, Measure.map_apply hPath hB]
    _ = ∫ y in B, (r y).toReal • (1 : ℝ) ∂μ := by
      rw [restrict_withDensity hB, integral_withDensity_eq_integral_toReal_smul₀
        (hr.mono_ac Measure.restrict_le_self.absolutelyContinuous)
        (ae_mono Measure.restrict_le_self hf)]
    _ = ∫ y in B, D y ∂μ := integral_congr_ae (ae_mono Measure.restrict_le_self hReal)

/-- A fixed-time equality of actual observed laws transports all
signed determinant tests to a different probability space. -/
theorem HasReflectedDeterminantLaw.of_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {I : Interval} {C : Coefficients} {N : ℕ}
    {d : Direction} {p : LevelTransitions I C N} {x : Fin N → ℝ}
    {P : Process Ω N} {Q : Process Ω' N} {t : ℝ≥0}
    (h : HasReflectedDeterminantLaw d p x P t)
    (hLaw : Q.law.map (Q.path t) = P.law.map (P.path t)) :
    HasReflectedDeterminantLaw d p x Q t := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro B hB
  have hp : Measurable (P.path t) := ((P.adapted t).mono (P.filtration.le t)).measurable
  have hq : Measurable (Q.path t) := ((Q.adapted t).mono (Q.filtration.le t)).measurable
  rw [← Measure.map_apply hq hB, hLaw, Measure.map_apply hp hB]
  exact h.2.2 B hB

end
end ExactSolIPS
