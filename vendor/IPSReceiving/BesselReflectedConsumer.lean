import BesselDensityConsumer
import ExactSolIPS.BesselPrimitiveBridge
import ExactSolIPS.BesselSeriesMoments

open Filter MeasureTheory Set
open ExactSolIPS
open scoped NNReal ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Equation (69) in the exact left and signed-right primitive conventions
of the interlacing-array kernel. -/
theorem besselSeries_leftIntegral_eq_neg_rightIntegral {δ : ℝ} (hδ : 2 ≤ δ)
    {t : ℝ≥0} (ht : 0 < t) {x y : ℝ}
    (hx : x ∈ positiveHalfLine.carrier) (hy : y ∈ positiveHalfLine.carrier) :
    leftIntegral positiveHalfLine 1 (besselDensitySeries (δ/2-1) t x) y =
      -rightIntegral positiveHalfLine 1 (fun z => besselDensitySeries ((δ+2)/2-1) t z y) x := by
  have hx₀ := positiveHalfLine_mem_iff.mp hx
  have hy₀ := positiveHalfLine_mem_iff.mp hy
  have h := besselSeries_lowerCDF_eq_upperTail hδ ht hx₀ hy₀
  rw [Ioi_inter_Iic, integral_Ioc_eq_integral_Ioo] at h
  rw [leftIntegral_halfLine_succ 0]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at *
  have hSet : Ioi (0 : ℝ) ∩ Ioi x = Ioi x :=
    inter_eq_right.mpr (Ioi_subset_Ioi hx₀.le)
  simpa [rightIntegral, positiveHalfLine_carrier, hSet] using h

set_option maxHeartbeats 1100000 in
/-- Equations (67)–(70) and (23) identify the special BESQ kernel with
(15). The two density-version hypotheses name the positive and killed
coordinate law comparisons and are only required on the physical carrier. -/
theorem besselKernel_eq_reflectedKernel_of_densityVersions {N : ℕ} {θ : ℝ} (hθ : 2 ≤ θ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (p : LevelTransitions positiveHalfLine (bessel θ) N) (t : ℝ≥0) (ht : 0 < t)
    (hPositive : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      EqOn (levelDensity p k t a) (besselDensitySeries ((θ+2*((N : ℝ)-k))/2-1) t a)
        positiveHalfLine.carrier)
    (hKilled : ∀ y ∈ positiveHalfLine.carrier, EqOn (q.density t y)
      (fun z => besselDensitySeries (θ/2+(N : ℝ)-1) t z y) positiveHalfLine.carrier)
    (x : Fin N → ℝ) (hx : Direction.down.chamber positiveHalfLine x)
    (u v : Fin N × ℝ) (hu : u.2 ∈ positiveHalfLine.carrier) :
    besselKernel θ q x t u v = reflectedKernel p x t u v := by
  let δ (k j : ℕ) := θ + 2 * ((N : ℝ) - k) + 2*j
  let s (k j : ℕ) := besselDensitySeries (δ k j / 2 - 1) t
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have hδ (k j : ℕ) (hk : k ≤ N) : 2 ≤ δ k j := by
    have hKN : (k : ℝ) ≤ N := by exact_mod_cast hk
    dsimp [δ]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hν (k j : ℕ) (hk : k ≤ N) : 0 ≤ δ k j/2-1 := by linarith [hδ k j hk]
  apply besselKernel_eq_reflectedKernel_of_shiftBlocks θ q p t s ?_ ?_ ?_ ?_ ?_ ?_ ?_ x hx u v hu
  · intro k hk hkn a ha
    simpa [s, δ] using (hPositive k hk hkn a ha).symm
  · intro k _ hkn j a ha
    exact polynomialWeightIntegrable_besselDensitySeries_row (hν k j hkn) ht₀
      (positiveHalfLine_mem_iff.mp ha)
  · intro k _ hkn j z hz
    exact polynomialWeightIntegrable_besselDensitySeries_column (hν k j hkn) ht₀
      (positiveHalfLine_mem_iff.mp hz)
  · intro k _ _ j
    rw [Measure.prod_restrict, positiveHalfLine_carrier]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
    exact (continuousOn_besselDensitySeries_pair _ _).comp continuous_swap.continuousOn
      (fun _ hz => ⟨hz.2,hz.1⟩)
  · intro k _ hkn j a ha z hz
    exact besselDensitySeries_nonnegative (by linarith [hν k j hkn]) ht₀
      (positiveHalfLine_mem_iff.mp ha).le (positiveHalfLine_mem_iff.mp hz)
  · intro k _ hkn j a ha z hz
    have he : δ k (j+1) = δ k j + 2 := by simp [δ, Nat.cast_add]; ring
    simpa only [s, he] using besselSeries_leftIntegral_eq_neg_rightIntegral (hδ k j hkn) ht ha hz
  · intro k _ _ a ha y hy
    have he : δ k k/2-1 = θ/2+(N : ℝ)-1 := by dsimp [δ]; ring
    simpa only [s, he] using (hKilled y hy ha).symm

/-- A pointwise identity on the physical product changes neither the
absolute integrability of the Fredholm minors nor the value of the series. -/
theorem HasFredholmValue.congr_on_carrier {I : Interval} {M : ℕ}
    {K L : (Fin M × ℝ) → (Fin M × ℝ) → ℝ} {v : ℝ} (h : HasFredholmValue I K v)
    (hEq : ∀ u w, u.2 ∈ I.carrier → w.2 ∈ I.carrier → K u w = L u w) :
    HasFredholmValue I L v := by
  let : SigmaFinite (spaceMeasure I M) := by unfold spaceMeasure; infer_instance
  have hI : ∀ᵐ u : Fin M × ℝ ∂spaceMeasure I M, u.2 ∈ I.carrier := by
    change ∀ᵐ u : Fin M × ℝ ∂Measure.count.prod (volume.restrict I.carrier), u.2 ∈ I.carrier
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem I.measurableSet_carrier)
  have he (k : ℕ) : fredholmMinor K k =ᵐ[Measure.pi fun _ : Fin k => spaceMeasure I M]
      fredholmMinor L k := by
    have hProd : ∀ᵐ u : Fin k → Fin M × ℝ ∂Measure.pi (fun _ : Fin k => spaceMeasure I M),
        ∀ i, (u i).2 ∈ I.carrier := by
      rw [ae_all_iff]
      exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => spaceMeasure I M) i).ae hI
    filter_upwards [hProd] with u hu
    simp only [fredholmMinor, hEq (u _) (u _) (hu _) (hu _)]
  refine ⟨fun k => (h.1 k).congr (he k), ?_⟩
  convert h.2 using 1
  ext k
  rw [integral_congr_ae (he k)]

/-- The gap-probability part of Theorem 1.6 from the genuine descending
reflected formula and its checked scalar version comparisons. -/
theorem besselFredholm_of_reflected_and_densityVersions {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} {θ : ℝ} (hθ : 2 ≤ θ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (p : LevelTransitions positiveHalfLine (bessel θ) N) (t : ℝ≥0) (ht : 0 < t)
    (hPositive : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      EqOn (levelDensity p k t a) (besselDensitySeries ((θ+2*((N : ℝ)-k))/2-1) t a)
        positiveHalfLine.carrier)
    (hKilled : ∀ y ∈ positiveHalfLine.carrier, EqOn (q.density t y)
      (fun z => besselDensitySeries (θ/2+(N : ℝ)-1) t z y) positiveHalfLine.carrier)
    (x : Fin N → ℝ) (hx : Direction.down.chamber positiveHalfLine x)
    (P : Process Ω N) (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (hReflected : HasFredholmValue positiveHalfLine (cutoffKernel .down n z (reflectedKernel p x t))
      (eventProbability .down P t n z)) :
    HasFredholmValue positiveHalfLine (cutoffKernel .down n z (besselKernel θ q x t))
      (eventProbability .down P t n z) := by
  apply HasFredholmValue.congr_on_carrier hReflected
  intro u v hu _
  unfold cutoffKernel
  rw [besselKernel_eq_reflectedKernel_of_densityVersions hθ q p t ht hPositive hKilled x hx _ _ hu]

#print axioms besselSeries_leftIntegral_eq_neg_rightIntegral
#print axioms besselKernel_eq_reflectedKernel_of_densityVersions
#print axioms besselFredholm_of_reflected_and_densityVersions
