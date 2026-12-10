module

public import ExactSolIPS.BesselSeriesDerivatives
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The integrated arrival jet of the positive BESQ density. Under transposition
it is the starting-coordinate jet of the killed density in §4.4. -/
def besselIntegratedJet (w : ℝ → ℝ) (ν t : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), w z * iteratedDeriv m (besselDensitySeries ν t z) y

private theorem boundedWeight_majorant {ν t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) (w : ℝ → ℝ) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) volume ∧
      ∀ z ∈ Ioi (0 : ℝ), ∀ y ∈ Ioc (0 : ℝ) A,
        ‖w z * iteratedDeriv m (besselDensitySeries ν t z) y‖ ≤ B z := by
  let q : Polynomial ℝ := Polynomial.C C * (1 + X^2)^d
  obtain ⟨B,hInt,hB⟩ := besselDensitySeries_weighted_derivative_majorant ht hA m hm q
  refine ⟨B,hInt,fun z hz y hy => ?_⟩
  have hq : 0 ≤ q.eval z := by simp only [q, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]; positivity
  apply le_trans _ (hB z hz y hy)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [q] using hBound z hz

private theorem jet_hasDerivAt (ν t z : ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (iteratedDeriv m (besselDensitySeries ν t z))
      (iteratedDeriv (m+1) (besselDensitySeries ν t z) y) y := by
  let f := besselDensitySeries ν t z
  have hSmooth := contDiffOn_besselDensitySeries_terminal ν t z
  have hm : (m : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
  have hD := hSmooth.differentiableOn_iteratedDerivWithin hm isOpen_Ioi.uniqueDiffOn y hy
  have he : iteratedDerivWithin m f (Ioi 0) =ᶠ[𝓝 y] iteratedDeriv m f := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hu
  rw [iteratedDeriv_succ]
  exact ((hD.differentiableAt (isOpen_Ioi.mem_nhds hy)).congr_of_eventuallyEq he.symm).hasDerivAt

private theorem weightedJet_measurable {ν t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun z => w z * iteratedDeriv m (besselDensitySeries ν t z) y) :=
  hw.mul (continuous_iteratedDeriv_besselDensitySeries_start ht hy m hm).measurable

theorem integrable_besselIntegratedJet {ν t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    IntegrableOn (fun z => w z * iteratedDeriv m (besselDensitySeries ν t z) y) (Ioi 0) volume := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht (show 0 < y+1 by linarith) m hm w d hC hBound
  apply hInt.mono' (weightedJet_measurable ht hy m hm hw).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  exact hB z hz y ⟨hy,by linarith⟩

/-- Uniform domination also gives continuity of every integrated jet, including
at the highest admissible derivative. -/
theorem continuousOn_besselIntegratedJet {ν t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    ContinuousOn (besselIntegratedJet w ν t m) (Ioc 0 A) := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht hA m hm w d hC hBound
  apply continuousOn_of_dominated (bound := B)
  · exact fun y hy => (weightedJet_measurable ht hy.1 m hm hw).aestronglyMeasurable
  · intro y hy
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact hB z hz y hy
  · exact hInt
  · exact Eventually.of_forall fun z y hy =>
      ((jet_hasDerivAt ν t z m hy.1).continuousAt.const_mul (w z)).continuousWithinAt

/-- Every admissible integrated jet is locally integrable all the way to the
entrance endpoint; the endpoint value itself has no effect. -/
theorem integrableOn_besselIntegratedJet_Ioc {ν t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    IntegrableOn (besselIntegratedJet w ν t m) (Ioc 0 A) volume := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht hA m hm w d hC hBound
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((continuousOn_besselIntegratedJet ht hA m hm w hw d hC hBound).aestronglyMeasurable measurableSet_Ioc)
    (∫ z in Ioi (0 : ℝ), B z)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  apply norm_integral_le_of_norm_le hInt
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  exact hB z hz y hy

/-- The explicit polynomial majorant justifies the next derivative under the
integral for every order through the boundary exponent. -/
theorem hasDerivAt_besselIntegratedJet {ν t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (m : ℕ) (hm : ((m+1 : ℕ) : ℝ) ≤ ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    HasDerivAt (besselIntegratedJet w ν t m) (besselIntegratedJet w ν t (m+1) y) y := by
  have hm0 : (m : ℝ) ≤ ν := by push_cast at hm; linarith
  let A := y+1
  let s := Ioo (0 : ℝ) A
  have hys : s ∈ 𝓝 y := Ioo_mem_nhds hy (by dsimp [A]; linarith)
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht (show 0 < A by dsimp [A]; linarith)
    (m+1) hm w d hC hBound
  have hMeas : ∀ᶠ u in 𝓝 y, AEStronglyMeasurable
      (fun z => w z * iteratedDeriv m (besselDensitySeries ν t z) u) (volume.restrict (Ioi 0)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    exact (weightedJet_measurable ht hu m hm0 hw).aestronglyMeasurable
  have hDom : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ∀ u ∈ s,
      ‖w z * iteratedDeriv (m+1) (besselDensitySeries ν t z) u‖ ≤ B z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact fun u hu => hB z hz u ⟨hu.1,hu.2.le⟩
  have hDiff : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ∀ u ∈ s,
      HasDerivAt (fun v => w z * iteratedDeriv m (besselDensitySeries ν t z) v)
        (w z * iteratedDeriv (m+1) (besselDensitySeries ν t z) u) u :=
    Filter.Eventually.of_forall fun z u hu => (jet_hasDerivAt ν t z m hu.1).const_mul (w z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hys hMeas
    (integrable_besselIntegratedJet ht hy m hm0 w hw d hC hBound)
    ((weightedJet_measurable ht hy (m+1) hm hw).aestronglyMeasurable)
    hDom hInt hDiff).2

/-- The integrated jets are the actual iterated derivatives on the positive
interior. The equality is proved locally at every derivative step. -/
theorem iteratedDeriv_besselIntegratedJet_zero {ν t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    iteratedDeriv m (besselIntegratedJet w ν t 0) y = besselIntegratedJet w ν t m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    have hm0 : (m : ℝ) ≤ ν := by push_cast at hm; linarith
    have he : iteratedDeriv m (besselIntegratedJet w ν t 0) =ᶠ[𝓝 y] besselIntegratedJet w ν t m := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
      exact ih hu hm0
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_besselIntegratedJet ht hy m hm w hw d hC hBound).deriv

private theorem eventually_endpoint_interval : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy hle
  exact ⟨hy,hle⟩

/-- A jet below the boundary exponent converges to zero after integration
against every measurable polynomially bounded test. -/
theorem besselIntegratedJet_tendsto_zero {ν t : ℝ} (ht : 0 < t)
    (m : ℕ) (hm : (m : ℝ) < ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    Tendsto (besselIntegratedJet w ν t m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht zero_lt_one m hm.le w d hC hBound
  have hMeas : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun z => w z * iteratedDeriv m (besselDensitySeries ν t z) y) (volume.restrict (Ioi 0)) :=
    eventually_endpoint_interval.mono fun y hy => (weightedJet_measurable ht hy.1 m hm.le hw).aestronglyMeasurable
  have hDom : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      ‖w z * iteratedDeriv m (besselDensitySeries ν t z) y‖ ≤ B z := by
    filter_upwards [eventually_endpoint_interval] with y hy
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact hB z hz y hy
  have hLim : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), Tendsto
      (fun y => w z * iteratedDeriv m (besselDensitySeries ν t z) y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := w z)).mul (besselDensitySeries_jet_zero t z m hm)
  have h := tendsto_integral_filter_of_dominated_convergence B hMeas hDom hInt hLim
  change Tendsto (besselIntegratedJet w ν t m) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ _z in Ioi (0 : ℝ), (0 : ℝ))) at h
  simpa only [integral_zero] using h

theorem integrable_besselIntegratedJet_criticalTrace {t : ℝ} (ht : 0 < t)
    (N : ℕ) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    IntegrableOn (fun z => w z * (Real.exp (-z/(2*t))/(2*t)^(N+1))) (Ioi 0) volume := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht zero_lt_one N le_rfl w d hC hBound
  have hMeas : Measurable (fun z => w z * (Real.exp (-z/(2*t))/(2*t)^(N+1))) := hw.mul (by fun_prop)
  apply hInt.mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  have hLim := (tendsto_const_nhds (x := w z)).mul (besselDensitySeries_critical_jet N ht z).1
  exact le_of_tendsto hLim.norm (eventually_endpoint_interval.mono fun y hy => hB z hz y hy)

/-- At the integer boundary exponent the top jet is the exact exponential
integral from the squared-Bessel correction in (71). -/
theorem besselIntegratedJet_critical_tendsto {t : ℝ} (ht : 0 < t)
    (N : ℕ) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    Tendsto (besselIntegratedJet w (N : ℝ) t N) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in Ioi (0 : ℝ), w z * (Real.exp (-z/(2*t))/(2*t)^(N+1)))) := by
  obtain ⟨B,hInt,hB⟩ := boundedWeight_majorant ht zero_lt_one N le_rfl w d hC hBound
  have hMeas : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun z => w z * iteratedDeriv N (besselDensitySeries (N : ℝ) t z) y)
      (volume.restrict (Ioi 0)) :=
    eventually_endpoint_interval.mono fun y hy =>
      (weightedJet_measurable ht hy.1 N le_rfl hw).aestronglyMeasurable
  have hDom : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      ‖w z * iteratedDeriv N (besselDensitySeries (N : ℝ) t z) y‖ ≤ B z := by
    filter_upwards [eventually_endpoint_interval] with y hy
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact hB z hz y hy
  have hLim : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), Tendsto
      (fun y => w z * iteratedDeriv N (besselDensitySeries (N : ℝ) t z) y) (𝓝[>] (0 : ℝ))
      (𝓝 (w z * (Real.exp (-z/(2*t))/(2*t)^(N+1)))) :=
    Filter.Eventually.of_forall fun z =>
      (tendsto_const_nhds (x := w z)).mul (besselDensitySeries_critical_jet N ht z).1
  exact tendsto_integral_filter_of_dominated_convergence B hMeas hDom hInt hLim

theorem iteratedDeriv_besselIntegratedJet_zero_tendsto {ν t : ℝ} (ht : 0 < t)
    (m : ℕ) (hm : (m : ℝ) < ν) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    Tendsto (iteratedDeriv m (besselIntegratedJet w ν t 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he : iteratedDeriv m (besselIntegratedJet w ν t 0) =ᶠ[𝓝[>] (0 : ℝ)]
      besselIntegratedJet w ν t m := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact iteratedDeriv_besselIntegratedJet_zero ht hy m hm.le w hw d hC hBound
  exact (besselIntegratedJet_tendsto_zero ht m hm w hw d hC hBound).congr' he.symm

theorem iteratedDeriv_besselIntegratedJet_critical_tendsto {t : ℝ} (ht : 0 < t)
    (N : ℕ) (w : ℝ → ℝ) (hw : Measurable w)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ Ioi (0 : ℝ), ‖w z‖ ≤ C*(1+z^2)^d) :
    Tendsto (iteratedDeriv N (besselIntegratedJet w (N : ℝ) t 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in Ioi (0 : ℝ), w z * (Real.exp (-z/(2*t))/(2*t)^(N+1)))) := by
  have he : iteratedDeriv N (besselIntegratedJet w (N : ℝ) t 0) =ᶠ[𝓝[>] (0 : ℝ)]
      besselIntegratedJet w (N : ℝ) t N := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact iteratedDeriv_besselIntegratedJet_zero ht hy N le_rfl w hw d hC hBound
  exact (besselIntegratedJet_critical_tendsto ht N w hw d hC hBound).congr' he.symm

end
end ExactSolIPS
