module

public import InterlacingDiffusions.Stochastic.FellerEndpoint

/-! The source-inaccessible case of the Feller endpoint criterion on
the actual interior lifetime path. The proof uses source-local Dynkin on all
compact truncations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- If the lower Feller quantity `Σ` is infinite, the actual stochastic
path does not reach the lower physical boundary at a finite lifetime. -/
theorem lower_endpoint_measure_zero_of_fellerSigma_eq_top
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q = ⊤) :
    P {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)} = 0 := by
  have hC (z : ℝ) (hz : z ∈ I) :
      ‖scalarDiffusionGenerator a b (scalarFellerPotential a b c k q) z‖ ≤ (1 : ℝ) := by
    rw [R.fellerPotential_generator hc hk hq hz, norm_one]
  have hz := F.cutoff_arrival_measure_zero_of_lyapunov R _
    (R.fellerPotential_contDiffOn hc hk hq) (fun _ hz => R.fellerPotential_nonneg hc hk hq hz)
    1 (by simpa only [NNReal.coe_one] using hC) E.lower
    (E.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R hc hk hq hSigma)
  exact le_antisymm ((measure_mono_ae (F.lower_endpoint_ae_subset_cutoff_arrival hnull R)).trans_eq hz) bot_le

/-- The analogous criterion at the upper boundary of the actual path. -/
theorem upper_endpoint_measure_zero_of_fellerSigma_eq_top
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q = ⊤) :
    P {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω} = 0 := by
  have hC (z : ℝ) (hz : z ∈ I) :
      ‖scalarDiffusionGenerator a b (scalarFellerPotential a b c k q) z‖ ≤ (1 : ℝ) := by
    rw [R.fellerPotential_generator hc hk hq hz, norm_one]
  have hz := F.cutoff_arrival_measure_zero_of_lyapunov R _
    (R.fellerPotential_contDiffOn hc hk hq) (fun _ hz => R.fellerPotential_nonneg hc hk hq hz)
    1 (by simpa only [NNReal.coe_one] using hC) E.upper
    (E.fellerPotential_upper_tendsto_of_upperSigma_eq_top R hc hk hq hSigma)
  exact le_antisymm ((measure_mono_ae (F.upper_endpoint_ae_subset_cutoff_arrival hnull R)).trans_eq hz) bot_le

/-- If both Feller quantities `Σ` are infinite, the actual interior lifetime
is infinite almost surely. No endpoint trace or extra filtration condition
is needed when the same Lyapunov function diverges at both ends. -/
theorem lifetime_eq_top_ae_of_both_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤) :
    ∀ᵐ ω ∂P, F.lifetime ω = ⊤ := by
  let g := scalarFellerPotential a b c k q
  have hC (z : ℝ) (hz : z ∈ I) : ‖scalarDiffusionGenerator a b g z‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [R.fellerPotential_generator hc hk hq hz, norm_one, NNReal.coe_one]
  have hnot := ae_all_iff.mpr (fun N =>
    F.lyapunovStoppedTest_not_diverge R g (R.fellerPotential_contDiffOn hc hk hq)
      (fun _ hz => R.fellerPotential_nonneg hc hk hq hz) 1 hC (scalarInteriorHorizon N))
  have hL := E.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R hc hk hq hLower
  have hU := E.fellerPotential_upper_tendsto_of_upperSigma_eq_top R hc hk hq hUpper
  filter_upwards [hnot, F.path_prefix, F.finite_lifetime_spatial_exit] with ω hnot hpath hExit
  by_contra hne
  obtain ⟨L,hLω⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  apply hnot N
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [tendsto_atTop.mp hL K, tendsto_atTop.mp hU K, eventually_ge_atTop N] with n hLn hUn hn
  have htL : F.clock n ω ≤ L := WithTop.coe_le_coe.mp
    ((le_iSup (fun j => (F.clock j ω : WithTop ℝ≥0)) n).trans_eq hLω.symm)
  have htN : L < scalarInteriorHorizon n := hN.trans_le (scalarInteriorHorizon_monotone hn)
  have hcl : F.clock n ω ≤ min (scalarInteriorHorizon N) (scalarInteriorHorizon n) :=
    le_min (htL.trans hN.le) (htL.trans htN.le)
  change K ≤ g ((F.prefix_data n).path
    (min (min (scalarInteriorHorizon N) (scalarInteriorHorizon n)) (F.clock n ω)) ω)
  rw [min_eq_right hcl, ← hpath n _ le_rfl]
  rcases hExit L hLω.symm n htN with hE | hE
  · rw [hE]
    exact hLn
  · rw [hE]
    exact hUn

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
