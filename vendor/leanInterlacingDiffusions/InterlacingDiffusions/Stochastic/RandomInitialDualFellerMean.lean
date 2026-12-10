module

public import InterlacingDiffusions.Stochastic.RandomInitialDualTests
public import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunovMean
public import InterlacingDiffusions.Stochastic.FellerEndpoint
public import InterlacingDiffusions.Stochastic.FellerReflectedMean

/-! The stopped unit-generator Feller potential has uniformly bounded
means for the actual random-initial path with compactly supported start. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

/-- The potential is evaluated on a genuine compact stopping state. -/
def fellerStoppedTest (c k v : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  scalarFellerPotential a b c k v ((F.prefix_data n).path (min T (F.clock n ω)) ω)

theorem fellerStoppedTest_mean (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (C : ℝ) (hC : ∀ ω, ‖scalarFellerPotential a b c k v (ξ ω)‖ ≤ C)
    (T : ℝ≥0) (n : ℕ) :
    Integrable (F.fellerStoppedTest c k v T n) P ∧
      (∫ ω, F.fellerStoppedTest c k v T n ω ∂P) ≤ C + (T : ℝ) := by
  let f := scalarFellerPotential a b c k v
  let Q := F.prefix_data n
  let S := Q.zeroPushEquation (scalarInteriorHorizon_pos n) (F.initial_mem n)
  let ρ := fun ω => min T (F.clock n ω)
  have hS : S.path = Q.path := Q.zeroPushEquation_path _ _
  have hn : E.lower n ≤ E.upper n := ((E.lower_initial n).trans (E.upper_initial n)).le
  obtain ⟨g,hg,_,_,hgf⟩ :=
    exists_scalar_C2_segment_extension R.isOpen (R.fellerPotential_contDiffOn hc hk hv) hn (E.inside n)
  have hgen (z : ℝ) (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      scalarDiffusionGenerator a b g z = 1 := by
    have he : scalarDiffusionGenerator a b g z = scalarDiffusionGenerator a b f z := by
      simp only [scalarDiffusionGenerator,(hgf z hz).deriv_eq,(hgf z hz).deriv.deriv_eq, f]
    rw [he]
    exact R.fellerPotential_generator hc hk hv (E.inside n hz)
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    simpa only [ρ, WithTop.coe_min] using (isStoppingTime_const ℱ T).min (F.clock_isStoppingTime n)
  have hcut (ω : Ω) : ρ ω ≤ F.clock n ω := min_le_right _ _
  have hcap (ω : Ω) : ρ ω ≤ T := min_le_left _ _
  have hTrace (ω : Ω) (t : ℝ≥0) (ht : t ≤ ρ ω) : S.path t ω ∈ Icc (E.lower n) (E.upper n) := by
    rw [hS]
    exact Q.prefix_bounds (scalarInteriorHorizon_pos n) (F.initial_mem n) ω (ht.trans (hcut ω))
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω = E.lower n - 1 →
      deriv g (S.path t ω) = 0 :=
    Eventually.of_forall fun ω t ht he => (Q.lower_no_contact _ _ ω (ht.trans (hcut ω)) he).elim
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω = E.upper n + 1 →
      deriv g (S.path t ω) = 0 :=
    Eventually.of_forall fun ω t ht he => (Q.upper_no_contact _ _ ω (ht.trans (hcut ω)) he).elim
  have hm := S.stopped_unit_generator_mean ρ hρ hcap (Eventually.of_forall hcut)
    g hg _ isCompact_Icc (Eventually.of_forall hTrace)
    (R.diffusion.continuousOn.mono (E.inside n))
    (fun z hz => (R.positive z (E.inside n hz)).le) hgen hL hU
  have hstart (ω : Ω) : g (S.path 0 ω) = f (ξ ω) := by
    convert (hgf _ (hTrace ω 0 bot_le)).self_of_nhds using 1
    rw [hS, Q.initial]
  have hstop (ω : Ω) : g (S.path (ρ ω) ω) = F.fellerStoppedTest c k v T n ω := by
    rw [(hgf _ (hTrace ω (ρ ω) le_rfl)).self_of_nhds, hS]
    rfl
  have hξm : StronglyMeasurable (fun ω => f (ξ ω)) := by
    simp only [← hstart]
    exact hg.continuous.comp_stronglyMeasurable ((S.adapted 0).mono (ℱ.le 0))
  have hξi : Integrable (fun ω => f (ξ ω)) P :=
    Integrable.of_bound hξm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hρi : Integrable (fun ω => (ρ ω : ℝ)) P := by
    have hMeas : Measurable ρ := by
      apply measurable_of_Iic
      intro t
      have heq : ρ ⁻¹' Iic t = {ω | (ρ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_preimage,mem_Iic,mem_ofPred_eq,WithTop.coe_le_coe]
      rw [heq]
      exact ℱ.le t _ (hρ t)
    exact Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp hMeas).aestronglyMeasurable (T : ℝ)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (ρ ω).coe_nonneg]
        exact NNReal.coe_le_coe.mpr (hcap ω))
  have hm' : Integrable (fun ω => F.fellerStoppedTest c k v T n ω - f (ξ ω) - (ρ ω : ℝ)) P ∧
      (∫ ω, (F.fellerStoppedTest c k v T n ω - f (ξ ω) - (ρ ω : ℝ)) ∂P) = 0 := by
    simpa only [hstart, hstop] using hm
  have hi : Integrable (F.fellerStoppedTest c k v T n) P := by
    convert (hm'.1.add hξi).add hρi using 1
    ext ω
    simp only [Pi.add_apply]
    ring
  have hiZero := hm'.2
  have hsplit := integral_sub (hi.sub hξi) hρi
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit, integral_sub hi hξi] at hiZero
  have hξmean : (∫ ω, f (ξ ω) ∂P) ≤ C := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono hξi (integrable_const C) fun ω => (le_abs_self _).trans (hC ω))
  have hρmean : (∫ ω, (ρ ω : ℝ) ∂P) ≤ (T : ℝ) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono hρi (integrable_const (T : ℝ)) fun ω => NNReal.coe_le_coe.mpr (hcap ω))
  exact ⟨hi, by linarith only [hiZero, hξmean, hρmean]⟩

theorem fellerStoppedTest_not_diverge (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => F.fellerStoppedTest c k v T n ω) atTop atTop := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (E.lower 0) (E.upper 0))).exists_bound_of_continuousOn
    ((R.fellerPotential_contDiffOn hc hk hv).continuousOn.mono (E.inside 0))
  have h0 (ω : Ω) : ‖scalarFellerPotential a b c k v (ξ ω)‖ ≤ C :=
    hC _ (Ioo_subset_Icc_self (F.initial_inside ω))
  exact ae_not_tendsto_atTop_of_nonnegative_bounded_means _
    (fun n => (F.fellerStoppedTest_mean R hc hk hv C h0 T n).1)
    (fun n => Eventually.of_forall fun ω => R.fellerPotential_nonneg hc hk hv
      (E.inside n ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
        (F.initial_mem n) ω (min_le_right _ _))))
    (C + (T : ℝ)) (fun n => (F.fellerStoppedTest_mean R hc hk hv C h0 T n).2)

/-- A late actual compact boundary where the Feller potential diverges
cannot be reached at finite lifetime. -/
theorem ae_no_feller_cutoff_arrival (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (d : ℕ → ℝ) (hdiv : Tendsto (fun n => scalarFellerPotential a b c k v (d n)) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      ¬ ∀ᶠ n in atTop, F.path (F.clock n ω) ω = d n := by
  have hnot := ae_all_iff.mpr (fun N => F.fellerStoppedTest_not_diverge R hc hk hv (scalarInteriorHorizon N))
  filter_upwards [hnot, F.path_prefix] with ω hn hp L hL hArrival
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  apply hn N
  apply hdiv.congr'
  filter_upwards [hArrival] with n he
  have htL : F.clock n ω ≤ L := WithTop.coe_le_coe.mp
    ((le_iSup (fun i => (F.clock i ω : WithTop ℝ≥0)) n).trans_eq hL)
  dsimp only [fellerStoppedTest]
  rw [min_eq_right (htL.trans hN.le), ← hp n _ le_rfl, he]

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
