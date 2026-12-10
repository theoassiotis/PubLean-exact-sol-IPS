module

public import InterlacingDiffusions.Stochastic.NeumannPrefixIto
public import InterlacingDiffusions.Stochastic.ScalarOneWallMaximal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeApprox
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeCutoff
public import InterlacingDiffusions.Analysis.ScalarDiffusionFiniteLocality

/-! An actual common continuous Itô test of the one-wall lifetime process.
The compact reflected formulas have no Stieltjes term for a test with zero
derivative at the original reflecting wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {ξ : Ω → ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)

private theorem cutoff_adapted (H : ℝ → ℝ) (hH : Continuous H) :
    StronglyAdapted ℱ (scalarLifetimeCutoff F.lifetime F.path H) := by
  intro t
  have hs : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
    simpa only [compl_ofPred,not_le] using (F.lifetime_isStoppingTime t).compl
  exact StronglyMeasurable.ite hs
    (hH.comp_stronglyMeasurable (F.path_adapted t)) stronglyMeasurable_const

private theorem cutoff_product_ae_continuousAt (H : ℝ → ℝ) (hH : Continuous H) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      ContinuousAt (fun t => scalarLifetimeCutoff F.lifetime F.path H t z.2) z.1.toNNReal := by
  have hne := scalar_positiveClock_ne_ae P F.lifetime F.lifetime_isStoppingTime.measurable' F.lifetime_pos
  have hpc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
    F.path_push_continuousAt_before_lifetime
  filter_upwards [hne,hpc] with z hn hc
  exact scalarLifetimeCutoff_continuousAt F.lifetime F.path H hH z.2 z.1.toNNReal hn
    (fun ht => (hc z.1.toNNReal ht).1)

private theorem cutoff_bound (H : ℝ → ℝ) (C : ℝ≥0) (hH : ∀ y, ‖H y‖ ≤ (C : ℝ)) :
    ∀ ω t, ‖scalarLifetimeCutoff F.lifetime F.path H t ω‖ ≤ (C : ℝ) := by
  intro ω t
  unfold scalarLifetimeCutoff
  split_ifs
  · exact hH _
  · simpa only [norm_zero] using C.coe_nonneg

private theorem exists_neumann_test_prefix_ito (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfwall : deriv f wall = 0) (H : ℝ → ℝ)
    (hHe : ∀ y, H y = deriv f y * Real.sqrt (2 * a y))
    (k : ℕ) (hHb : ∀ y, ‖H y‖ ≤ (k : ℝ)) (n : ℕ) :
    ∃ L N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ L ∧
      (∀ᵐ ω ∂P, Continuous (fun t => L t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ ((k : ℝ≥0) : ℝ)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => N t ω)) ∧
      (∀ t, ∃ Q : predictableL2Closure ℱ P,
        (Q.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L t ∧
        N t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind Q) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ F.clock n ω, L t ω = H (F.path t ω) ∧
        f (F.path t ω) - f (ξ ω) = N t ω +
          ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (F.path r.toNNReal ω) := by
  let l := E.lower n
  let u := E.upper n
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact n).path ω t
  let τ := F.clock n
  let w : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall isLower l u
  obtain ⟨A,hA,_⟩ : ∃ A : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower w τ, A.path = X ∧ A.push = (F.compact n).push :=
    (F.compact n).prefix_equation (scalarInteriorHorizon n)
  have hRng : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, A.path t ω ∈ Icc l u := by
    rw [hA]
    filter_upwards [F.path_mem_prefix,F.path_push_prefix] with ω hm hp t ht
    change (F.compact n).path ω t ∈ Icc l u
    rw [← (hp n t ht).1]
    exact hm n t ht
  let lo : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ (l - 1)
  let hi : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ (u + 1)
  have hlo : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, lo ω t ≤ A.path t ω :=
    hRng.mono fun _ h t ht => (sub_le_self l (by norm_num : (0 : ℝ) ≤ 1)).trans (h t ht).1
  have hhi : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, A.path t ω ≤ hi ω t :=
    hRng.mono fun _ h t ht => (h t ht).2.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  let S := A.toTwoWall lo hi hlo hhi
  have hS : S.path = X := (A.toTwoWall_path lo hi hlo hhi).trans hA
  have hAS : S.path = A.path := A.toTwoWall_path lo hi hlo hhi
  have ha : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, 0 ≤ a (S.path t ω) := by
    rw [hAS]
    filter_upwards [hRng] with ω hω t ht
    rcases E.chart_subset_state n (hω t ht) with he | he
    · rw [he]
      exact D.positive.le
    · exact (R.positive _ he).le
  have hCap : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      ‖deriv f (S.path t ω) * Real.sqrt (2 * a (S.path t ω))‖ ≤ (k : ℝ) :=
    Eventually.of_forall fun ω t _ => hHe _ ▸ hHb (S.path t ω)
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω = (if isLower then w else lo) ω t →
      deriv f (S.path t ω) = 0 := by
    rw [hAS]
    filter_upwards [hRng] with ω hω t ht he
    cases isLower with
    | false =>
      change A.path t ω = l - 1 at he
      linarith only [(hω t ht).1,he]
    | true =>
      change A.path t ω = wall at he
      rw [he,hfwall]
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω = (if isLower then hi else w) ω t →
      deriv f (S.path t ω) = 0 := by
    rw [hAS]
    filter_upwards [hRng] with ω hω t ht he
    cases isLower with
    | false =>
      change A.path t ω = wall at he
      rw [he,hfwall]
    | true =>
      change A.path t ω = u + 1 at he
      linarith only [(hω t ht).2,he]
  obtain ⟨N,hNc,hNI,hIto⟩ := S.exists_neumann_test_ito f hf k ha hCap hL hU
  obtain ⟨hLa,hLc,hLb⟩ := S.clippedTestNoise_regular f hf k
  refine ⟨S.clippedTestNoise f k,N,hLa,hLc,hLb,hNc,hNI,?_⟩
  filter_upwards [S.clippedTestNoise_eq_prefix f k,hIto,F.path_push_prefix] with ω hNoise hIto hPrefix t ht
  have hp (s : ℝ≥0) (hs : s ≤ τ ω) : S.path s ω = F.path s ω := by
    rw [hS]
    exact (hPrefix n s hs).1.symm
  constructor
  · rw [hNoise t ht,hp t ht,← hHe,realAmplitudeClip_eq_of_bound k _ (hHb _)]
  · have h := hIto t ht
    rw [hp t ht,hp 0 bot_le,F.path_initial] at h
    have hg : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (F.path r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [hp r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)]
    rwa [hg] at h

/-- A common continuous Brownian martingale represents the bounded original
test on every surviving prefix of the actual one-wall family. -/
theorem exists_neumann_test_representation (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfwall : deriv f wall = 0) (H G : ℝ → ℝ) (hH : Continuous H) (C : ℝ≥0)
    (hHb : ∀ y, ‖H y‖ ≤ (C : ℝ)) (hHe : ∀ y, H y = deriv f y * Real.sqrt (2 * a y))
    (hGe : ∀ y, G y = scalarDiffusionGenerator a b f y) (T : ℝ≥0) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (∀ t, t ≤ T → ∃ Q : predictableL2Closure ℱ P,
        (Q.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (scalarLifetimeCutoff F.lifetime F.path H) t ∧
        M t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind Q) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) < F.lifetime ω →
        f (F.path t ω) = f (ξ ω) +
          (∫ r in Ioc (0 : ℝ) (t : ℝ),scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) + M t ω := by
  obtain ⟨k,hk⟩ := exists_nat_ge (C : ℝ)
  have hn (n : ℕ) := F.exists_neumann_test_prefix_ito R D f hf hfwall H hHe k
    (fun y => (hHb y).trans hk) n
  choose L N hLa hLc hLb hNc hNI hIts using hn
  let K := scalarLifetimeCutoff F.lifetime F.path H
  have hKa := F.cutoff_adapted H hH
  have hKc := F.cutoff_product_ae_continuousAt H hH
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) :=
    Eventually.of_forall (F.cutoff_bound H C hHb)
  obtain ⟨M,hMa,hMm,hMc,hM2,hMI⟩ :=
    exists_scalar_aeContinuous_ito_on_horizon hB ℱ hBa hind K hKa hKc C T hKb
  have hLoc (n : ℕ) := scalar_aeContinuous_versions_prefix_locality_on_horizon
    hB.toIsPreBrownianReal ℱ hBa hind K (L n) hKa (hLa n) hKc
    (((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
      (hLc n)).mono (fun z hz => hz.continuousAt))
    C k hKb (hLb n) M (N n) hMc (hNc n) T hMI (fun t _ => hNI n t)
  refine ⟨M,hMa,hMm,hMc,hM2,hMI,?_⟩
  filter_upwards [ae_all_iff.mpr hLoc,ae_all_iff.mpr hIts] with ω hl he t ht htLife
  obtain ⟨n,htn⟩ := (F.clock_lt_lifetime_coverage ω t).mp htLife
  have hb (s : ℝ≥0) (hs : s ≤ t) : (s : WithTop ℝ≥0) < F.lifetime ω :=
    (WithTop.coe_le_coe.mpr hs).trans_lt htLife
  have hsame : ∀ s ≤ t, K s ω = L n s ω := by
    intro s hs
    dsimp only [K,scalarLifetimeCutoff]
    rw [ite_eq_left (hb s hs), (he n s (hs.trans htn.le)).1]
  have hMN := hl n t ht hsame t le_rfl
  have hG : (∫ r in Ioc (0 : ℝ) (t : ℝ),scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (F.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only [scalarLifetimeCutoff]
    rw [ite_eq_left (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)), hGe]
  have h := (he n t htn.le).2
  rw [hG,hMN]
  linarith only [h]

set_option backward.isDefEq.respectTransparency true in
theorem cutoff_primitive_continuous (G : ℝ → ℝ) (hG : Continuous G)
    (C : ℝ≥0) (hGb : ∀ y, ‖G y‖ ≤ (C : ℝ)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) := by
  have hpath : Measurable (fun t => F.path t ω) :=
    Measurable.of_uncurry_right (f := F.path) (y := ω) F.path_joint_measurable
  have hm0 : Measurable (fun t => scalarLifetimeCutoff F.lifetime F.path G t ω) := by
    apply Measurable.ite
    · exact measurableSet_lt WithTop.continuous_coe.measurable measurable_const
    · exact hG.measurable.comp hpath
    · exact measurable_const
  have hm := hm0.comp measurable_real_toNNReal
  have hi (p q : ℝ) : IntervalIntegrable
      (fun r => scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) volume p q := by
    apply IntegrableOn.intervalIntegrable
    have hc : IntegrableOn (fun _ : ℝ => (C : ℝ)) (uIcc p q) volume :=
      integrableOn_const (isCompact_uIcc.measure_ne_top)
    exact hc.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun r => F.cutoff_bound G C hGb ω r.toNNReal)
  have hc := (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  convert hc using 1
  funext t
  exact (intervalIntegral.integral_of_le t.coe_nonneg).symm

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
