module

public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime
public import InterlacingDiffusions.Stochastic.NeumannPrefixIto
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeRepresentation

/-! Local Itô tests of the actual random-initial compact paths and their
common lifetime martingale. The initial random state stays inside the
identity throughout the construction. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorPrefix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {ξ : Ω → ℝ} {T : ℝ≥0}
  (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T)

def zeroPushEquation (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (fun _ => ContinuousMap.const ℝ≥0 (l - 1)) (fun _ => ContinuousMap.const ℝ≥0 (u + 1))
      (scalarInteriorExit S.path l u T) :=
  S.equation.toTwoWall _ _
    (Eventually.of_forall fun ω t ht => by
      rw [S.equation_path]
      change l - 1 ≤ S.path t ω
      linarith only [(S.prefix_bounds hT hξ ω ht).1])
    (Eventually.of_forall fun ω t ht => by
      rw [S.equation_path]
      change S.path t ω ≤ u + 1
      linarith only [(S.prefix_bounds hT hξ ω ht).2])

theorem zeroPushEquation_path (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u) :
    (S.zeroPushEquation hT hξ).path = S.path := S.equation_path

theorem lower_no_contact (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ scalarInteriorExit S.path l u T ω) :
    (S.zeroPushEquation hT hξ).path t ω ≠ l - 1 := by
  rw [S.zeroPushEquation_path]
  intro he
  linarith only [(S.prefix_bounds hT hξ ω ht).1, he]

theorem upper_no_contact (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ scalarInteriorExit S.path l u T ω) :
    (S.zeroPushEquation hT hξ).path t ω ≠ u + 1 := by
  rw [S.zeroPushEquation_path]
  intro he
  linarith only [(S.prefix_bounds hT hξ ω ht).2, he]

end InterlacingDiffusions.Stochastic.RandomInitialInteriorPrefix

namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

private theorem exists_test_prefix_ito (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (H : ℝ → ℝ)
    (hHe : ∀ y ∈ I, H y = deriv f y * Real.sqrt (2 * a y))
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
  let Q := F.prefix_data n
  let S := Q.zeroPushEquation (scalarInteriorHorizon_pos n) (F.initial_mem n)
  have hS : S.path = Q.path := Q.zeroPushEquation_path _ _
  have hRng (ω : Ω) (t : ℝ≥0) (ht : t ≤ F.clock n ω) : S.path t ω ∈ I := by
    rw [hS]
    exact E.inside n (Q.prefix_bounds (scalarInteriorHorizon_pos n) (F.initial_mem n) ω ht)
  have ha : ∀ᵐ ω ∂P, ∀ t ≤ F.clock n ω, 0 ≤ a (S.path t ω) :=
    Eventually.of_forall fun ω t ht => (R.positive _ (hRng ω t ht)).le
  have hCap : ∀ᵐ ω ∂P, ∀ t ≤ F.clock n ω,
      ‖deriv f (S.path t ω) * Real.sqrt (2 * a (S.path t ω))‖ ≤ (k : ℝ) :=
    Eventually.of_forall fun ω t ht => hHe _ (hRng ω t ht) ▸ hHb (S.path t ω)
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ F.clock n ω, S.path t ω = E.lower n - 1 →
      deriv f (S.path t ω) = 0 :=
    Eventually.of_forall fun ω t ht he => (Q.lower_no_contact _ _ ω ht he).elim
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ F.clock n ω, S.path t ω = E.upper n + 1 →
      deriv f (S.path t ω) = 0 :=
    Eventually.of_forall fun ω t ht he => (Q.upper_no_contact _ _ ω ht he).elim
  obtain ⟨N,hNc,hNI,hIto⟩ := S.exists_neumann_test_ito f hf k ha hCap hL hU
  obtain ⟨hLa,hLc,hLb⟩ := S.clippedTestNoise_regular f hf k
  refine ⟨S.clippedTestNoise f k,N,hLa,hLc,hLb,hNc,hNI,?_⟩
  filter_upwards [S.clippedTestNoise_eq_prefix f k,hIto,F.path_prefix] with ω hNoise hIto hPrefix t ht
  have hp (s : ℝ≥0) (hs : s ≤ F.clock n ω) : S.path s ω = F.path s ω := by
    rw [hS]
    exact (hPrefix n s hs).symm
  constructor
  · rw [hNoise t ht, ← hHe _ (hRng ω t ht), realAmplitudeClip_eq_of_bound k _ (hHb _), hp t ht]
  · have h := hIto t ht
    rw [hp t ht, hp 0 bot_le, F.path_initial] at h
    have hg : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (F.path r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [hp r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)]
    rwa [hg] at h

theorem lifetimeCutoff_adapted (H : ℝ → ℝ) (hH : Continuous H) :
    StronglyAdapted ℱ (scalarLifetimeCutoff F.lifetime F.path H) := by
  intro t
  have hs : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
    simpa only [compl_ofPred,not_le] using (F.lifetime_isStoppingTime t).compl
  exact StronglyMeasurable.ite hs
    (hH.comp_stronglyMeasurable (F.path_adapted t)) stronglyMeasurable_const

theorem lifetimeCutoff_product_ae_continuousAt (H : ℝ → ℝ) (hH : Continuous H) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      ContinuousAt (fun t => scalarLifetimeCutoff F.lifetime F.path H t z.2) z.1.toNNReal := by
  have hne := scalar_positiveClock_ne_ae P F.lifetime F.lifetime_isStoppingTime.measurable' F.lifetime_pos
  have hpc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
    F.path_continuousAt_before_lifetime
  filter_upwards [hne,hpc] with z hn hc
  exact scalarLifetimeCutoff_continuousAt F.lifetime F.path H hH z.2 z.1.toNNReal hn
    (hc z.1.toNNReal)

theorem lifetimeCutoff_bound (H : ℝ → ℝ) (C : ℝ≥0) (hH : ∀ y, ‖H y‖ ≤ (C : ℝ)) :
    ∀ ω t, ‖scalarLifetimeCutoff F.lifetime F.path H t ω‖ ≤ (C : ℝ) := by
  intro ω t
  unfold scalarLifetimeCutoff
  split_ifs
  · exact hH _
  · simpa only [norm_zero] using C.coe_nonneg

/-- A common continuous Brownian martingale represents the bounded original
test on every surviving prefix of the actual random-initial scalar family. -/
theorem exists_lifetime_test_representation (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (H G : ℝ → ℝ) (hH : Continuous H) (C : ℝ≥0)
    (hHb : ∀ y, ‖H y‖ ≤ (C : ℝ)) (hHe : ∀ y ∈ I, H y = deriv f y * Real.sqrt (2 * a y))
    (hGe : ∀ y ∈ I, G y = scalarDiffusionGenerator a b f y) (T : ℝ≥0) :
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
  have hn (n : ℕ) := F.exists_test_prefix_ito R f hf H hHe k
    (fun y => (hHb y).trans hk) n
  choose L N hLa hLc hLb hNc hNI hIts using hn
  let K := scalarLifetimeCutoff F.lifetime F.path H
  have hKa := F.lifetimeCutoff_adapted H hH
  have hKc := F.lifetimeCutoff_product_ae_continuousAt H hH
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) :=
    Eventually.of_forall (F.lifetimeCutoff_bound H C hHb)
  obtain ⟨M,hMa,hMm,hMc,hM2,hMI⟩ :=
    exists_scalar_aeContinuous_ito_on_horizon hB ℱ hBa hind K hKa hKc C T hKb
  have hLoc (n : ℕ) := scalar_aeContinuous_versions_prefix_locality_on_horizon
    hB.toIsPreBrownianReal ℱ hBa hind K (L n) hKa (hLa n) hKc
    (((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
      (hLc n)).mono (fun z hz => hz.continuousAt))
    C k hKb (hLb n) M (N n) hMc (hNc n) T hMI (fun t _ => hNI n t)
  refine ⟨M,hMa,hMm,hMc,hM2,hMI,?_⟩
  filter_upwards [ae_all_iff.mpr hLoc,ae_all_iff.mpr hIts,F.path_mem_before_lifetime] with ω hl he hmem t ht htLife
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
    have hrt := hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [ite_eq_left hrt, hGe _ (hmem _ hrt)]
  have h := (he n t htn.le).2
  rw [hG,hMN]
  linarith only [h]

theorem path_joint_measurable : Measurable (fun p : ℝ≥0 × Ω => F.path p.1 p.2) := by
  apply Measurable.limsup
  intro n
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (F.prefix_data n).continuous_path
    (fun t => ((F.prefix_data n).adapted t).mono (ℱ.le t))).measurable

theorem lifetimeCutoff_joint_measurable (G : ℝ → ℝ) (hG : Continuous G) :
    Measurable (fun p : ℝ≥0 × Ω => scalarLifetimeCutoff F.lifetime F.path G p.1 p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst)
      (F.lifetime_isStoppingTime.measurable'.comp measurable_snd)
  · exact hG.measurable.comp F.path_joint_measurable
  · exact measurable_const

theorem lifetimeCutoff_time_measurable (G : ℝ → ℝ) (hG : Continuous G) (ω : Ω) :
    Measurable (fun t => scalarLifetimeCutoff F.lifetime F.path G t ω) :=
  (F.lifetimeCutoff_joint_measurable G hG).comp (measurable_id.prodMk measurable_const)

theorem lifetimeCutoff_primitive_continuous (G : ℝ → ℝ) (hG : Continuous G)
    (C : ℝ≥0) (hGb : ∀ y, ‖G y‖ ≤ (C : ℝ)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) := by
  have hm := (F.lifetimeCutoff_time_measurable G hG ω).comp measurable_real_toNNReal
  have hi (p q : ℝ) : IntervalIntegrable
      (fun r => scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) volume p q := by
    apply IntegrableOn.intervalIntegrable
    have hconst : IntegrableOn (fun _ : ℝ => (C : ℝ)) (uIcc p q) volume := integrableOn_const (isCompact_uIcc.measure_ne_top)
    exact hconst.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun r => F.lifetimeCutoff_bound G C hGb ω r.toNNReal)
  have hc := (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  convert hc using 1
  funext t
  exact (intervalIntegral.integral_of_le t.coe_nonneg).symm

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
