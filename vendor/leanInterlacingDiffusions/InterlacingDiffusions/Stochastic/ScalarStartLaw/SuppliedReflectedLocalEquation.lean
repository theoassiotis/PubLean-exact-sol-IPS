module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.OneWallInitialLocalizationData
public import InterlacingDiffusions.Reflection.Stopped

/-! Stopping actual reflected equations supplied on a cofinal sequence
preserves their individual pushes and the genuine ranked contact measures. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
/-- Agreeing stopped sample paths have an adapted limit at the new stop.
The selected covering index does not need to be adapted. -/
private theorem exists_stoppedLimit_of_covering_prefixes
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (clock : ℕ → Ω → ℝ≥0) (r : Ω → ℝ≥0)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, r ω ≤ clock n ω)
    (Z : ℕ → ℝ≥0 → Ω → ℝ) (hZa : ∀ n, StronglyAdapted ℱ (Z n))
    (hZc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => Z n t ω))
    (hMatch : ∀ᵐ ω ∂P, ∀ n m, ∀ t ≤ min (clock n ω) (clock m ω), Z n t ω = Z m t ω) :
    ∃ W : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ W ∧
      (∀ᵐ ω ∂P, Continuous (fun t => W t ω)) ∧
      (∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t, W t ω = Z n (min t (r ω)) ω) := by
  have hRepair (n : ℕ) := exists_continuous_adapted_initial_repair ℱ hnull (Z n 0)
    (hZa n 0) (Z n) (hZa n) (hZc n) EventuallyEq.rfl
  choose V hVa _ hVZ using hRepair
  let U (n : ℕ) (t : ℝ≥0) (ω : Ω) := V n ω (min t (r ω))
  have hUa (n : ℕ) : StronglyAdapted ℱ (U n) := by
    have he : stoppedProcess (fun t ω => V n ω t) (fun ω => (r ω : WithTop ℝ≥0)) = U n := by
      funext t ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
      rfl
    rw [← he]
    exact (hVa n).stoppedProcess (fun ω => (V n ω).continuous) hr
  let W (t : ℝ≥0) (ω : Ω) := limsup (fun n => U n t ω) atTop
  have hW : ∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t, W t ω = Z n (min t (r ω)) ω := by
    filter_upwards [hCover,hMatch,ae_all_iff.mpr hVZ] with ω hc hm hv n hn t
    have he := hc.mono fun m h => (hv m _).trans (hm m n _ ((min_le_right t (r ω)).trans (le_min h hn)))
    exact (limsup_congr he).trans (limsup_const _)
  refine ⟨W,fun t => (Measurable.limsup fun n => (hUa n t).measurable).stronglyMeasurable,?_,hW⟩
  filter_upwards [hCover,hW,ae_all_iff.mpr hZc] with ω hc hw hz
  obtain ⟨n,hn⟩ := hc.exists
  rw [show (fun t => W t ω) = (fun t => Z n (min t (r ω)) ω) from funext (hw n hn)]
  exact (hz n).comp (continuous_id.min continuous_const)

section Scalar

open InterlacingDiffusions.Reflection

variable {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lo hi : ℕ → Ω → C(ℝ≥0,ℝ)}

/-- Restrict a cofinal family of genuinely supplied reflected equations to
one new stopping prefix. The actual pushes agree with every local witness
covering this prefix, and any contact predicates they carried are preserved. -/
theorem exists_reflectedPrefix_of_covering_local_equations
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (clock : ℕ → Ω → ℝ≥0)
    (S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b (lo n) (hi n) (clock n))
    (X : ℝ≥0 → Ω → ℝ)
    (hS : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ clock n ω, (S n).path t ω = X t ω)
    (hPush : ∀ᵐ ω ∂P, ∀ n m t, t ≤ min (clock n ω) (clock m ω) →
      (S n).lowerPush ω t = (S m).lowerPush ω t ∧ (S n).upperPush ω t = (S m).upperPush ω t)
    (LContact UContact : ℝ≥0 → Ω → Prop)
    (hLC : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ t ∂((S n).lowerPush ω).measure.restrict (Iic (clock n ω)), LContact t ω)
    (hUC : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ t ∂((S n).upperPush ω).measure.restrict (Iic (clock n ω)), UContact t ω)
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, r ω ≤ clock n ω) :
    ∃ (lo' hi' : Ω → C(ℝ≥0,ℝ)) (U : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo' hi' r),
      (∀ᵐ ω ∂P, ∀ t ≤ r ω, U.path t ω = X t ω) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(U.lowerPush ω).measure.restrict (Iic (r ω)), LContact t ω) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(U.upperPush ω).measure.restrict (Iic (r ω)), UContact t ω) ∧
      (∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t ≤ r ω,
        U.lowerPush ω t = (S n).lowerPush ω t ∧ U.upperPush ω t = (S n).upperPush ω t) := by
  classical
  have hPathSame : ∀ᵐ ω ∂P, ∀ n m t, t ≤ min (clock n ω) (clock m ω) →
      (S n).path t ω = (S m).path t ω := by
    filter_upwards [ae_all_iff.mpr hS] with ω h n m t ht
    exact (h n t (ht.trans (min_le_left _ _))).trans (h m t (ht.trans (min_le_right _ _))).symm
  have hNoiseSame : ∀ᵐ ω ∂P, ∀ n m t, t ≤ min (clock n ω) (clock m ω) →
      (S n).noise t ω = (S m).noise t ω := by
    filter_upwards [hPathSame,ae_all_iff.mpr (fun n => (S n).noise_prefix)] with ω hp hn n m t ht
    rw [hn n t (ht.trans (min_le_left _ _)),hn m t (ht.trans (min_le_right _ _)),hp n m t ht]
  have hDriftSame : ∀ᵐ ω ∂P, ∀ n m t, t ≤ min (clock n ω) (clock m ω) →
      (S n).drift t ω = (S m).drift t ω := by
    filter_upwards [hPathSame,ae_all_iff.mpr (fun n => (S n).drift_prefix)] with ω hp hd n m t ht
    rw [hd n t (ht.trans (min_le_left _ _)),hd m t (ht.trans (min_le_right _ _)),hp n m t ht]
  obtain ⟨Z,hZa,hZc,hZ⟩ := exists_stoppedLimit_of_covering_prefixes hnull clock r hr hCover
    (fun n => (S n).path) (fun n => (S n).adapted) (fun n => (S n).continuous_path) hPathSame
  obtain ⟨K,hKa,hKc,hK⟩ := exists_stoppedLimit_of_covering_prefixes hnull clock r hr hCover
    (fun n => (S n).noise) (fun n => (S n).noise_adapted) (fun n => (S n).noise_continuous) hNoiseSame
  obtain ⟨D,hDa,hDc,hD⟩ := exists_stoppedLimit_of_covering_prefixes hnull clock r hr hCover
    (fun n => (S n).drift) (fun n => (S n).drift_adapted) (fun n => (S n).drift_continuous) hDriftSame
  obtain ⟨N,hNa,_,hN⟩ := exists_stoppedLimit_of_covering_prefixes hnull clock r hr hCover
    (fun n t ω => (S n).lowerPush ω t - (S n).upperPush ω t) (fun n => (S n).regulator_adapted)
    (fun n => ((S n).continuous_lower.and (S n).continuous_upper).mono fun _ h => h.1.sub h.2)
    (hPush.mono fun _ h n m t ht => congrArg₂ (· - ·) (h n m t ht).1 (h n m t ht).2)
  let j (ω : Ω) := if h : ∃ n, r ω ≤ clock n ω then h.choose else 0
  have hj (ω : Ω) (hc : ∃ n, r ω ≤ clock n ω) : r ω ≤ clock (j ω) ω := by
    simpa only [j,dite_eq_left hc] using hc.choose_spec
  obtain ⟨G,hG,hFull,hGood⟩ := exists_measurable_full_set (hCover.and hN)
  have hG₀ : MeasurableSet[ℱ 0] G := (hnull Gᶜ hG.compl (ae_iff.mp hFull)).of_compl
  let L (ω : Ω) := if ω ∈ G then stoppedStieltjes ((S (j ω)).lowerPush ω) (r ω) else 0
  let U (ω : Ω) := if ω ∈ G then stoppedStieltjes ((S (j ω)).upperPush ω) (r ω) else 0
  let l (ω : Ω) := stoppedContinuous (lo (j ω) ω) (r ω)
  let u (ω : Ω) := stoppedContinuous (hi (j ω) ω) (r ω)
  have hL (ω : Ω) (hg : ω ∈ G) : L ω = stoppedStieltjes ((S (j ω)).lowerPush ω) (r ω) := ite_eq_left hg
  have hU (ω : Ω) (hg : ω ∈ G) : U ω = stoppedStieltjes ((S (j ω)).upperPush ω) (r ω) := ite_eq_left hg
  have hNet : StronglyAdapted ℱ (fun t ω => L ω t - U ω t) := by
    have he : (fun t ω => L ω t - U ω t) = fun t => G.piecewise (N t) 0 := by
      funext t ω
      by_cases hg : ω ∈ G
      · rw [piecewise_eq_of_mem G _ _ hg,hL ω hg,hU ω hg,stoppedStieltjes_apply,stoppedStieltjes_apply]
        exact ((hGood ω hg).2 (j ω) (hj ω (hGood ω hg).1.exists) t).symm
      · simp only [L,U,ite_eq_right hg,piecewise_eq_of_notMem G _ _ hg,StieltjesFunction.zero_apply,sub_self,Pi.zero_apply]
    rw [he]
    exact fun t => (hNa t).piecewise (ℱ.mono bot_le _ hG₀) stronglyMeasurable_const
  have hPick (F : ℕ → ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → ℝ)
      (h : ∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t, A t ω = F n (min t (r ω)) ω) :
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, A t ω = F (j ω) t ω := by
    filter_upwards [hFull,h] with ω hg hh t ht
    simpa only [min_eq_left ht] using hh (j ω) (hj ω (hGood ω hg).1.exists) t
  have hZ' := hPick (fun n => (S n).path) Z hZ
  have hK' := hPick (fun n => (S n).noise) K hK
  have hD' := hPick (fun n => (S n).drift) D hD
  have hLowerMeasure (ω : Ω) (hg : ω ∈ G) :
      (L ω).measure.restrict (Iic (r ω)) = ((S (j ω)).lowerPush ω).measure.restrict (Iic (r ω)) := by
    rw [hL ω hg,stoppedStieltjes_measure,Measure.restrict_restrict measurableSet_Iic,inter_self]
  have hUpperMeasure (ω : Ω) (hg : ω ∈ G) :
      (U ω).measure.restrict (Iic (r ω)) = ((S (j ω)).upperPush ω).measure.restrict (Iic (r ω)) := by
    rw [hU ω hg,stoppedStieltjes_measure,Measure.restrict_restrict measurableSet_Iic,inter_self]
  have hLocalIto (n : ℕ) := continuousLocalIto_prefix_locality_imp (hB := hB) (hBa := hBa) (hind := hind)
    K (S n).noise hKa (S n).noise_adapted hKc (S n).noise_continuous
  let V : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u r := {
    path := Z
    noise := K
    drift := D
    lowerPush := L
    upperPush := U
    adapted := hZa
    continuous_path := hZc
    continuous_lower := by
      filter_upwards [hFull,ae_all_iff.mpr (fun n => (S n).continuous_lower)] with ω hg hc
      rw [hL ω hg]
      exact continuous_stoppedStieltjes _ (hc (j ω)) _
    continuous_upper := by
      filter_upwards [hFull,ae_all_iff.mpr (fun n => (S n).continuous_upper)] with ω hg hc
      rw [hU ω hg]
      exact continuous_stoppedStieltjes _ (hc (j ω)) _
    lower_zero := by
      filter_upwards [hFull,ae_all_iff.mpr (fun n => (S n).lower_zero)] with ω hg h0
      simpa only [hL ω hg,stoppedStieltjes_apply,min_eq_left (show (0 : ℝ≥0) ≤ r ω from bot_le)] using h0 (j ω)
    upper_zero := by
      filter_upwards [hFull,ae_all_iff.mpr (fun n => (S n).upper_zero)] with ω hg h0
      simpa only [hU ω hg,stoppedStieltjes_apply,min_eq_left (show (0 : ℝ≥0) ≤ r ω from bot_le)] using h0 (j ω)
    regulator_adapted := hNet
    lower_bound := by
      filter_upwards [hFull,hZ',ae_all_iff.mpr (fun n => (S n).lower_bound)] with ω hg hz hb t ht
      simpa only [l,stoppedContinuous_apply,min_eq_left ht,hz t ht] using
        hb (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists))
    upper_bound := by
      filter_upwards [hFull,hZ',ae_all_iff.mpr (fun n => (S n).upper_bound)] with ω hg hz hb t ht
      simpa only [u,stoppedContinuous_apply,min_eq_left ht,hz t ht] using
        hb (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists))
    lower_contact := by
      filter_upwards [hFull,hZ',ae_all_iff.mpr (fun n => (S n).lower_contact)] with ω hg hz hc
      rw [hLowerMeasure ω hg]
      have h := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hj ω (hGood ω hg).1.exists)) (hc (j ω))
      filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht htr
      rw [hz t htr]
      change (S (j ω)).path t ω = lo (j ω) ω (min t (r ω))
      rw [show min t (r ω) = t from min_eq_left htr]
      exact ht
    upper_contact := by
      filter_upwards [hFull,hZ',ae_all_iff.mpr (fun n => (S n).upper_contact)] with ω hg hz hc
      rw [hUpperMeasure ω hg]
      have h := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hj ω (hGood ω hg).1.exists)) (hc (j ω))
      filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht htr
      rw [hz t htr]
      change (S (j ω)).path t ω = hi (j ω) ω (min t (r ω))
      rw [show min t (r ω) = t from min_eq_left htr]
      exact ht
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hDa
    drift_continuous := hDc
    drift_integrable := hDc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := by
      filter_upwards [hFull,hZ',hK',ae_all_iff.mpr (fun n => (S n).noise_prefix)] with ω hg hz hk he t ht
      exact (hk t ht).trans ((he (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists))).trans
        (congrArg σ (hz t ht).symm))
    drift_prefix := by
      filter_upwards [hFull,hZ',hD',ae_all_iff.mpr (fun n => (S n).drift_prefix)] with ω hg hz hd he t ht
      exact (hd t ht).trans ((he (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists))).trans
        (congrArg b (hz t ht).symm))
    integral_equation := by
      filter_upwards [hFull,hZ',hK',hD',ae_all_iff.mpr (fun n => (S n).integral_equation),
        ae_all_iff.mpr hLocalIto] with ω hg hz hk hd he hI t ht
      change Z t ω - Z 0 ω - (∫ s in Ioc (0 : ℝ) (t : ℝ), D s.toNNReal ω) - (L ω t - U ω t) = _
      have hInt : (∫ s in Ioc (0 : ℝ) (t : ℝ), D s.toNNReal ω) =
          ∫ s in Ioc (0 : ℝ) (t : ℝ), (S (j ω)).drift s.toNNReal ω := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        exact hd _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
      rw [hz t ht,hz 0 bot_le,hInt,hL ω hg,hU ω hg,stoppedStieltjes_apply,stoppedStieltjes_apply,
        min_eq_left ht,hI (j ω) (r ω) hk t ht]
      exact he (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists)) }
  refine ⟨l,u,V,?_,?_,?_,?_⟩
  · filter_upwards [hFull,hZ',ae_all_iff.mpr hS] with ω hg hz hs t ht
    exact (hz t ht).trans (hs (j ω) t (ht.trans (hj ω (hGood ω hg).1.exists)))
  · filter_upwards [hFull,ae_all_iff.mpr hLC] with ω hg hc
    change ∀ᵐ t ∂(L ω).measure.restrict (Iic (r ω)), LContact t ω
    rw [hLowerMeasure ω hg]
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hj ω (hGood ω hg).1.exists)) (hc (j ω))
  · filter_upwards [hFull,ae_all_iff.mpr hUC] with ω hg hc
    change ∀ᵐ t ∂(U ω).measure.restrict (Iic (r ω)), UContact t ω
    rw [hUpperMeasure ω hg]
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hj ω (hGood ω hg).1.exists)) (hc (j ω))
  · filter_upwards [hFull,hPush] with ω hg hp n hn t ht
    change L ω t = (S n).lowerPush ω t ∧ U ω t = (S n).upperPush ω t
    rw [hL ω hg,hU ω hg,stoppedStieltjes_apply,stoppedStieltjes_apply,min_eq_left ht]
    exact hp (j ω) n t (ht.trans (le_min (hj ω (hGood ω hg).1.exists) hn))

end Scalar

section Ranked

variable {ι κ : Type*} [Fintype ι] [LT κ]
  {Bs : ι → ℝ≥0 → Ω → ℝ} {hBs : ∀ i, IsBrownianReal (Bs i) P}
  {hBsa : ∀ i, StronglyAdapted ℱ (Bs i)}
  {hBsi : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => Bs i t ω-Bs i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {ζ : Ω → WithTop ℝ≥0}
  (clock : ℕ → Ω → ℝ≥0)
  (S : ∀ n, SuppliedRankedReflectedPrefix P Bs hBs ℱ hBsa hBsi σ b w X Y (clock n))
  (hCofinal : ∀ᵐ ω ∂P, Monotone (fun n => clock n ω) ∧ ζ ω = ⨆ n, (clock n ω : WithTop ℝ≥0))
  (hPush : ∀ i, ∀ᵐ ω ∂P, ∀ n m t, t ≤ min (clock n ω) (clock m ω) →
    ((S n).equation i).lowerPush ω t = ((S m).equation i).lowerPush ω t ∧
      ((S n).equation i).upperPush ω t = ((S m).equation i).upperPush ω t)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

include hCofinal hPush hnull

/-- On an arbitrary stopping prefix strictly before the common lifetime,
retain both actual pushes and all genuine contact conditions of the
supplied upper array. No continuation of positions, regulators or lower
walls beyond that lifetime is used. -/
theorem exists_suppliedRankedReflectedPrefix_of_exhausting_local_equations
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hBefore : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) :
    ∃ U : SuppliedRankedReflectedPrefix P Bs hBs ℱ hBsa hBsi σ b w X Y r,
      ∀ i, ∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t ≤ r ω,
        (U.equation i).lowerPush ω t = ((S n).equation i).lowerPush ω t ∧
          (U.equation i).upperPush ω t = ((S n).equation i).upperPush ω t := by
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, r ω ≤ clock n ω := by
    filter_upwards [hCofinal,hBefore] with ω ⟨hMono,hSup⟩ hb
    rw [hSup,lt_iSup_iff] at hb
    obtain ⟨n,hn⟩ := hb
    exact (eventually_ge_atTop n).mono fun j hj => (WithTop.coe_lt_coe.mp hn).le.trans (hMono hj)
  have hEach (i : ι) := exists_reflectedPrefix_of_covering_local_equations hnull clock
    (fun n => (S n).equation i) (fun t ω => X t ω i)
    (fun n => (S n).path_eq.mono fun _ h t ht => h t ht i) (hPush i)
    (fun t ω => ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k)
    (fun t ω => ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k)
    (fun n => (S n).lower_rank i) (fun n => (S n).upper_rank i) r hr hCover
  choose l u U hU using hEach
  let V : SuppliedRankedReflectedPrefix P Bs hBs ℱ hBsa hBsi σ b w X Y r := {
    lower := l
    upper := u
    equation := U
    path_eq := (ae_all_iff.mpr (fun i => (hU i).1)).mono fun _ h t ht i => h i t ht
    lower_rank := fun i => (hU i).2.1
    upper_rank := fun i => (hU i).2.2.1 }
  exact ⟨V,fun i => (hU i).2.2.2⟩

/-- The bounded local callback used by `SuppliedPredeathSystem.upper_prefix`
follows from cofinal genuine local upper equations with compatible pushes. -/
theorem suppliedRankedReflectedPrefix_of_exhausting_local_equations :
    ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      Nonempty (SuppliedRankedReflectedPrefix P Bs hBs ℱ hBsa hBsi σ b w X Y r) := by
  intro r hr _ hBefore
  obtain ⟨U,_⟩ := exists_suppliedRankedReflectedPrefix_of_exhausting_local_equations
    clock S hCofinal hPush hnull r hr hBefore
  exact ⟨U⟩

end Ranked

end InterlacingDiffusions.Stochastic.ScalarStartLaw
