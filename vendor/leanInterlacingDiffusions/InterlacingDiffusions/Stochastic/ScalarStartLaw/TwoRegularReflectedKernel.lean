module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallRestart
public import InterlacingDiffusions.Analysis.DiffusionDriftExtension

/-! Actual scalar transition laws at two physical regular reflecting walls.
There is no artificial spatial cutoff in the reflected state carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)

omit hlu in
private theorem path_initial_compact (x : Icc l u) (ω : Ω) :
    (F.reflected x).path 0 ω = x.val :=
  (F.reflected x).path_initial E.regular (mem_univ _) (subset_univ _)
    ⟨by linarith [x.property.1],by linarith [x.property.2]⟩ ω

/-- The actual reflected coordinate, valued in the closed physical
interval. The projection is the identity on every path almost surely. -/
def reflectedObservation (t : ℝ≥0) (x : Icc l u) (ω : Ω) : Icc l u :=
  projIcc l u hlu.le ((F.reflected x).path t ω)

omit hlu in
private theorem path_measurable (t : ℝ≥0) (x : Icc l u) : Measurable ((F.reflected x).path t) :=
  (((F.reflected x).path_adapted t).mono (ℱ.le t)).measurable

theorem reflectedObservation_measurable (t : ℝ≥0) (x : Icc l u) :
    Measurable (F.reflectedObservation hlu t x) :=
  continuous_projIcc.measurable.comp (F.path_measurable t x)

theorem ae_reflectedObservation_coe (x : Icc l u) :
    ∀ᵐ ω ∂P, ∀ t, (F.reflectedObservation hlu t x ω).val = (F.reflected x).path t ω := by
  have hL : l - 1 < l := by linarith
  have hU : u < u + 1 := by linarith
  filter_upwards [(F.reflected x).path_regular E.regular (mem_univ _) hL hlu hU (subset_univ _)]
    with ω hω t
  rw [reflectedObservation,projIcc_of_mem hlu.le (hω.2 t)]

/-- The exact two-wall reflecting row law. -/
def reflectedTimeLaw (t : ℝ≥0) (x : Icc l u) : Measure (Icc l u) :=
  Measure.map (F.reflectedObservation hlu t x) P

theorem reflectedTimeLaw_zero (x : Icc l u) : F.reflectedTimeLaw hlu 0 x = Measure.dirac x := by
  have he : F.reflectedObservation hlu 0 x = fun _ => x := by
    funext ω
    rw [reflectedObservation,F.path_initial_compact x,projIcc_of_mem hlu.le x.property]
  rw [reflectedTimeLaw,he,Measure.map_const,measure_univ,one_smul]

theorem map_reflectedTimeLaw_coe (t : ℝ≥0) (x : Icc l u) :
    (F.reflectedTimeLaw hlu t x).map Subtype.val = P.map ((F.reflected x).path t) := by
  rw [reflectedTimeLaw,Measure.map_map measurable_subtype_coe (F.reflectedObservation_measurable hlu t x)]
  exact Measure.map_congr ((F.ae_reflectedObservation_coe hlu x).mono fun _ h => h t)

variable (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

local notation "σ" => (fun r => Real.sqrt (2 * a r))
local notation "σe" => retractCoefficient σ l u hlu.le
local notation "be" => retractCoefficient b l u hlu.le

include hlu hb in
theorem noise_and_drift_lipschitz (E₀ : ScalarTwoRegularExtension a b l u) :
    ∃ Lσ : ℝ≥0, LipschitzOnWith Lσ σ (Icc l u) ∧ LipschitzOnWith Lb b (Icc l u) := by
  let g (r : ℝ) := Real.sqrt (2 * E₀.diffusion r)
  have hg : ContDiffOn ℝ 1 g univ :=
    (contDiffOn_const.mul E₀.regular.diffusion).sqrt (fun z hz =>
      (mul_pos (by norm_num) (E₀.regular.positive z hz)).ne')
  have hgc := (hg.continuousOn_deriv_of_isOpen isOpen_univ le_rfl).mono
    (subset_univ (Icc l u))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hLip : LipschitzOnWith C.toNNReal g (Icc l u) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (hg.differentiableOn_one z (mem_univ _)).differentiableAt univ_mem)
      (fun z hz => NNReal.coe_le_coe.mp ((hC z hz).trans (Real.le_coe_toNNReal C)))
      (convex_Icc l u)
  have hbc : ContinuousOn b (Icc l u) :=
    (E₀.regular.drift.mono (subset_univ _)).congr (fun _ hz => (E₀.drift_eq hz).symm)
  have heq : EqOn g σ (Icc l u) := fun _ hz => congrArg (fun r => Real.sqrt (2*r)) (E₀.diffusion_eq hz)
  refine ⟨C.toNNReal,?_ ,?_⟩
  · intro x hx y hy
    rw [← heq hx,← heq hy]
    exact hLip hx hy
  · rw [← closure_Ioo hlu.ne] at hbc ⊢
    exact hb.closure hbc

include hNull in
theorem exists_picardAgreement
    (Lσ Cσ Cb : ℝ≥0) (hσe : LipschitzWith Lσ σe) (hbe : LipschitzWith Lb be)
    (hσb : ∀ z, ‖σe z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖be z‖ ≤ (Cb : ℝ))
    (T : ℝ≥0) :
    ∃ Z : ∀ x : Icc l u, FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe.continuous l u T
      (fun _ => x.val),
      ∀ x, ∀ᵐ ω ∂P, ∀ t ≤ T, (Z x).solution.path t ω = (F.reflected x).path t ω := by
  let Z (x : Icc l u) := (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
    (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu T
    (fun _ => x.val) stronglyMeasurable_const (fun _ => x.property)).some
  refine ⟨Z,fun x => ?_⟩
  obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ hN => hNull N hN) x T
  have hMem : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω ∈ Icc l u := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω h₁ h₂ t ht
    exact ⟨h₁ t ht,h₂ t ht⟩
  let U := S.congrCoefficients σe be
    (hMem.mono fun _ h t ht => (@retractCoefficient_eq σ l u hlu.le _ (h t ht)).symm)
    (hMem.mono fun _ h t ht => (@retractCoefficient_eq b l u hlu.le _ (h t ht)).symm)
  change ∀ᵐ ω ∂P, ∀ t ≤ T, (Z x).solution.path t ω = (F.reflected x).path t ω
  have hZU : ∀ᵐ ω ∂P, ∀ t ≤ T, (Z x).solution.path t ω ∈ Icc l u := by
    filter_upwards [(Z x).solution.lower_bound,(Z x).solution.upper_bound] with ω hl hu t ht
    exact ⟨hl t ht,hu t ht⟩
  have hx : (Z x).solution.path 0 =ᵐ[P] U.path 0 := ae_of_all _ fun ω => by
    change (Z x).solution.path 0 ω = S.path 0 ω
    rw [(Z x).initial ω,hS,F.path_initial_compact x ω]
  have hm := fixedWall_noise_linearModulus hlu.le Lσ hσe.lipschitzOnWith
  have h := (Z x).solution.finite_prefix_pathwise_unique_of_modulus U scalarLinearYWModulus
    (Lσ^2*(u-l).toNNReal) (fun z hz w hw _ => hm z hz w hw) hZU hMem Lb hbe.lipschitzOnWith hx
  change ∀ᵐ ω ∂P, ∀ t ≤ T, (Z x).solution.path t ω = S.path t ω at h
  rwa [hS] at h

include hlu hNull hb in
/-- Actual two-wall reflected paths with converging starts have vanishing
difference in probability on a common bounded sequence of observation times. -/
theorem reflectedPath_gap_tendstoInMeasure_of_start
    (xs : ℕ → Icc l u) (x : Icc l u) (hx : Tendsto xs atTop (𝓝 x))
    (ts : ℕ → ℝ≥0) (T : ℝ≥0) :
    TendstoInMeasure P
      (fun j ω => (F.reflected (xs j)).path (min (ts j) T) ω -
        (F.reflected x).path (min (ts j) T) ω) atTop (fun _ => 0) := by
  obtain ⟨Lσ,hσ,hbc⟩ := noise_and_drift_lipschitz hlu Lb hb E
  obtain ⟨Cσ,hσe,_,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,_,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hbc
  obtain ⟨Z,hZ⟩ := F.exists_picardAgreement hlu hNull Lb Lσ Cσ Cb hσe hbe hσb hbb T
  have hStart : Tendsto (fun j => ∫ ω, |(Z (xs j)).solution.path 0 ω -
      (Z x).solution.path 0 ω| ∂P) atTop (𝓝 0) := by
    have hc := (continuous_subtype_val.tendsto x).comp hx
    have h := (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (x : ℝ))
      atTop (𝓝 (x : ℝ)))).abs
    simpa only [(Z _).initial,integral_const,probReal_univ,one_smul,sub_self,abs_zero,
      Function.comp_def] using h
  have hConv := fixedWallPrefix_gap_tendstoInMeasure_of_initial
    (fun j => (Z (xs j)).solution) (Z x).solution hlu.le Lσ Lb Cσ hσe.lipschitzOnWith
    hbe.lipschitzOnWith (fun z _ => hσb z) hStart ts
  refine hConv.congr (fun j => ?_) EventuallyEq.rfl
  filter_upwards [hZ (xs j),hZ x] with ω hj hω
  exact congrArg₂ Sub.sub (hj _ (min_le_right _ _)) (hω _ (min_le_right _ _))

include hlu hNull hb in
/-- At a fixed time the actual two-wall reflected diffusion converges in
probability as the initial location converges anywhere in the closed interval. -/
theorem reflectedPath_tendstoInMeasure_of_start
    (xs : ℕ → Icc l u) (x : Icc l u) (hx : Tendsto xs atTop (𝓝 x)) (t : ℝ≥0) :
    TendstoInMeasure P (fun j => (F.reflected (xs j)).path t) atTop
      ((F.reflected x).path t) := by
  have h := F.reflectedPath_gap_tendstoInMeasure_of_start hlu hNull Lb hb xs x hx (fun _ => t) t
  simp only [tendstoInMeasure_iff_norm,min_self,sub_zero] at h ⊢
  exact h

include hNull hb in
/-- The actual reflecting transition is Borel in the fixed-wall start,
including either reflecting endpoint. -/
theorem reflectedTimeLaw_measurable (t : ℝ≥0) :
    Measurable (F.reflectedTimeLaw hlu t) := by
  obtain ⟨Lσ,hσ,hbc⟩ := noise_and_drift_lipschitz hlu Lb hb E
  obtain ⟨Cσ,hσe,_,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,_,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hbc
  obtain ⟨Z,hZ⟩ := F.exists_picardAgreement hlu hNull Lb Lσ Cσ Cb hσe hbe hσb hbb t
  let f (p : ℝ≥0 → ℝ) := projIcc l u hlu.le (p t)
  have hf : Measurable f := continuous_projIcc.measurable.comp (measurable_pi_apply t)
  have hLaw := measurable_fixedWallPicardPrefix_pathLaw hlu.le hσe.lipschitzOnWith
    hbe.lipschitzOnWith (fun z _ => hσb z) Z
  convert (Measure.measurable_map f hf).comp hLaw using 1
  funext x
  rw [Function.comp_apply,Measure.map_map hf (Measurable.of_eval fun j =>
      (((Z x).solution.adapted (min j t)).mono (ℱ.le _)).measurable),reflectedTimeLaw]
  apply Measure.map_congr
  filter_upwards [hZ x] with ω hω
  simpa [f,reflectedObservation] using (congrArg (projIcc l u hlu.le) (hω t le_rfl)).symm

/-- The Borel transition of the actual reflected process on the entire
closed physical interval. -/
def reflectedTimeKernel (t : ℝ≥0) : Kernel (Icc l u) (Icc l u) :=
  ⟨F.reflectedTimeLaw hlu t,F.reflectedTimeLaw_measurable hlu hNull Lb hb t⟩

theorem reflectedTimeKernel_zero : F.reflectedTimeKernel hlu hNull Lb hb 0 = Kernel.id := by
  ext x A hA
  change F.reflectedTimeLaw hlu 0 x A = Measure.dirac x A
  rw [F.reflectedTimeLaw_zero hlu x]

theorem reflectedTimeKernel_isMarkov (t : ℝ≥0) :
    IsMarkovKernel (F.reflectedTimeKernel hlu hNull Lb hb t) := by
  constructor
  intro x
  constructor
  change (P.map (F.reflectedObservation hlu t x)) univ = 1
  rw [Measure.map_apply (F.reflectedObservation_measurable hlu t x) MeasurableSet.univ,
    preimage_univ,measure_univ]

include hNull hb in
/-- The genuine two-wall process restarts on every earlier filtration event.
The same physical interval is used throughout both trajectory segments. -/
theorem reflectedTimeLaw_eq_bind (x : Icc l u) (s t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (F.reflectedObservation hlu (s+t) x) =
      ((P.restrict A).map (F.reflectedObservation hlu s x)).bind (F.reflectedTimeLaw hlu t) := by
  obtain ⟨Lσ,hσ,hbc⟩ := noise_and_drift_lipschitz hlu Lb hb E
  obtain ⟨Cσ,hσe,_,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,_,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hbc
  obtain ⟨Z,hZ⟩ := F.exists_picardAgreement hlu hNull Lb Lσ Cσ Cb hσe hbe hσb hbb t
  obtain ⟨U,hU⟩ := F.exists_picardAgreement hlu hNull Lb Lσ Cσ Cb hσe hbe hσb hbb (s+t)
  have hs := isStoppingTime_const ℱ s
  have hAs : MeasurableSet[hs.measurableSpace] A :=
    (IsStoppingTime.measurableSpace_const ℱ s).symm ▸ hA
  have hR := fixedWallPrefix_stoppedFuture_pathLaw_eq_bind hNull Lσ Lb Cσ Cb hσe hbe hσb hbb
    hlu (U x).solution Z (r := fun _ => s) hs (ae_of_all _ fun _ => le_rfl) hAs
  let f (p : ℝ≥0 → ℝ) := projIcc l u hlu.le (p t)
  have hf : Measurable f := continuous_projIcc.measurable.comp (measurable_pi_apply t)
  have hFuture : Measurable (fun ω j => (U x).solution.path (s+min j t) ω) :=
    Measurable.of_eval fun j => (((U x).solution.adapted (s+min j t)).mono (ℱ.le _)).measurable
  have hK := measurable_fixedWallPicardPrefix_pathLaw hlu.le hσe.lipschitzOnWith
    hbe.lipschitzOnWith (fun z _ => hσb z) Z
  have hEval := congrArg (Measure.map f) hR
  rw [Measure.map_map hf hFuture,Measure.map_bind hK.aemeasurable hf.aemeasurable] at hEval
  have hKsame (y : Icc l u) :
      (Measure.map (fun ω j => (Z y).solution.path (min j t) ω) P).map f =
        F.reflectedTimeLaw hlu t y := by
    rw [Measure.map_map hf (Measurable.of_eval fun j =>
        (((Z y).solution.adapted (min j t)).mono (ℱ.le _)).measurable),reflectedTimeLaw]
    apply Measure.map_congr
    filter_upwards [hZ y] with ω h
    simpa [f,reflectedObservation] using congrArg (projIcc l u hlu.le) (h t le_rfl)
  simp only [hKsame] at hEval
  change (P.restrict A).map (fun ω => projIcc l u hlu.le ((U x).solution.path (s+min t t) ω)) =
    ((P.restrict A).map (fun ω => projIcc l u hlu.le ((U x).solution.path s ω))).bind
      (F.reflectedTimeLaw hlu t) at hEval
  rw [min_self] at hEval
  have hLeft : (P.restrict A).map (fun ω => projIcc l u hlu.le ((U x).solution.path (s+t) ω)) =
      (P.restrict A).map (F.reflectedObservation hlu (s+t) x) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae (hU x)] with ω h
    exact congrArg (projIcc l u hlu.le) (h (s+t) le_rfl)
  have hRight : (P.restrict A).map (fun ω => projIcc l u hlu.le ((U x).solution.path s ω)) =
      (P.restrict A).map (F.reflectedObservation hlu s x) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae (hU x)] with ω h
    exact congrArg (projIcc l u hlu.le) (h s le_self_add)
  rwa [hLeft,hRight] at hEval

/-- Chapman–Kolmogorov for the actual two-wall kernel, including time
zero and starts on either physical reflecting wall. -/
theorem reflectedTimeKernel_add (s t : ℝ≥0) :
    F.reflectedTimeKernel hlu hNull Lb hb (s+t) =
      F.reflectedTimeKernel hlu hNull Lb hb t ∘ₖ F.reflectedTimeKernel hlu hNull Lb hb s := by
  ext x A hA
  rw [Kernel.comp_apply]
  change F.reflectedTimeLaw hlu (s+t) x A =
    ((F.reflectedTimeLaw hlu s x).bind (F.reflectedTimeLaw hlu t)) A
  have h := F.reflectedTimeLaw_eq_bind hlu hNull Lb hb x s t (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  exact congrArg (fun m : Measure (Icc l u) => m A) h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
