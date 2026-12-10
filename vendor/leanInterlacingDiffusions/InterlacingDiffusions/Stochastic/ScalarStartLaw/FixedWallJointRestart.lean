module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointContinuousLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {hσc : Continuous σ} {l u : ℝ} {T : ℝ≥0}
  {Lσ Lb C : ℝ≥0}
  (Z : ∀ i (x : Icc l u), FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b hσc l u T (fun _ => x.1))

def fixedWallJointCappedPath (x : ι → Icc l u) (ω : Ω) (p : ι × ℝ≥0) : ℝ :=
  (Z p.1 (x p.1)).solution.path (min p.2 T) ω

theorem fixedWallJointCappedPath_measurable (x : ι → Icc l u) :
    Measurable (fixedWallJointCappedPath Z x) :=
  Measurable.of_eval fun p =>
    (((Z p.1 (x p.1)).solution.adapted (min p.2 T)).mono (ℱ.le _)).measurable

variable (hlu : l ≤ u) (hσ : LipschitzOnWith Lσ σ (Icc l u))
  (hb : LipschitzOnWith Lb b (Icc l u)) (hσb : ∀ z ∈ Icc l u, ‖σ z‖ ≤ (C : ℝ))

include hlu hσ hb hσb in
theorem measurable_fixedWallJointCappedPath_law [Fintype ι] :
    Measurable (fun x => Measure.map (fixedWallJointCappedPath Z x) P) := by
  apply measurable_path_law_of_coordinate_tendstoInMeasure (fixedWallJointCappedPath Z)
    (fun x p => (((Z p.1 (x p.1)).solution.adapted (min p.2 T)).mono (ℱ.le _)).measurable)
  intro xs x hx p
  exact fixedWallPicardPrefix_tendstoInMeasure_of_start hlu hσ hb hσb (Z p.1)
    (fun n => xs n p.1) (x p.1) (((continuous_apply p.1).tendsto x).comp hx) p.2

private theorem fixedWallJointCappedPath_indep [P.IsComplete] (x : ι → Icc l u) {m : MeasurableSpace Ω}
    (hSep : l < u) (hbc : Continuous b)
    (hI : Indep (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) m P) :
    Indep (MeasurableSpace.comap (fixedWallJointCappedPath Z x) inferInstance) m P := by
  let β := fun ω i t => B i t ω
  let mβ := MeasurableSpace.comap β inferInstance
  have hProj (i : ι) :
      MeasurableSpace.comap (fun ω t => B i t ω) inferInstance ≤ mβ :=
    MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply i) rfl
  have hPath : Measurable[relativeCompletion P mβ] (fixedWallJointCappedPath Z x) := by
    let : MeasurableSpace Ω := relativeCompletion P mβ
    apply Measurable.of_eval
    intro p
    have he := (measurable_pi_apply p.2).comp
      (fixedWallPicardPrefix_measurable_brownian_completion (Z p.1 (x p.1)) hbc hSep)
    exact he.mono (relativeCompletion_mono P (hProj p.1)) le_rfl
  exact indep_of_indep_of_le_left (indep_relativeCompletion_left P hI) hPath.comap_le

include hlu hσ hb hσb in
/-- The actual capped reflected paths are jointly the deterministic-start
mixture on an initial event under vector independence from the past. -/
theorem fixedWallJointCappedPath_law_eq_bind [Fintype ι] [P.IsComplete]
    (hSep : l < u) (hbc : Continuous b)
    (Y : ∀ i, FixedWallPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b l u T)
    (hIndependent : Indep
      (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω (p : ι × ℝ≥0) => (Y p.1).path (min p.2 T) ω) (P.restrict A) =
      (Measure.map (fun ω j => projIcc l u hlu ((Y j).path 0 ω)) (P.restrict A)).bind
        (fun x => Measure.map (fixedWallJointCappedPath Z x) P) := by
  let η (ω : Ω) (j : ι) := projIcc l u hlu ((Y j).path 0 ω)
  let i (n : ℕ) (ω : Ω) (j : ι) := roundedStartIndex n ((Y j).path 0 ω)
  let a (n : ℕ) (k : ι → ℤ) (j : ι) := projIcc l u hlu (roundedStartValue n (k j))
  let ξ (n : ℕ) (ω : Ω) := a n (i n ω)
  have hη₀ (j : ι) : Measurable[ℱ 0] (fun ω => η ω j) :=
    continuous_projIcc.measurable.comp ((Y j).adapted 0).measurable
  have hiEval (n : ℕ) (j : ι) : Measurable[ℱ 0] (fun ω => i n ω j) :=
    (measurable_roundedStartIndex n).comp ((Y j).adapted 0).measurable
  have hi (n : ℕ) : Measurable[ℱ 0] (i n) := by
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval (hiEval n)
  have ha (n : ℕ) : Measurable (a n) := Measurable.of_eval fun j =>
    continuous_projIcc.measurable.comp ((measurable_roundedStartValue n).comp (measurable_pi_apply j))
  have hξ (n : ℕ) : Measurable (ξ n) := (ha n).comp ((hi n).mono (ℱ.le 0) le_rfl)
  have hη : Measurable η := Measurable.of_eval fun j => (hη₀ j).mono (ℱ.le 0) le_rfl
  let X (n : ℕ) (j : ι) := countableFixedWallPrefix (hiEval n j)
    (fun k => (Z j (projIcc l u hlu (roundedStartValue n k))).solution)
  have hX0 (n : ℕ) (j : ι) (ω : Ω) : (X n j).path 0 ω = (ξ n ω j : ℝ) :=
    (Z j (ξ n ω j)).initial ω
  have hηVal (j : ι) : ∀ᵐ ω ∂P, (η ω j : ℝ) = (Y j).path 0 ω := by
    filter_upwards [(Y j).lower_bound,(Y j).upper_bound] with ω hL hU
    exact congrArg Subtype.val (projIcc_of_mem hlu ⟨hL 0 bot_le,hU 0 bot_le⟩)
  have hDiff (n : ℕ) (j : ι) : ∀ᵐ ω ∂P,
      |(X n j).path 0 ω-(Y j).path 0 ω| ≤ 1/(n+1 : ℝ) := by
    filter_upwards [hηVal j] with ω hω
    have h := (LipschitzWith.projIcc hlu).dist_le_mul
      (roundedStartValue n (i n ω j)) ((Y j).path 0 ω)
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq] at h
    rw [hX0,← hω]
    exact h.trans (by
      rw [abs_sub_comm]
      exact abs_sub_roundedStartValue_le n ((Y j).path 0 ω))
  have hInit (n : ℕ) (j : ι) : (∫ ω, |(X n j).path 0 ω-(Y j).path 0 ω| ∂P) ≤ 1/(n+1 : ℝ) := by
    have hm : AEStronglyMeasurable (fun ω => |(X n j).path 0 ω-(Y j).path 0 ω|) P :=
      (continuous_abs.comp_stronglyMeasurable
        ((((X n j).adapted 0).sub ((Y j).adapted 0)).mono (ℱ.le 0))).aestronglyMeasurable
    have hi := (integrable_const (1/(n+1 : ℝ))).mono' hm (by
      simpa only [Real.norm_eq_abs,abs_abs] using hDiff n j)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const (1/(n+1 : ℝ))) (hDiff n j)
  have hClose (p : ι × ℝ≥0) :
      TendstoInMeasure (P.restrict A) (fun n => (X n p.1).path (min p.2 T))
        atTop ((Y p.1).path (min p.2 T)) := by
    have hInitLimit :
        Tendsto (fun n => ∫ ω, |(X n p.1).path 0 ω-(Y p.1).path 0 ω| ∂P) atTop (𝓝 0) :=
      squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => hInit n p.1)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h := fixedWallPrefix_tendstoInMeasure_of_initial (fun n => X n p.1) (Y p.1)
      hlu Lσ Lb C hσ hb hσb hInitLimit p.2
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  let K (x : ι → Icc l u) := Measure.map (fixedWallJointCappedPath Z x) P
  have hK : Measurable K := measurable_fixedWallJointCappedPath_law Z hlu hσ hb hσb
  have hMix (n : ℕ) :
      Measure.map (fun ω (p : ι × ℝ≥0) => (X n p.1).path (min p.2 T) ω) (P.restrict A) =
        (Measure.map (ξ n) (P.restrict A)).bind K := by
    have h := countable_select_map_restrict_eq_bind (P := P) (ℱ.le 0) (hi n)
      (X := fun k => fixedWallJointCappedPath Z (a n k))
      (fun k => fixedWallJointCappedPath_measurable Z (a n k))
      (fun k => (fixedWallJointCappedPath_indep Z (a n k) hSep hbc hIndependent).symm) hA
    change _ = (Measure.map (a n ∘ i n) (P.restrict A)).bind K
    rw [← Measure.map_map (ha n) ((hi n).mono (ℱ.le 0) le_rfl),
      Measure.bind_map (ha n).aemeasurable hK.aemeasurable]
    exact h
  have hξlim (ω : Ω) : Tendsto (fun n => ξ n ω) atTop (𝓝 (η ω)) :=
    tendsto_pi_nhds.mpr fun j =>
      (continuous_projIcc.tendsto ((Y j).path 0 ω)).comp (roundedStartValue_tendsto ((Y j).path 0 ω))
  exact pathLaw_eq_bind_of_coordinate_limit (fixedWallJointCappedPath Z)
    (fun x p => (((Z p.1 (x p.1)).solution.adapted (min p.2 T)).mono (ℱ.le _)).measurable) hK
    (fun xs x h p => fixedWallPicardPrefix_tendstoInMeasure_of_start hlu hσ hb hσb (Z p.1)
      (fun n => xs n p.1) (x p.1) (((continuous_apply p.1).tendsto x).comp h) p.2)
    ξ η hξ hη (ae_of_all _ hξlim)
    (fun n ω (p : ι × ℝ≥0) => (X n p.1).path (min p.2 T) ω)
    (fun ω p => (Y p.1).path (min p.2 T) ω)
    (fun n p => (((X n p.1).adapted (min p.2 T)).mono (ℱ.le _)).measurable)
    (fun p => (((Y p.1).adapted (min p.2 T)).mono (ℱ.le _)).measurable) hClose hMix

end InterlacingDiffusions.Stochastic.ScalarStartLaw
