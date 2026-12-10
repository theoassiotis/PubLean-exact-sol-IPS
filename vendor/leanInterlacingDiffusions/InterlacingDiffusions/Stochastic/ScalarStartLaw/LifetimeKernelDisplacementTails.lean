module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangle
public import InterlacingDiffusions.Stochastic.CompactExitMomentTails
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
import Mathlib.Tactic

/-! Uniform polynomial separation tails for the actual lifetime-killed
scalar kernel. Compact stopped moments bound the separated mass, including
paths that survive after leaving the comparison interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic.ScalarStoppedMoments

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

include R in
private theorem stage_clock_path_agree (n : ℕ) (x : I)
    (hx : x.val ∈ Ioo (E.lower n) (E.upper n)) :
    let X := F.interior x
    let S := (F.stages n).stopped ⟨x.val,hx⟩
    let τ := scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n)
    ∀ᵐ ω ∂P, τ ω ≤ X.clock n ω ∧ ∀ t ≤ τ ω, X.path t ω = S.path t ω := by
  let X := F.interior x
  let S := (F.stages n).stopped ⟨x.val,hx⟩
  let E' := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  have hLower : E'.lower n ≤ E.lower n := E.lower_antitone (le_max_left _ _)
  have hUpper : E.upper n ≤ E'.upper n := E.upper_monotone (le_max_left _ _)
  have hCons := ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    hLower hx.2 hx.1 hUpper (E'.inside n) (scalarInteriorHorizon_pos n)
    (scalarInteriorHorizon_pos n) le_rfl S (X.prefix_data n) ((F.stages n).cap ⟨x.val,hx⟩)
    (X.noise_cap n) ((F.stages n).bounded ⟨x.val,hx⟩) (X.noise_bound n)
  filter_upwards [hCons,X.path_prefix] with ω hω hPath
  exact ⟨hω.1,fun t ht => (hPath n t (ht.trans hω.1)).trans (hω.2 t ht).symm⟩

private theorem tail_le_compact_stopped (n : ℕ) (x : I)
    (hx : x.val ∈ Ioo (E.lower n) (E.upper n)) (t : ℝ≥0) (ht : t < scalarInteriorHorizon n)
    {δ ε : ℝ} (hδε : δ ≤ ε) (hWall : δ ≤ min (x.val-E.lower n) (E.upper n-x.val)) :
    let S := (F.stages n).stopped ⟨x.val,hx⟩
    (F.kernel R (x,t)).real {y | ε ≤ |y-x.val|} ≤
      P.real {ω | δ ≤ |S.compactStoppedPath t ω-x.val|} := by
  let X := F.interior x
  let S := (F.stages n).stopped ⟨x.val,hx⟩
  let τ := scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n)
  have hCons := F.stage_clock_path_agree R n x hx
  have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  let D : Set ℝ := {y | ε ≤ |y-x.val|}
  have hD : MeasurableSet D := measurableSet_le measurable_const (by fun_prop)
  change (F.kernel R (x,t)).real D ≤ _
  rw [measureReal_def, F.kernel_apply, ScalarInteriorFamily.killedLaw,
    Measure.map_apply hXm hD, Measure.restrict_apply (hXm hD), measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hCons] with ω hω
  intro h
  have hSep : ε ≤ |X.path t ω-x.val| := h.1
  by_cases hExit : τ ω ≤ t
  · exact hWall.trans (S.early_exit_displacement
      (scalarInteriorHorizon_pos n) hx.1 hx.2 t ht ω hExit)
  · have htτ : t ≤ τ ω := (lt_of_not_ge hExit).le
    have hEq : X.path t ω = S.path t ω := hω.2 t htτ
    change δ ≤ |S.path (min t (τ ω)) ω-x.val|
    rw [min_eq_left htτ, ← hEq]
    exact hδε.trans hSep

private theorem exists_stage_margin {p q ε : ℝ} (hpq : p ≤ q)
    (hK : Icc p q ⊆ I) (hε : 0 < ε) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      (Icc p q ⊆ Ioo (E.lower n) (E.upper n)) ∧
      ∀ x ∈ Icc p q, δ ≤ min (x-E.lower n) (E.upper n-x) := by
  obtain ⟨n,hn⟩ := E.eventually_contains_compact isCompact_Icc hK
  let l := E.lower n
  let u := E.upper n
  have hFit : Icc p q ⊆ Ioo l u := hn n le_rfl
  have hlp : l < p := (hFit ⟨le_rfl,hpq⟩).1
  have hqu : q < u := (hFit ⟨hpq,le_rfl⟩).2
  let δ := min ε (min (p-l) (u-q))
  have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr hlp) (sub_pos.mpr hqu))
  refine ⟨n,δ,hδ,min_le_left _ _,hFit,?_⟩
  intro x hx
  exact (min_le_right _ _).trans (min_le_min (by linarith [hx.1]) (by linarith [hx.2]))

private theorem le_one_scalarInteriorHorizon (n : ℕ) : 1 ≤ scalarInteriorHorizon n := by
  unfold scalarInteriorHorizon
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

include R in
private theorem uniform_stage_displacement_tail (n : ℕ) {p q δ : ℝ} (hpq : p ≤ q)
    (hFit : Icc p q ⊆ Ioo (E.lower n) (E.upper n)) (hδ : 0 < δ) :
    ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧ ∀ (x : I) (hx : x.val ∈ Icc p q) (m : ℕ)
      (t : ℝ≥0), t ≤ scalarInteriorHorizon n →
      let S := (F.stages n).stopped ⟨x.val,hFit hx⟩
      P.real {ω | δ ≤ |S.compactStoppedPath t ω-x.val|} ≤ C m*(t:ℝ)^m := by
  let l := E.lower n
  let u := E.upper n
  have hlp : l < p := (hFit ⟨le_rfl,hpq⟩).1
  have hqu : q < u := (hFit ⟨hpq,le_rfl⟩).2
  have hI : Icc l u ⊆ I := E.inside n
  have ha := R.diffusion.continuousOn.mono hI
  have hb := R.drift.mono hI
  obtain ⟨A₀,hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let A := max A₀ 0
  let B₀' := max B₀ 0
  let D := u-l
  have hA : 0 ≤ A := le_max_right _ _
  have hB' : 0 ≤ B₀' := le_max_right _ _
  have hD : 0 ≤ D := sub_nonneg.mpr (hlp.le.trans (hpq.trans hqu.le))
  have haBound (z : ℝ) (hz : z ∈ Icc l u) : a z ≤ A :=
    (le_abs_self _).trans ((hA₀ z hz).trans (le_max_left _ _))
  have hbBound (z : ℝ) (hz : z ∈ Icc l u) : |b z| ≤ B₀' :=
    (hB₀ z hz).trans (le_max_left _ _)
  let M := momentConstant (generatorCoeff A B₀' D)
  let C (m : ℕ) := max 1 (M m / δ^(2*m))
  refine ⟨C,fun _ => le_max_left _ _,fun x hx m t ht => ?_⟩
  have hx' := hFit hx
  let z : Ioo l u := ⟨x.val,hx'⟩
  let S := (F.stages n).stopped z
  have hDz (y : ℝ) (hy : y ∈ Icc l u) : |y-x.val| ≤ D := by
    have hx'' := Ioo_subset_Icc_self hx'
    rw [abs_le]
    dsimp [D]
    constructor <;> linarith [hy.1,hy.2,hx''.1,hx''.2]
  have hM := S.compact_moment_tail ((F.stages n).cap z) ((F.stages n).bounded z)
    (scalarInteriorHorizon_pos n) hx'.1 hx'.2 ha hb A B₀' D hA hB' hD
    (fun y hy => (R.positive y (hI hy)).le) haBound hbBound hDz m t ht δ hδ
  calc
    P.real {ω | δ ≤ |S.compactStoppedPath t ω-x.val|} ≤ (M m * (t:ℝ)^m)/δ^(2*m) := by
      apply (le_div_iff₀ (pow_pos hδ (2*m))).mpr
      rw [mul_comm]
      exact hM
    _ = (M m/δ^(2*m))*(t:ℝ)^m := by ring
    _ ≤ C m*(t:ℝ)^m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- On a fixed compact interior interval the probability of a displacement
at least `ε` is uniformly bounded by every integer power of time. Time zero
uses the actual identity row. The estimate for `t ≥ 1` uses subprobability. -/
theorem kernel_displacement_tail_le_pow {p q ε : ℝ} (hpq : p ≤ q)
    (hK : Icc p q ⊆ I) (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (x : I), x.val ∈ Icc p q →
      ∀ (m : ℕ) (t : ℝ≥0),
      (F.kernel R (x,t)).real {y | ε ≤ |y-x.val|} ≤ C m * (t : ℝ)^m := by
  obtain ⟨n,δ,hδ,hδε,hFit,hWall⟩ := exists_stage_margin (E := E) hpq hK hε
  obtain ⟨C,hC,hBound⟩ := F.uniform_stage_displacement_tail R n hpq hFit hδ
  refine ⟨C,fun m => zero_le_one.trans (hC m),fun x hx m t => ?_⟩
  by_cases ht : t < 1
  · have htN := ht.trans_le (le_one_scalarInteriorHorizon n)
    exact (F.tail_le_compact_stopped R n x (hFit hx) t htN hδε (hWall _ hx)).trans
      (hBound x hx m t htN.le)
  · have hMass := (measure_mono (subset_univ {y : ℝ | ε ≤ |y-x.val|})).trans (F.kernel_mass_le_one R (x,t))
    have hReal : (F.kernel R (x,t)).real {y | ε ≤ |y-x.val|} ≤ 1 := by
      simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hMass
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast le_of_not_gt ht
    exact hReal.trans (by
      rw [← one_mul (1 : ℝ)]
      exact mul_le_mul (hC m) (one_le_pow₀ ht') zero_le_one
        (zero_le_one.trans (hC m)))

/-- The mass defect of an interior-killed row is uniformly of every
integer order on a compact set of starts. An actual lifetime expiry forces
an earlier physical exit of the fixed compact comparison interval. -/
theorem kernel_mass_defect_le_pow {p q : ℝ} (hpq : p ≤ q)
    (hK : Icc p q ⊆ I) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (x : I), x.val ∈ Icc p q →
      ∀ (m : ℕ) (t : ℝ≥0),
      1-(F.kernel R (x,t)).real univ ≤ C m*(t:ℝ)^m := by
  obtain ⟨n,δ,hδ,_,hFit,hWall⟩ := exists_stage_margin (E := E) hpq hK zero_lt_one
  obtain ⟨C,hC,hBound⟩ := F.uniform_stage_displacement_tail R n hpq hFit hδ
  refine ⟨C,fun m => zero_le_one.trans (hC m),fun x hx m t => ?_⟩
  let X := F.interior x
  let A : Set Ω := {ω | (t : WithTop ℝ≥0) < X.lifetime ω}
  have hAm : MeasurableSet A := ℱ.le t _ (X.survival_measurableSet t)
  have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hMass : (F.kernel R (x,t)).real univ = P.real A := by
    rw [measureReal_def,F.kernel_apply,ScalarInteriorFamily.killedLaw,
      Measure.map_apply hXm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  rw [hMass,← probReal_compl_eq_one_sub hAm]
  by_cases ht : t < 1
  · have htN := ht.trans_le (le_one_scalarInteriorHorizon n)
    let S := (F.stages n).stopped ⟨x.val,hFit hx⟩
    let τ := scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n)
    have hComp : P.real Aᶜ ≤ P.real {ω | δ ≤ |S.compactStoppedPath t ω-x.val|} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [F.stage_clock_path_agree R n x (hFit hx)] with ω hω
      intro hw
      have hDie : X.lifetime ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt hw
      have hX : X.clock n ω ≤ t := WithTop.coe_le_coe.mp
        ((le_iSup (fun j => (X.clock j ω : WithTop ℝ≥0)) n).trans hDie)
      have hτ : τ ω ≤ t := hω.1.trans hX
      exact (hWall _ hx).trans (S.early_exit_displacement
        (scalarInteriorHorizon_pos n) (hFit hx).1 (hFit hx).2 t htN ω hτ)
    exact hComp.trans (hBound x hx m t htN.le)
  · have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast le_of_not_gt ht
    exact measureReal_le_one.trans (by
      rw [← one_mul (1 : ℝ)]
      exact mul_le_mul (hC m) (one_le_pow₀ ht') zero_le_one (zero_le_one.trans (hC m)))

private theorem absorbed_cdf_sub_step_eq_badSide (x : I) (t : ℝ≥0) (y : ℝ) :
    let A : Set Ω := {ω | (F.interior x).absorbedPath t ω ≤ (y : EReal)}
    let Bad := if x.val ≤ y then Aᶜ else A
    |F.absorbedRealCDF t x.val y-(if x.val ≤ y then 1 else 0)| = P.real Bad := by
  let X := F.interior x
  let A : Set Ω := {ω | X.absorbedPath t ω ≤ (y : EReal)}
  have hXm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hAm : MeasurableSet A := hXm measurableSet_Iic
  have hMass : F.absorbedRealCDF t x.val y = P.real A := by
    rw [F.absorbedRealCDF_apply x.property,measureReal_def,ScalarInteriorFamily.absorbedLaw,
      Measure.map_apply hXm measurableSet_Iic]
    rfl
  change |F.absorbedRealCDF t x.val y-(if x.val ≤ y then 1 else 0)| =
    P.real (if x.val ≤ y then Aᶜ else A)
  by_cases hxy : x.val ≤ y
  · rw [hMass,ite_eq_left hxy,ite_eq_left hxy,probReal_compl_eq_one_sub hAm,
      abs_of_nonpos (sub_nonpos.mpr measureReal_le_one),neg_sub]
  · rw [hMass,ite_eq_right hxy,ite_eq_right hxy,sub_zero,abs_of_nonneg (show 0 ≤ P.real A from ENNReal.toReal_nonneg)]

include R in
/-- At separated starts and thresholds the actual full absorbed CDF
approaches its time-zero side indicator at every integer order, uniformly
over compact interior starting points. Endpoint atoms remain in the CDF. -/
theorem absorbedRealCDF_sub_step_le_pow {p q ε : ℝ} (hpq : p ≤ q)
    (hK : Icc p q ⊆ I) (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ (x : I), x.val ∈ Icc p q →
      ∀ (m : ℕ) (t : ℝ≥0) (y : ℝ), ε ≤ |y-x.val| →
      |F.absorbedRealCDF t x.val y-(if x.val ≤ y then 1 else 0)| ≤ C m*(t:ℝ)^m := by
  obtain ⟨n,δ,hδ,hδε,hFit,hWall⟩ := exists_stage_margin (E := E) hpq hK hε
  obtain ⟨C,hC,hBound⟩ := F.uniform_stage_displacement_tail R n hpq hFit hδ
  refine ⟨C,fun m => zero_le_one.trans (hC m),fun x hx m t y hSep => ?_⟩
  rw [F.absorbed_cdf_sub_step_eq_badSide]
  let X := F.interior x
  let A : Set Ω := {ω | X.absorbedPath t ω ≤ (y : EReal)}
  let Bad := if x.val ≤ y then Aᶜ else A
  change P.real Bad ≤ C m*(t:ℝ)^m
  by_cases ht : t < 1
  · have htN := ht.trans_le (le_one_scalarInteriorHorizon n)
    let S := (F.stages n).stopped ⟨x.val,hFit hx⟩
    let τ := scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n)
    have hComp : P.real Bad ≤ P.real {ω | δ ≤ |S.compactStoppedPath t ω-x.val|} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [F.stage_clock_path_agree R n x (hFit hx)] with ω hω
      intro hw
      by_cases hExit : τ ω ≤ t
      · exact (hWall _ hx).trans (S.early_exit_displacement
          (scalarInteriorHorizon_pos n) (hFit hx).1 (hFit hx).2 t htN ω hExit)
      · have hBefore : t < τ ω := lt_of_not_ge hExit
        have hAlive : (t : WithTop ℝ≥0) < X.lifetime ω :=
          (WithTop.coe_lt_coe.mpr (hBefore.trans_le hω.1)).trans_le
            (le_iSup (fun j => (X.clock j ω : WithTop ℝ≥0)) n)
        have hAbs : X.absorbedPath t ω = (X.path t ω : EReal) := ite_eq_left hAlive
        have hEq : X.path t ω = S.path t ω := hω.2 t hBefore.le
        change δ ≤ |S.path (min t (τ ω)) ω-x.val|
        rw [min_eq_left hBefore.le,← hEq]
        apply hδε.trans
        by_cases hxy : x.val ≤ y
        · have hBad' : ¬X.absorbedPath t ω ≤ (y : EReal) := by
            simpa only [Bad,ite_eq_left hxy,A,mem_compl_iff,mem_ofPred_eq] using hw
          rw [hAbs,EReal.coe_le_coe_iff] at hBad'
          have hSide : y < X.path t ω := lt_of_not_ge hBad'
          rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hSep
          rw [abs_of_nonneg (sub_nonneg.mpr (hxy.trans hSide.le))]
          linarith only [hSep,hSide]
        · have hSide : X.path t ω ≤ y := by
            have hBad' : X.absorbedPath t ω ≤ (y : EReal) := by
              simpa only [Bad,ite_eq_right hxy,A,mem_ofPred_eq] using hw
            rwa [hAbs,EReal.coe_le_coe_iff] at hBad'
          have hxy' := le_of_not_ge hxy
          rw [abs_of_nonpos (sub_nonpos.mpr hxy')] at hSep
          rw [abs_of_nonpos (sub_nonpos.mpr (hSide.trans hxy'))]
          linarith only [hSep,hSide]
    exact hComp.trans (hBound x hx m t htN.le)
  · have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast le_of_not_gt ht
    exact measureReal_le_one.trans (by
      rw [← one_mul (1 : ℝ)]
      exact mul_le_mul (hC m) (one_le_pow₀ ht') zero_le_one (zero_le_one.trans (hC m)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
