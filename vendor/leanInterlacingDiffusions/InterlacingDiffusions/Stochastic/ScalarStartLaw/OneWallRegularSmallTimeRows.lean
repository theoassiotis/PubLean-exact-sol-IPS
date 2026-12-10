module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallInteriorSubmeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockRowTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerTerminalDerivativeEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeAbsorbedBlockBEstimates
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelRieszRepresentation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelEvaluation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeDiagonal

/-! Small-time estimates for the actual regular reflecting continuation
on compact interior windows, including its full endpoint-absorbed CDF. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory symmDiff InnerProductSpace BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "bd" => (fun z => deriv a z-b z)
local notation "khat" => (1/(a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "shat" => scalarScaleDensity a bd c khat
local notation "speedhat" => scalarSpeedDensity a bd c khat
local notation "speed" => scalarSpeedDensity a b c k
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "State" => insert wall I

include D in
/-- The two genuine full scalar CDFs can only differ on the event that
the interior lifetime has ended by the observation time. -/
theorem abs_absorbedRealCDF_sub_interior_le_mass_defect (t : ℝ≥0) (x : I) (y : ℝ) :
    |F.absorbedRealCDF t x.val y - U.absorbedRealCDF t x.val y| ≤
      1 - (U.kernel R (x,t)).real univ := by
  let X := F.actual ⟨x.val,Or.inr x.property⟩
  let Y := U.interior x
  let Alive : Set Ω := {ω | (t : WithTop ℝ≥0) < Y.lifetime ω}
  let A : Set Ω := {ω | X.absorbedPath t ω ≤ (y : EReal)}
  let V : Set Ω := {ω | Y.absorbedPath t ω ≤ (y : EReal)}
  have hXm : Measurable (X.absorbedPath t) := X.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hYm : Measurable (Y.absorbedPath t) := Y.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hAm : MeasurableSet A := hXm measurableSet_Iic
  have hVm : MeasurableSet V := hYm measurableSet_Iic
  have hAlive : MeasurableSet Alive := ℱ.le t _ (Y.survival_measurableSet t)
  have hA : F.absorbedRealCDF t x.val y = P.real A := by
    rw [F.absorbedRealCDF_apply (Or.inr x.property),measureReal_def,ScalarOneWallFamily.absorbedLaw,
      Measure.map_apply hXm measurableSet_Iic]
    rfl
  have hV : U.absorbedRealCDF t x.val y = P.real V := by
    rw [U.absorbedRealCDF_apply x.property,measureReal_def,ScalarInteriorFamily.absorbedLaw,
      Measure.map_apply hYm measurableSet_Iic]
    rfl
  have hMass : (U.kernel R (x,t)).real univ = P.real Alive := by
    rw [measureReal_def,U.kernel_apply R x t,ScalarInteriorFamily.killedLaw,
      Measure.map_apply ((Y.path_adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
    rfl
  rw [hA,hV,hMass,← probReal_compl_eq_one_sub hAlive]
  refine (abs_measureReal_sub_le_measureReal_symmDiff hAm.nullMeasurableSet hVm.nullMeasurableSet).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [X.agrees_before_interior_lifetime Y R D] with ω hω hbad
  intro hIn
  have hY : (t : WithTop ℝ≥0) < Y.lifetime ω := hIn
  have hSame : X.absorbedPath t ω = Y.absorbedPath t ω := by
    rw [ScalarOneWallFamily.absorbedPath,ScalarInteriorFamily.absorbedPath,
      ite_eq_left (hω t hY).1,ite_eq_left hY,(hω t hY).2]
  have hSide : ω ∈ A ↔ ω ∈ V := by
    change (X.absorbedPath t ω ≤ (y : EReal)) ↔ Y.absorbedPath t ω ≤ (y : EReal)
    rw [hSame]
  exact (mem_symmDiff.mp hbad).elim (fun h => h.2 (hSide.mp h.1)) (fun h => h.2 (hSide.mpr h.1))

include U D R hc in
/-- On compact interior windows the actual continued B row is bounded,
and its difference from the time-zero side indicator decays at every
integer order away from the diagonal. -/
theorem absorbedRealCDF_B_entry_bounds_insertWall {l r ε : ℝ} (hlr : l ≤ r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      (∀ (t : ℝ≥0) (x : I), x.val ∈ Icc l r → ∀ y ∈ Icc l r, ∀ d : ℝ, d = 0 ∨ d = 1 →
        |mhat y*(F.absorbedRealCDF t x.val y-d)| ≤ M) ∧
      ∀ (t : ℝ≥0) (x : I), x.val ∈ Icc l r → ∀ y ∈ Icc l r, ε ≤ |y-x.val| →
        ∀ n, |mhat y*(F.absorbedRealCDF t x.val y-(if x.val ≤ y then 1 else 0))|
          ≤ C n*(t:ℝ)^n := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.scaleDensity_continuousOn hc k).mono hJ)
  let M := max 0 A
  have hM : 0 ≤ M := le_max_left _ _
  have hScale (z : ℝ) (hz : z ∈ Icc l r) : |mhat z| ≤ M := (hA z hz).trans (le_max_right _ _)
  obtain ⟨B₀,hB₀,hTail⟩ := U.absorbedRealCDF_sub_step_le_pow R hlr hJ hε
  obtain ⟨D₀,hD₀,hDefect⟩ := U.kernel_mass_defect_le_pow R hlr hJ
  refine ⟨M,hM,fun n => M*(B₀ n+D₀ n),fun n => mul_nonneg hM (add_nonneg (hB₀ n) (hD₀ n)),?_,?_⟩
  · intro t x _ y hy d hd
    have h := F.absorbedRealCDF_mem_unitInterval_insertWall (t := t) (y := y) (Or.inr x.property)
    have hCDF : |F.absorbedRealCDF t x.val y-d| ≤ 1 := by
      rcases hd with rfl|rfl
      · rw [sub_zero,abs_of_nonneg h.1]
        exact h.2
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
        linarith only [h.1]
    rw [abs_mul, ← mul_one M]
    exact mul_le_mul (hScale y hy) hCDF (abs_nonneg _) hM
  · intro t x hx y hy hSep n
    let d : ℝ := if x.val ≤ y then 1 else 0
    have hErr : |F.absorbedRealCDF t x.val y - U.absorbedRealCDF t x.val y| ≤
        D₀ n*(t:ℝ)^n :=
      (F.abs_absorbedRealCDF_sub_interior_le_mass_defect U R D t x y).trans (hDefect x hx n t)
    have hCDF : |F.absorbedRealCDF t x.val y-d| ≤ (B₀ n+D₀ n)*(t:ℝ)^n := by
      have hTri := abs_sub_le (F.absorbedRealCDF t x.val y) (U.absorbedRealCDF t x.val y) d
      have hOrig : |U.absorbedRealCDF t x.val y - d| ≤ B₀ n*(t:ℝ)^n := hTail x hx n t y hSep
      exact hTri.trans ((add_le_add hErr hOrig).trans_eq (by ring))
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hScale y hy) hCDF (abs_nonneg _) hM

include G hc hk q₀ huv hEnd in
/-- On compact interior windows the literal C and D entries for continued
reflection have the dual killed row's small-time bounds. -/
theorem actualOneWallBlockCD_local_separated_small_time_bounds
    {l α β r ε : ℝ} (hl : l < α) (hαβ : α ≤ β) (hr : β < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (y z : I), y.val ∈ Icc α β → z.val ∈ Icc α β →
        |diffusionTerminalC (p t u v) mhat y.val z.val| ≤ M/(t:ℝ)^2 ∧
        |phat t y.val z.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |z.val-y.val| → ∀ n,
          |diffusionTerminalC (p t u v) mhat y.val z.val| ≤ C n*(t:ℝ)^n ∧
          |phat t y.val z.val| ≤ C n*(t:ℝ)^n) := by
  let Cdual (t : ℝ≥0) (z y : ℝ) := scalarBlockCEntry a bd c khat
    (fun (s w : ℝ) => phat s.toNNReal w y) (t : ℝ) z
  obtain ⟨A,hA,A₀,hA₀,hTail⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    G R.dual hNull hc hkhat hl hαβ hr hJ hε
  have hK := (Icc_subset_Icc hl.le hr.le).trans hJ
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.dual.scaleDensity_continuousOn hc khat).mono hK)
  obtain ⟨T,hT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((((R.dual.speedDensity_continuousOn hc hkhat).mono hK).inv₀
      (fun z hz => (R.dual.speedDensity_pos hkhat (hK hz)).ne')))
  let K := 1+max S 0*max T 0
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hTransfer (t : ℝ≥0) (ht : 0 < t) (y z : I)
      (hy : y.val ∈ Icc α β) (hz : z.val ∈ Icc α β) :
      |diffusionTerminalC (p t u v) mhat y.val z.val| ≤ K*|Cdual t z.val y.val| := by
    have hC := F.hasDerivAt_normalizedDualDensity_eq_actualOneWall_C G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht y z
    have hD := hasDerivAt_actualNormalizedDensity_terminal G R.dual hNull hc hkhat ht y z
    have hEq : diffusionTerminalC (p t u v) mhat y.val z.val =
        deriv (fun w => phat t w y.val) z.val / speedhat y.val :=
      hC.deriv.symm.trans hD.deriv
    have hp := scalarScaleDensity_pos a bd c hkhat z.val
    have hEq' : |deriv (fun w => phat t w y.val) z.val| = |shat z.val| * |Cdual t z.val y.val| := by
      simp only [Cdual,scalarBlockCEntry,Real.toNNReal_coe,abs_mul,abs_neg,abs_inv,abs_of_pos hp]
      rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    have hSb : |shat z.val| ≤ max S 0 := (hS _ hz).trans (le_max_left _ _)
    have hTb : |(speedhat y.val)⁻¹| ≤ max T 0 := (hT _ hy).trans (le_max_left _ _)
    rw [hEq,div_eq_mul_inv,abs_mul,hEq']
    calc
      _ = (|shat z.val| * |(speedhat y.val)⁻¹|) * |Cdual t z.val y.val| := by ring
      _ ≤ (max S 0*max T 0) * |Cdual t z.val y.val| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSb hTb (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
      _ ≤ K * |Cdual t z.val y.val| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  refine ⟨K*A,mul_nonneg hK₀ hA,fun n => K*A₀ n,fun n => mul_nonneg hK₀ (hA₀ n),?_⟩
  intro t ht ht₁ y z hy hz
  have hC := hTransfer t ht y z hy hz
  have hB := (hTail t ht ht₁ z y hz hy).2.1
  have hD := (hTail t ht ht₁ y z hy hz).1
  refine ⟨hC.trans ?_, hD.trans ?_, ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hB hK₀
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hA hK₁) (by positivity)
  · intro hSep n
    have hSep' : ε ≤ |y.val-z.val| := by rwa [abs_sub_comm]
    have hC' := ((hTail t ht ht₁ z y hz hy).2.2 hSep' n).2
    have hD' := ((hTail t ht ht₁ y z hy hz).2.2 hSep n).1
    exact ⟨hC.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC' hK₀),
      hD'.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hA₀ n) hK₁) (by positivity))⟩

include U in
/-- Before the interior lifetime, the one-wall path realizes the same
row. The possible additional mass in any event is bounded by the
interior lifetime defect. -/
theorem realTimeKernel_compare_interior (t : ℝ≥0) (x : I) {A : Set ℝ} (hA : MeasurableSet A) :
    (U.kernel R (x,t)).real A ≤ (κ t x.val).real A ∧
    (κ t x.val).real A ≤ (U.kernel R (x,t)).real A + (1-(U.kernel R (x,t)).real univ) := by
  let μ := κ t x.val
  let η := U.kernel R (x,t)
  have hOrd : η ≤ μ := by
    change U.kernel R (x,t) ≤ F.realStartKernel hNull R D L hb hρ hNoise (x.val,t)
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ (Or.inr x.property)]
    exact F.interior_kernel_le_law U R D t x
  let _ : IsFiniteMeasure μ := ⟨(F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise
    (x.val,t)).trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure η := ⟨(U.kernel_mass_le_one R (x,t)).trans_lt ENNReal.one_lt_top⟩
  have hMono (V : Set ℝ) : η.real V ≤ μ.real V :=
    ENNReal.toReal_mono (measure_ne_top μ V) (hOrd V)
  have hμ : μ.real univ ≤ 1 := by
    change (F.realStartKernel hNull R D L hb hρ hNoise (x.val,t)).real univ ≤ 1
    simpa only [measureReal_def,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x.val,t))
  refine ⟨hMono A,?_⟩
  linarith only [measureReal_add_measureReal_compl (μ := μ) hA,
    measureReal_add_measureReal_compl (μ := η) hA, hMono Aᶜ,hμ]

include U in
theorem realTimeKernel_displacement_tail_le_pow {α β ε : ℝ} (hαβ : α ≤ β)
    (hJ : Icc α β ⊆ I) (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ x : I, x.val ∈ Icc α β →
      ∀ (n : ℕ) (t : ℝ≥0),
        (κ t x.val).real {y | ε ≤ |y-x.val|} ≤ C n*(t:ℝ)^n := by
  obtain ⟨A,hA,hTail⟩ := U.kernel_displacement_tail_le_pow R hαβ hJ hε
  obtain ⟨D₀,hD₀,hDefect⟩ := U.kernel_mass_defect_le_pow R hαβ hJ
  refine ⟨fun n => A n+D₀ n,fun n => add_nonneg (hA n) (hD₀ n),fun x hx n t => ?_⟩
  have hSet : MeasurableSet {y : ℝ | ε ≤ |y-x.val|} := measurableSet_le measurable_const (by fun_prop)
  exact (F.realTimeKernel_compare_interior U R D hNull L hb hρ hNoise t x hSet).2.trans
    ((add_le_add (hTail x hx n t) (hDefect x hx n t)).trans_eq (by ring))

include G hc hk q₀ huv hEnd in
/-- Globally extend the actual Lebesgue density by zero outside the open
interval. Its measure exactly equals the positive-time continued row. -/
theorem indicator_averagedDensity_realTimeKernel_properties {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ State) :
    let d := I.indicator (p t u v x)
    Measurable d ∧ (∀ y, 0 ≤ d y) ∧ Integrable d volume ∧
      κ t x = volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
  classical
  let d := I.indicator (p t u v x)
  have hPC := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  have hP : ContinuousOn (p t u v x) I := by
    let g (y : ℝ) := ((t : ℝ),x,y)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using
      hPC.comp hg.continuousOn (fun y hy => ⟨NNReal.coe_pos.mpr ht,hx,hy⟩)
  have hdM : Measurable d :=
    hP.measurable_piecewise (fun _ _ => continuousWithinAt_const) R.isOpen.measurableSet
  have hd₀ (y : ℝ) : 0 ≤ d y := indicator_nonneg (fun z hz =>
    F.averagedDensity_nonneg_insertWall G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht hx hz) y
  have hEq : κ t x = volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
    rw [F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx, ← withDensity_indicator R.isOpen.measurableSet]
    congr 1
    funext y
    by_cases hy : y ∈ I <;> simp [d,hy]
  have hInt : Integrable d volume := by
    refine ⟨hdM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hd₀)).mpr ?_⟩
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hEq]
    exact measure_lt_top _ _
  exact ⟨hdM,hd₀,hInt,hEq⟩

include G hc hk q₀ huv hEnd in
private theorem exists_compact_chart_riesz_norms (j : ℕ)
    (q : ℝ≥0 → ℝ → H)
    (hq : ∀ {t : ℝ≥0}, 0 < t → ∀ x ∈ State, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : ν A ≠ ∞), inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        ((κ t x).real A : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      let J := Icc (W.lower j) (W.upper j)
      (∀ x ∈ J, ‖q t x‖ ≤ C/(t:ℝ)) ∧
      ∀ x ∈ J, ∀ y ∈ J, ‖q t x-q t y‖ ≤ (C/(t:ℝ))*‖x-y‖ := by
  obtain ⟨A,D₀,hA,hD,hTest⟩ := F.exists_realTimeKernel_compactTest_L2_bounds
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd j
  refine ⟨4*(A+D₀),by positivity,fun t ht ht₁ => ?_⟩
  let J := Icc (W.lower j) (W.upper j)
  let M := A+D₀/(t:ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBound : CompactNonnegativeL2Bounds ν (κ t) I J M := by
    constructor
    intro K hK hKI f g hg hG₀ B₀ hG hSupp hfg
    obtain ⟨hValue,hInc⟩ := hTest t ht f K hK hKI g hg hG₀ B₀
      (fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hG y)) hSupp hfg
    exact ⟨hValue,fun x hx y hy => hInc y hy x hx⟩
  have hFinite (x : ℝ) (_ : x ∈ J) : IsFiniteMeasure (κ t x) := inferInstance
  have hAC (x : ℝ) (hx : x ∈ J) : κ t x ≪ ν :=
    F.realTimeKernel_absolutelyContinuous_speed_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht (W.chart_subset_state j hx)
  let hν := scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R
  let e := restrictedKernelL2Evaluation E hν hFinite hAC hM hBound
  let dual := InnerProductSpace.toDual ℂ H
  have hEval (x : J) : dual (q t x.val) = e x := by
    ext f
    change (InnerProductSpace.toDual ℂ H (q t x.val)) f = e x f
    rw [InnerProductSpace.toDual_apply_apply,restrictedKernelL2Evaluation_apply]
    exact (rieszEvaluation_integral (hAC x.val x.property) (q t x.val) f
      (hq ht x.val (W.chart_subset_state j x.property))).2
  have hRate : 4*M ≤ 4*(A+D₀)/(t:ℝ) := by
    apply (le_div_iff₀ (NNReal.coe_pos.mpr ht)).mpr
    have hAt : A * (t:ℝ) ≤ A := mul_le_of_le_one_right hA (by exact_mod_cast ht₁)
    dsimp [M]
    field_simp [ne_of_gt (NNReal.coe_pos.mpr ht)]
    nlinarith only [hAt,NNReal.coe_pos.mpr ht]
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
  · calc
      ‖q t x‖ = ‖dual (q t x)‖ := (dual.norm_map (q t x)).symm
      _ = ‖e ⟨x,hx⟩‖ := by rw [hEval ⟨x,hx⟩]
      _ ≤ 4*M := restrictedKernelL2Evaluation_norm_le E hν hFinite hAC hM hBound ⟨x,hx⟩
      _ ≤ _ := hRate
  · calc
      ‖q t x-q t y‖ = ‖dual (q t x)-dual (q t y)‖ := by rw [← map_sub,dual.norm_map]
      _ = ‖e ⟨x,hx⟩-e ⟨y,hy⟩‖ := by rw [hEval ⟨x,hx⟩,hEval ⟨y,hy⟩]
      _ ≤ (4*M)*‖x-y‖ :=
        restrictedKernelL2Evaluation_sub_norm_le E hν hFinite hAC hM hBound ⟨y,hy⟩ ⟨x,hx⟩
      _ ≤ _ := mul_le_mul_of_nonneg_right hRate (norm_nonneg _)

include D R in
private theorem exists_chart_containing_Icc {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I) :
    ∃ j, Icc l r ⊆ Icc (W.lower j) (W.upper j) := by
  have hl := hJ (left_mem_Icc.mpr hlr)
  have hr := hJ (right_mem_Icc.mpr hlr)
  have hL := W.strict_side_of_mem R.ordConnected D.endpoint_outside hl
  have hR := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  cases isLower
  · obtain ⟨j,hj⟩ := W.covers l hl
    exact ⟨j,Icc_subset_Icc hj.le hR.le⟩
  · obtain ⟨j,hj⟩ := W.covers r hr
    exact ⟨j,Icc_subset_Icc hL.le hj.le⟩

include G hc hk q₀ huv hEnd in
/-- The genuine continued A row has uniform compact interior value and
terminal Lipschitz estimates with inverse-square time growth. -/
theorem averagedDensity_local_small_time_value_and_increment
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      let M := C/(t:ℝ)^2
      (∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖p t u v x y‖ ≤ M) ∧
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ∀ z ∈ Icc l r,
        ‖p t u v x z-p t u v x y‖ ≤ M*‖z-y‖ := by
  obtain ⟨j,hj⟩ := exists_chart_containing_Icc (W := W) R D hlr hJ
  obtain ⟨q,hq,hQcon⟩ := F.exists_realTimeKernel_rieszRows G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  obtain ⟨A,hA,hRow⟩ := F.exists_compact_chart_riesz_norms G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd j q hq
  let s' (z : ℝ) := -((deriv a z-b z)/a z)*speed z
  have ha' := R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hs' : ContinuousOn s' I :=
    (((ha'.sub R.drift).div R.diffusion.continuousOn (fun z hz => (R.positive z hz).ne')).neg).mul
      (R.speedDensity_continuousOn hc hk)
  obtain ⟨D₁,hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn ((R.speedDensity_continuousOn hc hk).mono hJ)
  obtain ⟨D₂,hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs'.mono hJ)
  let C := max D₁ 0
  let D₀ := max D₂ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hSp (z : ℝ) (hz : z ∈ Icc l r) : ‖speed z‖ ≤ C :=
    (hD₁ z hz).trans (le_max_left _ _)
  have hSpI (z w : ℝ) (hz : z ∈ Icc l r) (hw : w ∈ Icc l r) :
      ‖speed z-speed w‖ ≤ D₀*‖z-w‖ :=
    (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (R.hasDerivAt_speedDensity hc (hJ hy) hk).differentiableAt)
      (fun y hy => by
        rw [(R.hasDerivAt_speedDensity hc (hJ hy) hk).deriv]
        exact (hD₂ y hy).trans (le_max_left _ _)) hw hz
  refine ⟨(C+D₀)*(2*A)^2,by positivity,fun t ht ht₁ => ?_⟩
  let s := t/2
  let K := 2*A/(t:ℝ)
  have hs : 0 < s := div_pos ht (by norm_num)
  have hs₁ : s ≤ 1 := (div_le_self t.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) :
    (s : ℝ) ≤ (t : ℝ)).trans (by exact_mod_cast ht₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKs : A/(s:ℝ) = K := by dsimp [K,s]; ring
  have hQ (x : ℝ) (hx : x ∈ Icc l r) : ‖q s x‖ ≤ K :=
    hKs ▸ (hRow s hs hs₁).1 x (hj hx)
  have hQL (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
      ‖q s x-q s y‖ ≤ K*‖x-y‖ :=
    hKs ▸ (hRow s hs hs₁).2 x (hj hx) y (hj hy)
  have hInner (p₁ p₂ : H) : ‖(inner ℂ p₁ p₂).re‖ ≤ ‖p₁‖*‖p₂‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hF (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
      p t u v x y = speed y*(inner ℂ (q s x) (q s y)).re :=
    F.averagedDensity_eq_halfTimeRiesz G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd q hq hQcon ht (Or.inr (hJ hx)) (hJ hy)
  have hM : (C+D₀)*K^2 = (C+D₀)*(2*A)^2/(t:ℝ)^2 := by dsimp [K]; ring
  refine ⟨fun x hx y hy => ?_,fun x hx y hy z hz => ?_⟩
  · rw [hF x y hx hy,norm_mul,← hM]
    have hI := (hInner (q s x) (q s y)).trans (mul_le_mul (hQ x hx) (hQ y hy) (norm_nonneg _) hK)
    exact (mul_le_mul ((hSp y hy).trans (le_add_of_nonneg_right hD₀)) hI (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · let f (y : ℝ) := (inner ℂ (q s x) (q s y)).re
    have hV : ‖f z‖ ≤ K*K := (hInner (q s x) (q s z)).trans
      (mul_le_mul (hQ x hx) (hQ z hz) (norm_nonneg _) hK)
    have hI : ‖f z-f y‖ ≤ K*(K*‖z-y‖) := by
      rw [show f z-f y = (inner ℂ (q s x) (q s z-q s y)).re by
        simp only [f,inner_sub_right,Complex.sub_re]]
      exact (hInner (q s x) (q s z-q s y)).trans
        (mul_le_mul (hQ x hx) (hQL z y hz hy) (norm_nonneg _) hK)
    rw [hF x z hx hz,hF x y hx hy,← hM]
    change ‖speed z*f z-speed y*f y‖ ≤ _
    rw [show speed z*f z-speed y*f y =
      (speed z-speed y)*f z + speed y*(f z-f y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (D₀*‖z-y‖)*(K*K) + C*(K*(K*‖z-y‖)) :=
        add_le_add (mul_le_mul (hSpI z y hz hy) hV (norm_nonneg _) (by positivity))
          (mul_le_mul (hSp y hy) hI (norm_nonneg _) hC)
      _ = _ := by ring

include U G hc hk q₀ huv hEnd in
/-- The actual reflected A row has the inverse-square compact bound and
decays to every polynomial order off the diagonal. -/
theorem actualOneWallBlockA_local_separated_small_time_bounds
    {l α β r ε : ℝ} (hl : l < α) (hαβ : α ≤ β) (hr : β < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc α β → y.val ∈ Icc α β →
        |p t u v x.val y.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |y.val-x.val| → ∀ n, |p t u v x.val y.val| ≤ C n*(t:ℝ)^n) := by
  have hKsub : Icc α β ⊆ Icc l r := Icc_subset_Icc hl.le hr.le
  have hK : Icc α β ⊆ I := hKsub.trans hJ
  obtain ⟨M,hM,hLocal⟩ := F.averagedDensity_local_small_time_value_and_increment
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd (hl.trans_le (hαβ.trans hr.le)).le hJ
  let η := min (ε/2) ((r-β)/2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hr))
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hηr : β+η ≤ r := by
    have h := min_le_right (ε/2) ((r-β)/2)
    change η ≤ _ at h
    linarith
  obtain ⟨A,hA,hTail⟩ := F.realTimeKernel_displacement_tail_le_pow U R D hNull
    L hb hρ hNoise hαβ hK (half_pos hε)
  let X := {x : I // x.val ∈ Icc α β}
  let coord (x : X) := x.val.val
  let d (t : ℝ≥0) (x : X) := I.indicator (p t u v (coord x))
  have hProp (t : ℝ≥0) (ht : 0 < t) (x : X) :=
    F.indicator_averagedDensity_realTimeKernel_properties G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht (show coord x ∈ State from Or.inr x.val.property)
  have hLip (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (x : X)
      (y : ℝ) (hy : y ∈ Icc l r) (z : ℝ) (hz : z ∈ Icc l r) :
      |d t x z-d t x y| ≤ (M/(t:ℝ)^2)*|z-y| := by
    simpa only [d,indicator_of_mem (hJ hy),indicator_of_mem (hJ hz),Real.norm_eq_abs] using
      (hLocal t ht ht₁).2 (coord x) (hKsub x.property) y hy z hz
  have hD (n : ℕ) (t : ℝ≥0) (ht : 0 < t) (_ : t ≤ 1) (x : X) :
      (∫ y in {y : ℝ | ε/2 ≤ |y-coord x|}, d t x y) ≤ A n*(t:ℝ)^n := by
    let J := {y : ℝ | ε/2 ≤ |y-coord x|}
    have hJm : MeasurableSet J := measurableSet_le measurable_const (by fun_prop)
    have hPr := hProp t ht x
    have hN : ∀ᵐ y ∂volume.restrict J, 0 ≤ d t x y := ae_of_all _ hPr.2.1
    have hI : IntegrableOn (d t x) J volume := hPr.2.2.1.integrableOn
    have hEq : (κ t (coord x)).real J = ∫ y in J, d t x y := by
      rw [measureReal_def,hPr.2.2.2,withDensity_apply _ hJm,
        ← ofReal_integral_eq_lintegral_ofReal hI hN,ENNReal.toReal_ofReal (integral_nonneg_of_ae hN)]
    rw [← hEq]
    exact hTail x.val x.property n t
  obtain ⟨C,hC,hSmall⟩ := separated_density_le_pow_of_mass coord d (ε := ε/2)
    hl.le hηr hη hηε hM 2 A hA (fun t ht x => (hProp t ht x).2.2.1)
    (fun t ht x => (hProp t ht x).2.1) hLip hD
  refine ⟨M,hM,C,hC,fun t ht ht₁ x y hx hy => ⟨?_,?_⟩⟩
  · simpa only [Real.norm_eq_abs] using (hLocal t ht ht₁).1 x.val (hKsub hx) y.val (hKsub hy)
  · intro hSep n
    have h := hSmall n t ht ht₁ ⟨x,hx⟩ y.val hy (by
      change 2*(ε/2) ≤ |y.val-x.val|
      linarith only [hSep])
    rw [show d t ⟨x,hx⟩ y.val = p t u v x.val y.val from indicator_of_mem y.property _] at h
    rw [abs_of_nonneg (F.averagedDensity_nonneg_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht (Or.inr x.property) y.property)]
    exact h

include U in
/-- Actual continued rows concentrate near their initial state, jointly
when time tends to zero and interior starts move to the fixed start. -/
theorem realTimeKernel_real_ball_tendsto_one_of_tendsto
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hξ : Tendsto ξ S (𝓝 x)) (hτ : Tendsto τ S (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (κ (τ t) (ξ t).val).real (Metric.ball x.val δ)) S (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lifetime_kernel_real_ball_tendsto_one_of_tendsto U R hξ hτ hδ) tendsto_const_nhds
  · exact Eventually.of_forall fun t => (F.realTimeKernel_compare_interior U R D hNull L hb hρ hNoise
      (τ t) (ξ t) measurableSet_ball).1
  · refine Eventually.of_forall fun t => ?_
    have hMass := (measure_mono (subset_univ (Metric.ball x.val δ))).trans
      (F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise ((ξ t).val,τ t))
    exact ENNReal.toReal_mono ENNReal.one_ne_top hMass

include U G hc hk q₀ huv hEnd in
/-- The actual continued A rows and killed D rows have a diagonal product
approximate identity on any measurable interior neighbourhood of the
ranked initial point. -/
theorem tendsto_actualOneWallBlock_rank_diagonal_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) S (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) S (𝓝 (y j)))
    (J : Set (Fin m → ℝ)) (hJ : MeasurableSet J)
    (hJz : J ∈ 𝓝 (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (hJI : J ⊆ univ.pi (fun _ : Fin m => I))
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f)
    (hfz : ContinuousAt f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    {C : ℝ} (hC : 0 ≤ C) (hb₀ : ∀ v, |f v| ≤ C) :
    Tendsto (fun t => ∫ w in J, f w *
      ((∏ i, p (τ t) u v (ξ t i).val (w (rnk.symm (.inl i)))) *
        (∏ j, phat (τ t) (η t j).val (w (rnk.symm (.inr j))))) ∂
        Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) S
      (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let z := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let μ (t : T) (i : Fin m) : Measure ℝ :=
    Sum.elim (fun j => κ (τ t) (ξ t j).val) (fun j => G.kernel R.dual (η t j,τ t)) (rnk i)
  let d (t : T) (i : Fin m) : ℝ → ℝ := Sum.elim
    (fun j => I.indicator (p (τ t) u v (ξ t j).val)) (fun j => phat (τ t) (η t j).val) (rnk i)
  have hMass (t : T) (i : Fin m) : μ t i univ ≤ 1 := by
    rcases h : rnk i with j|j
    · simp only [μ,h,Sum.elim_inl]
      exact F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise ((ξ t j).val,τ t)
    · simpa only [μ,h,Sum.elim_inr] using G.kernel_mass_le_one R.dual (η t j,τ t)
  have hBall (i : Fin m) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t => (μ t i).real (Metric.ball (z i) δ)) S (𝓝 1) := by
    rcases h : rnk i with j|j
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inl] using
        F.realTimeKernel_real_ball_tendsto_one_of_tendsto U R D hNull L hb hρ hNoise (hξ j) hτ hδ
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inr] using
        lifetime_kernel_real_ball_tendsto_one_of_tendsto G R.dual (hη j) hτ hδ
  have hProp (t : T) (ht : 0 < τ t) (i : Fin m) :
      Measurable (d t i) ∧ (∀ w, 0 ≤ d t i w) ∧
        μ t i = volume.withDensity (fun w => ENNReal.ofReal (d t i w)) := by
    rcases h : rnk i with j|j
    · have hP := F.indicator_averagedDensity_realTimeKernel_properties G R D hNull hc hk
        L hb hρ hNoise q₀ u v huv hEnd ht (Or.inr (ξ t j).property)
      simpa only [μ,d,h,Sum.elim_inl] using And.intro hP.1 ⟨hP.2.1,hP.2.2.2⟩
    · have hM := (actualLifetimeRegularDensity_measurable G R.dual hNull hc hkhat).comp
        (measurable_const.prodMk measurable_id :
          Measurable (fun w : ℝ => ((η t j,⟨τ t,ht⟩),w)))
      have hP := actualLifetimeRegularDensity_properties G R.dual hNull hc hkhat ht
      simpa only [μ,d,h,Sum.elim_inr,Function.comp_def] using
        And.intro hM ⟨hP.2.1 (η t j), (hP.1 (η t j)).2⟩
  have hLimit := tendsto_diagonal_density_integral_of_subprobability μ d z hMass hBall
    (hPos.mono fun t ht i => (hProp t ht i).2.2)
    (hPos.mono fun t ht i => (hProp t ht i).1) (hPos.mono fun t ht i => (hProp t ht i).2.1)
    J hJ hJz f hf hfz hC hb₀
  apply hLimit.congr'
  apply Eventually.of_forall
  intro t
  apply setIntegral_congr_fun hJ
  intro w hw
  have hProd : (∏ i, d t i (w i)) =
      (∏ i, p (τ t) u v (ξ t i).val (w (rnk.symm (.inl i)))) *
        (∏ j, phat (τ t) (η t j).val (w (rnk.symm (.inr j)))) := by
    calc
      _ = ∏ i : Fin nx ⊕ Fin ny, Sum.elim (fun j => I.indicator (p (τ t) u v (ξ t j).val))
          (fun j => phat (τ t) (η t j).val) i (w (rnk.symm i)) :=
        Fintype.prod_equiv rnk _ _ (fun i => by simp [d])
      _ = _ := by
        rw [Fintype.prod_sum_type]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        exact indicator_of_mem (mem_univ_pi.mp (hJI hw) _) _
  exact congrArg (fun r => f w*r) hProd

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
