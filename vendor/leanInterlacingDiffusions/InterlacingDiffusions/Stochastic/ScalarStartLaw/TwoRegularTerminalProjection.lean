module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSign
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointDualTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalCutoffProjection

/-! The saturated reflected CDF and the vanishing absorbed dual traces
provide all endpoint terms in the unequal-size terminal fibre projection. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

include R hNull hb in
/-- The full primal CDF has terminal endpoint values zero and one at
positive times from every projected starting point. -/
theorem reflectedClosedRealCDF_terminal_endpoints {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    Q t x l = 0 ∧ Q t x u = 1 := by
  have hMem : ∀ᵐ y ∂K t x, y ∈ I := by
    rw [F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull Lb hb R ht x]
    exact (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hEq (y : ℝ) : Q t x y = (K t x).real (Iic y) :=
    F.reflectedRealCDF_eq_timeLaw hlu t (projIcc l u hlu.le x) y
  have hLo : (Iic l : Set ℝ) =ᵐ[K t x] ∅ := by
    filter_upwards [hMem] with y hy
    change (y ≤ l) = False
    simp [not_le.mpr hy.1]
  have hHi : (Iic u : Set ℝ) =ᵐ[K t x] univ := by
    filter_upwards [hMem] with y hy
    change (y ≤ u) = True
    simp [hy.2.le]
  constructor
  · rw [hEq,measureReal_def,measure_congr hLo,measure_empty,ENNReal.toReal_zero]
  · rw [hEq,measureReal_def,measure_congr hHi,measure_univ,ENNReal.toReal_one]

include R hNull hb in
theorem reflectedClosedRealCDF_terminal_cutoff_limits {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) {d : ℝ} (Z : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => Q t x (Z.lower n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Q t x (Z.upper n)) atTop (𝓝 1) := by
  have h := F.continuous_reflectedRealCDF_joint hlu hNull Lb hb
  let e (y : ℝ) : Ioi (0 : ℝ≥0) × J × ℝ := (⟨t,ht⟩,projIcc l u hlu.le x,y)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hCont : Continuous (Q t x) := h.comp he
  obtain ⟨hL,hU⟩ := physicalAbsorbingEndpoints_eq hlu
  have hLow := scalarInteriorExhaustion_lower_tendsto Z
  have hHigh := scalarInteriorExhaustion_upper_tendsto Z
  rw [hL] at hLow
  rw [hU] at hHigh
  obtain ⟨hZero,hOne⟩ := F.reflectedClosedRealCDF_terminal_endpoints hlu hNull Lb hb R ht x
  constructor
  · exact hZero ▸ (hCont.continuousAt (x := l)).tendsto.comp (EReal.tendsto_coe.mp hLow)
  · exact hOne ▸ (hCont.continuousAt (x := u)).tendsto.comp (EReal.tendsto_coe.mp hHigh)

include hlu in
/-- Along any interior exhaustion the actual dual row with a fixed
interior terminal vanishes at both absorbing starting endpoints. -/
theorem twoRegular_dualDensity_cutoff_limits {t : ℝ≥0} (ht : 0 < t)
    (y : I) {d : ℝ} (Z : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => phat t (Z.lower n) y.val) atTop (𝓝 0) ∧
      Tendsto (fun n => phat t (Z.upper n) y.val) atTop (𝓝 0) := by
  have hKD : ({y.val} : Set ℝ) ⊆ I := singleton_subset_iff.mpr y.property
  have hLimit (lower : Bool) :
      Tendsto (fun z : I => phat t z.val y.val)
        (scalarEndpointStartFilter I ((if lower then l else u : ℝ) : EReal)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_actualDualCD_abs_lt_compact_at_physical_end
      G hNull hc hkhat hlu lower isCompact_empty (empty_subset I)
      isCompact_singleton hKD t hε] with z hz
    rw [Real.dist_eq,sub_zero]
    exact (hz t ht le_rfl).2 y.val (mem_singleton y.val)
  obtain ⟨hL,hU⟩ := physicalAbsorbingEndpoints_eq hlu
  constructor
  · have hT := hLimit true
    simp only [ite_true, ← hL] at hT
    simpa only [Function.comp_def] using hT.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter Z)
  · have hT := hLimit false
    simp only [Bool.false_eq_true, ite_false, ← hU] at hT
    simpa only [Function.comp_def] using hT.comp (scalarInteriorExhaustion_tendsto_upperStartFilter Z)

/-- Positive-time A columns have the actual reflected CDF primitive. -/
theorem twoRegularTerminal_A_primitiveData (Z : DiffusionTerminalCompactExhaustion I)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    Z.PrimitiveData (p t x) (Q t x) := by
  have hF (z : ℝ) (hz : z ∈ I) :=
    F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull Lb hb R ht x ⟨z,hz⟩
  exact Z.primitiveData_of_continuousOn
    (F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull Lb hb R ht x)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) hF

include G hc in
/-- Positive-time C columns have the normalized starting derivative of
the actual reflected CDF as their primitive. -/
theorem twoRegularTerminal_C_primitiveData (Z : DiffusionTerminalCompactExhaustion I)
    {t : ℝ≥0} (ht : 0 < t) (y : I) :
    Z.PrimitiveData (diffusionTerminalC (p t) mhat y.val)
      (diffusionTerminalPrimitive (Q t) mhat y.val) := by
  have hF (z : ℝ) (hz : z ∈ I) :=
    F.twoRegular_diffusionTerminalPrimitive_hasDerivAt hlu hNull Lb hb R G hc hkhat ht mhat y ⟨z,hz⟩
  have hC := (F.reflectedLebesgueDensity_start_deriv_continuousOn_pair hlu hNull Lb hb R G hc hkhat ht).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨y.property,hz⟩)
  exact Z.primitiveData_of_continuousOn (continuousOn_const.mul hC)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) hF

include hNull G hc in
theorem twoRegularTerminal_C_primitive_cutoff_limits {t : ℝ≥0} (ht : 0 < t)
    (y : I) {d : ℝ} (Z : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => diffusionTerminalPrimitive (Q t) mhat y.val (Z.lower n)) atTop (𝓝 0) ∧
      Tendsto (fun n => diffusionTerminalPrimitive (Q t) mhat y.val (Z.upper n)) atTop (𝓝 0) := by
  have hL (n : ℕ) : Z.lower n ∈ I := Z.inside n
    (left_mem_Icc.mpr ((Z.lower_initial n).trans (Z.upper_initial n)).le)
  have hU (n : ℕ) : Z.upper n ∈ I := Z.inside n
    (right_mem_Icc.mpr ((Z.lower_initial n).trans (Z.upper_initial n)).le)
  obtain ⟨hLow,hHigh⟩ := twoRegular_dualDensity_cutoff_limits hlu hNull G hc ht y Z
  have hl := hLow.div_const (mhat y.val)
  have hu := hHigh.div_const (mhat y.val)
  rw [zero_div] at hl hu
  exact ⟨hl.congr (fun n => (F.twoRegular_diffusionTerminalPrimitive_eq_dual_density hlu hNull G hc hkhat
    ht mhat y ⟨Z.lower n,hL n⟩).symm),
    hu.congr (fun n => (F.twoRegular_diffusionTerminalPrimitive_eq_dual_density hlu hNull G hc hkhat
      ht mhat y ⟨Z.upper n,hU n⟩).symm)⟩

/-- The actual two-wall unequal-size block is integrable on every ordered
interior terminal inverse fibre and projects to the killed-dual determinant. -/
theorem integral_actualTwoRegularUnequalDensity_terminal
    {t : ℝ≥0} (ht : 0 < t) {n : ℕ}
    (x : Fin (n+1) → ℝ) (y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) (hy : ∀ j, y j ∈ I)
    (hStart : unequalInterlaces x y) (hz : Monotone z) (hzI : ∀ j, z j ∈ I) :
    IntegrableOn (fun xp => BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x xp y z)
      (inverseFibre z) (Measure.pi (fun _ : Fin (n+1) => volume.restrict I)) ∧
    (∫ xp in inverseFibre z, BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x xp y z
      ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict I)) = determinantKernel (phat t) y z := by
  let Z := D.terminalCompactExhaustion
  have hPrimal (i : Fin (n+1)) :=
    F.reflectedClosedRealCDF_terminal_cutoff_limits hlu hNull Lb hb R ht (x i) D
  have hDual (i : Fin n) :=
    F.twoRegularTerminal_C_primitive_cutoff_limits hlu hNull G hc ht ⟨y i,hy i⟩ D
  exact integral_diffusionUnequalDensity_terminal_of_compact_cutoffs Z
    (p t) (Q t) (phat t) mhat x y z hz hzI
    (fun i => F.twoRegularTerminal_A_primitiveData hlu hNull Lb hb R Z ht (x i))
    (fun i => F.twoRegularTerminal_C_primitiveData hlu hNull Lb hb R G hc Z ht ⟨y i,hy i⟩)
    (fun i => (hPrimal i).1) (fun i => (hPrimal i).2)
    (fun i => (hDual i).1) (fun i => (hDual i).2)
    (fun i => (scalarScaleDensity_pos a b c one_pos (y i)).ne')
    (fun i j => (F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hkhat ht
      ⟨y i,hy i⟩ ⟨z j,hzI j⟩).deriv)
    (fun i j => twoRegular_dualDensity_source_speed_symmetry hNull G hc ht ⟨z j,hzI j⟩ ⟨y i,hy i⟩)
    (F.actualTwoRegularUnequalDensity_ae_nonneg_on_inverseFibre hlu hNull Lb hb R G hc ht x y z hx hy hzI hStart)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
