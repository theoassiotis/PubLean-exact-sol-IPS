module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgePolynomialParameters
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarPrimitiveSmallTime

/-! The literal positive entries of both edge determinants are actual
polynomial actions, with continuity jointly in time, start, and terminal. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Terminal payoff at positive primitive order, with the minus sign in
the left-edge upper integral included. -/
def edgePositiveScalarPayoff (upper : Bool) (I : Set ℝ) (d : ℕ) (y z : ℝ) : ℝ :=
  if upper then (I ∩ Ici y).indicator (fun z => -((y-z)^d/(d.factorial:ℝ))) z
  else (I ∩ Iic y).indicator (fun z => (y-z)^d/(d.factorial:ℝ)) z

theorem measurable_edgePositiveScalarPayoff (upper : Bool) {I : Set ℝ}
    (hI : MeasurableSet I) (d : ℕ) (y : ℝ) :
    Measurable (edgePositiveScalarPayoff upper I d y) := by
  cases upper
  · exact (show Continuous fun z : ℝ => (y-z)^d/(d.factorial:ℝ) by fun_prop).measurable.indicator
      (hI.inter measurableSet_Iic)
  · exact (show Continuous fun z : ℝ => -((y-z)^d/(d.factorial:ℝ)) by fun_prop).measurable.indicator
      (hI.inter measurableSet_Ici)

theorem norm_edgePositiveScalarPayoff_le (upper : Bool) (I : Set ℝ) (d : ℕ)
    {M y : ℝ} (hM : 0 ≤ M) (hy : |y| ≤ M) (z : ℝ) :
    ‖edgePositiveScalarPayoff upper I d y z‖ ≤ (M+1)^d * edgeEvenMomentTest d z := by
  have hFac : 1 ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hPow : ‖(y-z)^d/(d.factorial:ℝ)‖ ≤ |y-z|^d := by
    rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg d.factorial)]
    exact div_le_self (by positivity) hFac
  have h := hPow.trans (edge_abs_sub_pow_bound d hM hy z)
  cases upper
  · by_cases hz : z ∈ I ∩ Iic y
    · simpa only [edgePositiveScalarPayoff,Bool.false_eq_true,ite_false,indicator_of_mem hz] using h
    · simp only [edgePositiveScalarPayoff,Bool.false_eq_true,ite_false,indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (by positivity) (edgeEvenMomentTest_nonneg d z)
  · by_cases hz : z ∈ I ∩ Ici y
    · simpa only [edgePositiveScalarPayoff,ite_true,indicator_of_mem hz,norm_neg] using h
    · simp only [edgePositiveScalarPayoff,ite_true,indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (by positivity) (edgeEvenMomentTest_nonneg d z)

theorem continuousAt_edgePositiveScalarPayoff_parameter (upper : Bool) (I : Set ℝ) (d : ℕ)
    (y z : ℝ) (hzy : z ≠ y) :
    ContinuousAt (fun u => edgePositiveScalarPayoff upper I d u z) y := by
  by_cases hz : z ∈ I
  · rcases lt_or_gt_of_ne hzy with h | h
    · have hEv := Ioi_mem_nhds h
      cases upper
      · apply (show ContinuousAt (fun u : ℝ => (u-z)^d/(d.factorial:ℝ)) y by fun_prop).congr
        filter_upwards [hEv] with u hu
        simp only [edgePositiveScalarPayoff,Bool.false_eq_true,ite_false,indicator_of_mem
          (show z ∈ I ∩ Iic u from ⟨hz,hu.le⟩)]
      · apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [hEv] with u hu
        simp only [edgePositiveScalarPayoff,ite_true,indicator_of_notMem
          (show z ∉ I ∩ Ici u from fun hu' => hu.not_ge hu'.2)]
    · have hEv := Iio_mem_nhds h
      cases upper
      · apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [hEv] with u hu
        simp only [edgePositiveScalarPayoff,Bool.false_eq_true,ite_false,indicator_of_notMem
          (show z ∉ I ∩ Iic u from fun hu' => hu.not_ge hu'.2)]
      · apply (show ContinuousAt (fun u : ℝ => -((u-z)^d/(d.factorial:ℝ))) y by fun_prop).congr
        filter_upwards [hEv] with u hu
        simp only [edgePositiveScalarPayoff,ite_true,indicator_of_mem
          (show z ∈ I ∩ Ici u from ⟨hz,hu.le⟩)]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    exact Eventually.of_forall fun u => by
      have hL : z ∉ I ∩ Iic u := fun h => hz h.1
      have hU : z ∉ I ∩ Ici u := fun h => hz h.1
      cases upper <;> simp [edgePositiveScalarPayoff,hL,hU]

/-- Select the printed lower or upper entry, keeping the integer
convention of the determinants. -/
def edgeScalarEntryBySide (upper : Bool) (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ) :
    ℤ → ℝ → ℝ → ℝ → ℝ :=
  if upper then edgeUpperScalarEntry I p else edgeLowerScalarEntry I p

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => (fun t x y : ℝ => actualLifetimeRegularDensity F R hNull hc hk (Real.toNNReal t) x y)

theorem actualEdgePositiveScalarEntry_eq_action (upper : Bool) (d : ℕ)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ I) (y : ℝ) :
    edgeScalarEntryBySide upper I p ((d:ℤ)+1) t x y =
      F.edgeScalarAction R (edgePositiveScalarPayoff upper I d y) t x := by
  have hP := actualLifetimeRegularDensity_properties F R hNull hc hk (Real.toNNReal_pos.mpr ht)
  have hμ := (F.realStartKernel_apply_of_mem R (x,t.toNNReal) hx).trans (hP.1 ⟨x,hx⟩).2
  have hp := hP.2.1 ⟨x,hx⟩
  let q : I × {r : ℝ≥0 // 0 < r} := (⟨x,hx⟩,⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩)
  have hm : Measurable (p t x) :=
    (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
      ((measurable_const (a := q)).prodMk measurable_id)
  cases upper
  · change edgeLowerScalarEntry I p ((d:ℤ)+1) t x y = _
    rw [edgeLowerScalarEntry_eq_kernel_integral R.isOpen.measurableSet p hm hp hμ]
    exact (integral_indicator (R.isOpen.measurableSet.inter measurableSet_Iic)).symm
  · change edgeUpperScalarEntry I p ((d:ℤ)+1) t x y = _
    rw [edgeUpperScalarEntry_eq_kernel_integral R.isOpen.measurableSet p hm hp hμ]
    change _ = ∫ z, (I ∩ Ici y).indicator (fun z => -((y-z)^d/(d.factorial:ℝ))) z
      ∂F.realTimeKernel R t.toNNReal x
    rw [integral_indicator (R.isOpen.measurableSet.inter measurableSet_Ici),integral_neg]
    rfl

theorem continuousOn_actualEdgePositiveScalarEntry
    {A B₀ : ℝ} (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (ha : ∀ z ∈ I, a z ≤ A*(1+z^2)) (hb : ∀ z ∈ I, |b z| ≤ B₀*(1+|z|))
    (upper : Bool) (d : ℕ) :
    ContinuousOn (fun u : (ℝ × ℝ) × ℝ =>
      edgeScalarEntryBySide upper I p ((d:ℤ)+1) u.1.1 u.1.2 u.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ) := by
  have h := F.continuousOn_edgeScalarAction_param R hNull hc hk hA hB₀ ha hb
    (edgePositiveScalarPayoff upper I d) (measurable_edgePositiveScalarPayoff upper R.isOpen.measurableSet d)
    (continuousAt_edgePositiveScalarPayoff_parameter upper I d) d (by
      intro M hM
      exact ⟨(M+1)^d,by positivity,fun _ hy => norm_edgePositiveScalarPayoff_le upper I d hM hy⟩)
  exact h.congr (fun u hu => actualEdgePositiveScalarEntry_eq_action F R hNull hc hk upper d hu.1.1 hu.1.2 u.2)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
