import VandermondeZeroDynamicsPrimitiveConsumer
import VandermondeOccupationStoppedDynkinConsumer

open Filter Function MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- The literal centered deterministic-time shift of the compact stopped
Dynkin test. The integral vanishes if the physical clock has already stopped. -/
def vandermondeShiftedChartDynkinTest {Ω : Type*} {N : ℕ}
    (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ) (f : (Fin N → ℝ) → ℝ)
    (l u : ℝ) (T s : ℝ≥0) (m : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let τ := vandermondeChartClock X l u T
  let η := vandermondeStrictOccupationClock X τ T s m
  f (X (min (s+t) (η ω)) ω) - f (X (min s (η ω)) ω) -
    ∫ r in Ioc (s : ℝ) (min (s+t) (η ω) : ℝ≥0), realRepulsiveGenerator C f (X r.toNNReal ω)

/-- On an elapsed window, keep the state rate through the clock and set it
to zero at elapsed time zero and after the clock. -/
def vandermondeStoppedRate {Ω E : Type*} (X : ℝ≥0 → Ω → E) (g : E → ℝ)
    (s : ℝ≥0) (η : Ω → ℝ≥0) (r : ℝ≥0) (ω : Ω) : ℝ :=
  if 0 < r ∧ r ≤ η ω - s then g (X (s+r) ω) else 0

theorem vandermondeStoppedRate_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} (hX : Measurable (uncurry X)) {g : E → ℝ} (hg : Measurable g)
    (s : ℝ≥0) {η : Ω → ℝ≥0} (hη : Measurable η) :
    Measurable (uncurry (vandermondeStoppedRate X g s η)) := by
  have he : Measurable (fun z : ℝ≥0 × Ω => (s+z.1,z.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  let A : Set (ℝ≥0 × Ω) := {z | 0 < z.1 ∧ z.1 ≤ η z.2 - s}
  have hSub : Measurable (fun z : ℝ≥0 × Ω => η z.2 - s) :=
    (hη.comp measurable_snd).sub measurable_const
  have hA : MeasurableSet A :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst.coe_nnreal_real).inter
      (measurableSet_le measurable_fst.coe_nnreal_real hSub.coe_nnreal_real) |>.congr
      (by ext z; simp only [A,mem_inter_iff,mem_ofPred_eq,NNReal.coe_le_coe,← NNReal.coe_zero,NNReal.coe_lt_coe])
  have he' : uncurry (vandermondeStoppedRate X g s η) =
      A.indicator (fun z => g (X (s+z.1) z.2)) := by
    funext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      change vandermondeStoppedRate X g s η z.1 z.2 = _
      exact ite_eq_left hz
    · rw [indicator_of_notMem hz]
      change vandermondeStoppedRate X g s η z.1 z.2 = _
      exact ite_eq_right hz
  rw [he']
  exact (hg.comp (hX.comp he)).indicator hA

theorem vandermondeStoppedRate_isStronglyProgressive
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) {g : E → ℝ} (hg : Measurable g)
    (s : ℝ≥0) {η : Ω → ℝ≥0} (hη : IsStoppingTime F (fun ω => (η ω : WithTop ℝ≥0))) :
    IsStronglyProgressive (shiftedFiltration F s) (vandermondeStoppedRate X g s η) := by
  let G := shiftedFiltration F s
  let ξ (ω : Ω) := η ω - s
  have hξ : IsStoppingTime G (fun ω => (ξ ω : WithTop ℝ≥0)) :=
    vandermonde_finite_clock_sub_isStoppingTime hη s
  have hA : StronglyAdapted G (fun r ω => X (s+r) ω) := fun r => hXa _
  have hC (ω : Ω) : Continuous (fun r => X (s+r) ω) := (hXc ω).comp (continuous_const.add continuous_id)
  have hProg := vandermondeState_isStronglyProgressive hA hC hg
  intro t
  let m := G t
  let clip (ω : Ω) := min (ξ ω) t
  have hClip : Measurable[m] clip := by
    have hm := (hξ.min_const t).measurable_of_le (fun ω => min_le_right _ _) |>.untopD 0
    simpa only [clip,← WithTop.coe_min,WithTop.untopD_coe] using hm
  have hProj : @Measurable (Iic t × Ω) ℝ≥0 (Subtype.instMeasurableSpace.prod m) _
      (fun z => (z.1 : ℝ≥0)) := measurable_subtype_coe.comp (@measurable_fst (Iic t) Ω _ m)
  have hClip' : @Measurable (Iic t × Ω) ℝ≥0 (Subtype.instMeasurableSpace.prod m) _
      (fun z => clip z.2) := hClip.comp (@measurable_snd (Iic t) Ω _ m)
  let A : Set (Iic t × Ω) := {z | (0 : ℝ≥0) < z.1.val ∧ z.1.val ≤ clip z.2}
  have hA : MeasurableSet[Subtype.instMeasurableSpace.prod m] A := by
    exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) hProj.coe_nnreal_real).inter
      (measurableSet_le hProj.coe_nnreal_real hClip'.coe_nnreal_real) |>.congr
      (by ext z; simp only [A,mem_inter_iff,mem_ofPred_eq,NNReal.coe_le_coe,← NNReal.coe_zero,NNReal.coe_lt_coe])
  have he : (fun z : Iic t × Ω => vandermondeStoppedRate X g s η z.1 z.2) =
      A.indicator (fun z => g (X (s+(z.1 : ℝ≥0)) z.2)) := by
    funext z
    have hz : (z.1 : ℝ≥0) ≤ t := z.1.property
    simp only [vandermondeStoppedRate,indicator,mem_ofPred_eq,A,clip,le_min_iff,and_true,hz,ξ]
  rw [he]
  exact (hProg t).indicator hA

/-- A stopped elapsed-time primitive equals the literal physical interval
integral even on paths whose physical stop came before the deterministic start. -/
theorem vandermondeTimePrimitive_stoppedRate_eq
    {Ω E : Type*} (X : ℝ≥0 → Ω → E) (g : E → ℝ) (s t : ℝ≥0) (η : Ω → ℝ≥0) (ω : Ω) :
    vandermondeTimePrimitive (vandermondeStoppedRate X g s η) t ω =
      ∫ r in Ioc (s : ℝ) (min (s+t) (η ω) : ℝ≥0), g (X r.toNNReal ω) := by
  by_cases hη : η ω ≤ s
  · have hR : ∀ r : ℝ≥0, vandermondeStoppedRate X g s η r ω = 0 := by
      intro r
      simp only [vandermondeStoppedRate,tsub_eq_zero_of_le hη]
      split_ifs with hr
      · exact (not_lt_of_ge hr.2 hr.1).elim
      · rfl
    rw [vandermondeTimePrimitive]
    simp only [hR,intervalIntegral.integral_zero]
    have he : Ioc (s : ℝ) ((min (s+t) (η ω) : ℝ≥0) : ℝ) = ∅ :=
      Ioc_eq_empty (not_lt_of_ge (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans hη)))
    rw [he,setIntegral_empty]
  let ξ := η ω-s
  let f (r : ℝ) := g (X r.toNNReal ω)
  have he : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ),
      vandermondeStoppedRate X g s η r.toNNReal ω =
        (Ioc (0 : ℝ) (ξ : ℝ)).indicator (fun v => f ((s : ℝ)+v)) r := by
    intro r hr
    have hNonneg : 0 ≤ (s : ℝ) + r := add_nonneg s.coe_nonneg hr.1.le
    have hTime : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ hNonneg,NNReal.coe_add,Real.coe_toNNReal _ hr.1.le]
    have hcut : 0 < r.toNNReal ∧ r.toNNReal ≤ ξ ↔ r ∈ Ioc (0 : ℝ) (ξ : ℝ) := by
      rw [Real.toNNReal_pos,← NNReal.coe_le_coe,Real.coe_toNNReal _ hr.1.le]
      rfl
    have hCut' : 0 < r.toNNReal ∧ r.toNNReal ≤ η ω - s ↔ r ∈ Ioc (0 : ℝ) (ξ : ℝ) := hcut
    simp only [vandermondeStoppedRate,hCut',indicator,f,hTime]
  have hInter : Ioc (0 : ℝ) (ξ : ℝ) ∩ Ioc 0 (t : ℝ) = Ioc 0 ((min t ξ : ℝ≥0) : ℝ) := by
    ext r
    change ((0 < r ∧ r ≤ (ξ : ℝ)) ∧ (0 < r ∧ r ≤ (t : ℝ))) ↔ _
    simp only [mem_Ioc,NNReal.coe_min,le_min_iff]
    tauto
  have hAdd : s + min t ξ = min (s+t) (η ω) := by
    rw [add_min,show s + ξ = η ω from add_tsub_cancel_of_le (le_of_not_ge hη)]
  calc
    _ = ∫ r in Ioc 0 (t : ℝ), vandermondeStoppedRate X g s η r.toNNReal ω :=
      intervalIntegral.integral_of_le t.coe_nonneg
    _ = ∫ r in Ioc 0 (t : ℝ), (Ioc 0 (ξ : ℝ)).indicator (fun v => f ((s : ℝ)+v)) r :=
      setIntegral_congr_fun measurableSet_Ioc he
    _ = ∫ r in Ioc 0 ((min t ξ : ℝ≥0) : ℝ), f ((s : ℝ)+r) := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,hInter]
    _ = ∫ r in (0 : ℝ)..((min t ξ : ℝ≥0) : ℝ), f ((s : ℝ)+r) :=
      (intervalIntegral.integral_of_le (min t ξ).coe_nonneg).symm
    _ = ∫ r in (s : ℝ)..((min (s+t) (η ω) : ℝ≥0) : ℝ), f r := by
      rw [intervalIntegral.integral_comp_add_left,add_zero,← NNReal.coe_add,hAdd]
    _ = _ := intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr
      (le_min (le_add_of_nonneg_right bot_le) (le_of_not_ge hη)))

#print axioms vandermondeStoppedRate_isStronglyProgressive
#print axioms vandermondeTimePrimitive_stoppedRate_eq

end ExactSolIPS
