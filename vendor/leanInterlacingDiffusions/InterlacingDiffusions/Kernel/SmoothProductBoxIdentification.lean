module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Smooth scalar product tests identify the mass of a closed box
inside a larger box. The comparison may be a locally integrable signed
density, prior to establishing its positivity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace InterlacingDiffusions

/-- A scalar closed interval has smooth bounded approximations, equal to
one throughout the closed interval and eventually zero at each exterior
point, with supports in any specified padded interval. -/
private theorem exists_contDiff_closedInterval_approximation (order : ℕ∞)
    {a b l u : ℝ} (hl : l < a) (hab : a ≤ b) (hu : b < u) :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ order (f n)) ∧
      (∀ n, tsupport (f n) ⊆ Icc l u) ∧
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, x ∈ Icc a b → f n x = 1) ∧
      (∀ x ∉ Icc a b, ∀ᶠ n in atTop, f n x = 0) := by
  let e := min (a-l) (u-b)
  have he : 0 < e := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  let d (n : ℕ) := e / ((n : ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hde (n : ℕ) : d n ≤ e := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n,he]
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [d,div_eq_mul_inv,one_div,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul e
  let c := (a+b)/2
  let r := (b-a)/2
  let B (n : ℕ) : ContDiffBump c :=
    ⟨r+d n/2,r+d n,by dsimp [r]; linarith [hd n],by linarith [hd n]⟩
  refine ⟨fun n x => B n x,fun n => (B n).contDiff,?_,fun n _ => ⟨(B n).nonneg,(B n).le_one⟩,?_,?_⟩
  · intro n
    rw [(B n).tsupport_eq,Real.closedBall_eq_Icc]
    change Icc (c - (r+d n)) (c + (r+d n)) ⊆ Icc l u
    have hdL := (hde n).trans (min_le_left (a-l) (u-b))
    have hdU := (hde n).trans (min_le_right (a-l) (u-b))
    apply Icc_subset_Icc <;> dsimp [c,r] <;> linarith
  · intro n x hx
    apply (B n).one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change x ∈ Icc (c - (r+d n/2)) (c + (r+d n/2))
    exact ⟨by dsimp [c,r]; linarith [hx.1,hd n],by dsimp [c,r]; linarith [hx.2,hd n]⟩
  · intro x hx
    have hdist : r < dist x c := by
      rw [Real.dist_eq]
      by_contra! h
      obtain ⟨hL,hU⟩ := abs_le.mp h
      apply hx
      exact ⟨by dsimp [c,r] at hL; linarith,by dsimp [c,r] at hU; linarith⟩
    have ht' : Tendsto (fun n => r+d n) atTop (𝓝 r) := by
      simpa only [add_zero] using ht.const_add r
    filter_upwards [ht'.eventually (Iio_mem_nhds hdist)] with n hn
    exact (B n).zero_of_le_dist (show r+d n ≤ dist x c from hn.le)

/-- Smooth product approximations to the exact closed interval in the
finite coordinate product, including its faces. -/
private theorem exists_contDiff_closedBox_approximation {ι : Type*} [Fintype ι] (order : ℕ∞)
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i) :
    ∃ f : ℕ → ι → ℝ → ℝ,
      (∀ n i, ContDiff ℝ order (f n i)) ∧
      (∀ n i, tsupport (f n i) ⊆ Icc (l i) (u i)) ∧
      (∀ n (z : ι → ℝ), (∏ i, f n i (z i)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ z : ι → ℝ, (fun n => ∏ i, f n i (z i)) =ᶠ[atTop] fun _ =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) z := by
  classical
  choose f hf hSupport hUnit hOne hZero using
    fun i => exists_contDiff_closedInterval_approximation order (hl i) (hab i) (hu i)
  refine ⟨fun n i => f i n,fun n i => hf i n,fun n i => hSupport i n,?_,?_⟩
  · intro n z
    exact ⟨Finset.prod_nonneg fun i _ => (hUnit i n (z i)).1,
      Finset.prod_le_one₀ (fun i _ => (hUnit i n (z i)).1) (fun i _ => (hUnit i n (z i)).2)⟩
  · intro z
    by_cases hz : z ∈ Icc a b
    · exact Eventually.of_forall fun n => by
        rw [indicator_of_mem hz]
        exact Finset.prod_eq_one fun i _ => hOne i n (z i) ⟨hz.1 i,hz.2 i⟩
    · obtain ⟨i,hi⟩ : ∃ i, z i ∉ Icc (a i) (b i) := by
        by_contra! hn
        exact hz ⟨fun i => (hn i).1,fun i => (hn i).2⟩
      filter_upwards [hZero i (z i) hi] with n h0
      rw [indicator_of_notMem hz]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- Twice continuously differentiable product approximations to a closed box. -/
theorem exists_smooth_closedBox_approximation {ι : Type*} [Fintype ι]
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i) :
    ∃ f : ℕ → ι → ℝ → ℝ,
      (∀ n i, ContDiff ℝ 2 (f n i)) ∧
      (∀ n i, tsupport (f n i) ⊆ Icc (l i) (u i)) ∧
      (∀ n (z : ι → ℝ), (∏ i, f n i (z i)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ z : ι → ℝ, (fun n => ∏ i, f n i (z i)) =ᶠ[atTop] fun _ =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) z :=
  exists_contDiff_closedBox_approximation 2 hl hab hu

/-- Smooth product approximations to the exact closed box, with all
orders of derivatives and the same padded support and limit. -/
theorem exists_smooth_closedBox_approximation_infty {ι : Type*} [Fintype ι]
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i) :
    ∃ f : ℕ → ι → ℝ → ℝ,
      (∀ n i, ContDiff ℝ ∞ (f n i)) ∧
      (∀ n i, tsupport (f n i) ⊆ Icc (l i) (u i)) ∧
      (∀ n (z : ι → ℝ), (∏ i, f n i (z i)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ z : ι → ℝ, (fun n => ∏ i, f n i (z i)) =ᶠ[atTop] fun _ =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) z :=
  exists_contDiff_closedBox_approximation (⊤ : ℕ∞) hl hab hu

private theorem integral_smooth_products_tendsto_closedBox
    {ι : Type*} [Fintype ι] {a b : ι → ℝ} {f : ℕ → ι → ℝ → ℝ}
    (hf : ∀ n i, Continuous (f n i))
    (hb : ∀ n (x : ι → ℝ), (∏ i, f n i (x i)) ∈ Icc (0 : ℝ) 1)
    (h : ∀ x : ι → ℝ, (fun n => ∏ i, f n i (x i)) =ᶠ[atTop] fun _ =>
      (Icc a b).indicator (fun _ => (1 : ℝ)) x)
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ x, ∏ i, f n i (x i) ∂ν) atTop (𝓝 (ν.real (Icc a b))) := by
  classical
  have hMeas (n : ℕ) : Measurable (fun z : ι → ℝ => ∏ i, f n i (z i)) :=
    Finset.measurable_fun_prod _ fun i _ => ((hf n i).measurable).comp (measurable_pi_apply i)
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hb n z).1] using (hb n z).2)
    (Eventually.of_forall fun z => tendsto_const_nhds.congr' (h z).symm)
  have hEq : (∫ z, (Icc a b).indicator (fun _ => (1 : ℝ)) z ∂ν) = ν.real (Icc a b) := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
  rw [hEq] at ht
  exact ht

private theorem measure_closedBox_eq_of_contDiff_products {ι : Type*} [Fintype ι] (order : ℕ∞)
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i)
    (hTest : ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ order (f i)) →
      (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) :
    μ (Icc a b) = ν (Icc a b) := by
  obtain ⟨F,hF,hSupport,hb,hlim⟩ := exists_contDiff_closedBox_approximation order hl hab hu
  have hm := integral_smooth_products_tendsto_closedBox (fun n i => (hF n i).continuous) hb hlim μ
  have hn := integral_smooth_products_tendsto_closedBox (fun n i => (hF n i).continuous) hb hlim ν
  have hEq : μ.real (Icc a b) = ν.real (Icc a b) :=
    tendsto_nhds_unique hm (hn.congr' (Eventually.of_forall fun n => (hTest (F n) (hF n) (hSupport n)).symm))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq

/-- Equality on smooth product tests supported inside one padded closed
box implies equality of the mass of its inner closed box. -/
theorem measure_closedBox_eq_of_smooth_products {ι : Type*} [Fintype ι]
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i)
    (hTest : ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
      (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) :
    μ (Icc a b) = ν (Icc a b) :=
  measure_closedBox_eq_of_contDiff_products 2 μ ν hl hab hu hTest

/-- Smooth product tests against a locally integrable signed density
determine the real mass of each inner closed box. Only integrability
on the padded test box is used. -/
private theorem measureReal_closedBox_eq_density_of_contDiff_products {ι : Type*} [Fintype ι]
    (order : ℕ∞)
    (ν M : Measure (ι → ℝ)) [IsFiniteMeasure ν] (q : (ι → ℝ) → ℝ)
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i)
    (hq : IntegrableOn q (Icc l u) M)
    (hTest : ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ order (f i)) →
      (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂ν) = ∫ x in Icc l u, q x * ∏ i, f i (x i) ∂M) :
    ν.real (Icc a b) = ∫ x in Icc a b, q x ∂M := by
  classical
  obtain ⟨F,hF,hSupport,hb,hlim⟩ := exists_contDiff_closedBox_approximation order hl hab hu
  have hMeas (n : ℕ) : Measurable (fun z : ι → ℝ => ∏ i, F n i (z i)) :=
    Finset.measurable_fun_prod _ fun i _ => ((hF n i).continuous.measurable).comp (measurable_pi_apply i)
  have hLimit : Tendsto (fun n => ∫ x in Icc l u, q x * ∏ i, F n i (x i) ∂M) atTop
      (𝓝 (∫ x in Icc l u, q x * (Icc a b).indicator (fun _ => (1 : ℝ)) x ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖q z‖)
    · exact fun n => hq.aestronglyMeasurable.mul (hMeas n).aestronglyMeasurable
    · exact hq.norm
    · intro n
      apply Eventually.of_forall
      intro z
      rw [norm_mul,Real.norm_eq_abs (∏ i, F n i (z i)),abs_of_nonneg (hb n z).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb n z).2
    · apply Eventually.of_forall
      intro z
      exact (tendsto_const_nhds.congr' (hlim z).symm).const_mul _
  have hEq : (∫ x in Icc l u, q x * (Icc a b).indicator (fun _ => (1 : ℝ)) x ∂M) =
      ∫ x in Icc a b, q x ∂M := by
    have hEqF (z : ι → ℝ) : q z * (Icc a b).indicator (fun _ => (1 : ℝ)) z = (Icc a b).indicator q z := by
      by_cases hz : z ∈ Icc a b <;> simp [hz]
    simp_rw [hEqF,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
    rw [inter_eq_left.mpr (Icc_subset_Icc (fun i => (hl i).le) (fun i => (hu i).le))]
  rw [hEq] at hLimit
  exact tendsto_nhds_unique (integral_smooth_products_tendsto_closedBox (fun n i => (hF n i).continuous) hb hlim ν)
    (hLimit.congr' (Eventually.of_forall fun n => (hTest (F n) (hF n) (hSupport n)).symm))


/-- Twice continuously differentiable product tests determine the signed
mass of each inner closed box. -/
theorem measureReal_closedBox_eq_density_of_smooth_products {ι : Type*} [Fintype ι]
    (ν M : Measure (ι → ℝ)) [IsFiniteMeasure ν] (q : (ι → ℝ) → ℝ)
    {a b l u : ι → ℝ} (hl : ∀ i, l i < a i) (hab : a ≤ b) (hu : ∀ i, b i < u i)
    (hq : IntegrableOn q (Icc l u) M)
    (hTest : ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
      (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂ν) = ∫ x in Icc l u, q x * ∏ i, f i (x i) ∂M) :
    ν.real (Icc a b) = ∫ x in Icc a b, q x ∂M :=
  measureReal_closedBox_eq_density_of_contDiff_products 2 ν M q hl hab hu hq hTest

/-- A closed box inside an open set has a strictly padded closed box
in that same open set, including a box with degenerate coordinates. -/
theorem exists_padded_closedBox_subset_open {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hab : a ≤ b)
    (hBox : Icc a b ⊆ U) :
    ∃ l u : ι → ℝ, (∀ i, l i < a i) ∧ (∀ i, b i < u i) ∧ Icc l u ⊆ U := by
  obtain ⟨ε,hε,hεU⟩ := isCompact_Icc.exists_cthickening_subset_open hU hBox
  refine ⟨fun i => a i-ε,fun i => b i+ε,fun i => sub_lt_self _ hε,fun i => lt_add_of_pos_right _ hε,?_⟩
  intro z hz
  let w (i : ι) := max (a i) (min (z i) (b i))
  have hw : w ∈ Icc a b :=
    ⟨fun i => le_max_left _ _,fun i => max_le (hab i) (min_le_right _ _)⟩
  have hd : dist z w ≤ ε := (dist_pi_le_iff hε.le).mpr fun i => by
    rw [Real.dist_eq,abs_le]
    have hza := hz.1 i
    have hzb := hz.2 i
    constructor
    · have h := max_le (show a i ≤ z i + ε by linarith) ((min_le_left (z i) (b i)).trans (le_add_of_nonneg_right hε.le))
      change -ε ≤ z i - max (a i) (min (z i) (b i))
      linarith
    · have h := (le_min (show z i-ε ≤ z i from sub_le_self _ hε.le)
        (show z i-ε ≤ b i by linarith)).trans (le_max_right (a i) _)
      change z i - max (a i) (min (z i) (b i)) ≤ ε
      linarith
  exact hεU (Metric.mem_cthickening_of_dist_le z w ε (Icc a b) hw hd)

private theorem closedBox_eq_empty_of_not_le {ι : Type*} {a b : ι → ℝ} (h : ¬ a ≤ b) :
    Icc a b = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hz => h (hz.1.trans hz.2)

private def rationalClosedBox {ι : Type*} (p : (ι → ℚ) × (ι → ℚ)) : Set (ι → ℝ) :=
  Icc (fun i => (p.1 i : ℝ)) (fun i => (p.2 i : ℝ))

private theorem exists_rationalClosedBox_subset_of_mem_open {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hx : x ∈ U) :
    ∃ p : (ι → ℚ) × (ι → ℚ), x ∈ rationalClosedBox p ∧ rationalClosedBox p ⊆ U := by
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  choose a hxa hax using fun i => exists_rat_btwn (sub_lt_self (x i) hε)
  choose b hxb hbx using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) hε)
  refine ⟨(a,b),⟨fun i => (hax i).le,fun i => (hxb i).le⟩,?_⟩
  intro y hy
  apply hεU
  change dist y x < ε
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [hxa i,hy.1 i],by linarith [hbx i,hy.2 i]⟩

private theorem eq_iUnion_rationalClosedBoxes {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) :
    U = ⋃ p : {p : (ι → ℚ) × (ι → ℚ) // rationalClosedBox p ⊆ U}, rationalClosedBox p.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,hsub⟩ := exists_rationalClosedBox_subset_of_mem_open hU hx
    exact mem_iUnion.mpr ⟨⟨p,hsub⟩,hp⟩
  · intro hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact p.property hp

private theorem measurableSpace_eq_generateFrom_closedBoxes {ι : Type*} [Fintype ι] :
    (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom {B : Set (ι → ℝ) | ∃ a b : ι → ℝ, a ≤ b ∧ Icc a b = B} := by
  classical
  let C := {B : Set (ι → ℝ) | ∃ a b : ι → ℝ, a ≤ b ∧ Icc a b = B}
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [show (inferInstance : MeasurableSpace (ι → ℝ)) = borel (ι → ℝ) from BorelSpace.measurable_eq]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    have hOpen : IsOpen U := hU
    rw [eq_iUnion_rationalClosedBoxes hOpen]
    apply MeasurableSet.iUnion
    intro p
    let a : ι → ℝ := fun i => p.val.1 i
    let b : ι → ℝ := fun i => p.val.2 i
    change MeasurableSet[MeasurableSpace.generateFrom C] (Icc a b)
    by_cases hab : a ≤ b
    · exact MeasurableSpace.measurableSet_generateFrom ⟨a,b,hab,rfl⟩
    · rw [closedBox_eq_empty_of_not_le hab]
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom C)
  · rintro _ ⟨a,b,_,rfl⟩
    exact measurableSet_Icc

private theorem isPiSystem_closedBoxes {ι : Type*} :
    IsPiSystem {B : Set (ι → ℝ) | ∃ a b : ι → ℝ, a ≤ b ∧ Icc a b = B} := by
  rintro _ ⟨a,b,_,rfl⟩ _ ⟨c,d,_,rfl⟩ h
  rw [Icc_inter_Icc] at h
  exact ⟨a ⊔ c,b ⊓ d,nonempty_Icc.mp h,Icc_inter_Icc.symm⟩

/-- Agreement on all closed boxes contained in an open set identifies
the restricted measure. The second measure may be unbounded outside
the open set. -/
theorem measure_restrict_eq_of_closedBoxes_inside_open {ι : Type*} [Fintype ι]
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hBox : ∀ a b : ι → ℝ, a ≤ b → Icc a b ⊆ U → μ (Icc a b) = ν (Icc a b)) :
    μ.restrict U = ν.restrict U := by
  classical
  have hOne (a b : ι → ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ U) :
      μ.restrict (Icc a b) = ν.restrict (Icc a b) := by
    apply ext_of_generate_finite _
      (measurableSpace_eq_generateFrom_closedBoxes (ι := ι)) isPiSystem_closedBoxes
    · rintro _ ⟨c,d,hcd,rfl⟩
      rw [Measure.restrict_apply measurableSet_Icc,Measure.restrict_apply measurableSet_Icc]
      rw [Icc_inter_Icc]
      by_cases he : c ⊔ a ≤ d ⊓ b
      · exact hBox _ _ he (by rw [← Icc_inter_Icc]; exact inter_subset_right.trans hsub)
      · simp only [closedBox_eq_empty_of_not_le he,measure_empty]
    · rw [Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact hBox a b hab hsub
  rw [eq_iUnion_rationalClosedBoxes hU]
  apply Measure.restrict_iUnion_congr.mpr
  intro p
  let a : ι → ℝ := fun i => p.val.1 i
  let b : ι → ℝ := fun i => p.val.2 i
  change μ.restrict (Icc a b) = ν.restrict (Icc a b)
  by_cases hab : a ≤ b
  · exact hOne a b hab p.property
  · simp only [closedBox_eq_empty_of_not_le hab,Measure.restrict_empty]


/-- A continuous real density with nonnegative mass on every interior
closed box is pointwise nonnegative on the open set. -/
theorem nonnegOn_of_integral_nonneg_on_closedBoxes
    {ι : Type*} [Fintype ι] (M : Measure (ι → ℝ)) [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {q : (ι → ℝ) → ℝ} (hq : ContinuousOn q U)
    (hBox : ∀ a b : ι → ℝ, a ≤ b → Icc a b ⊆ U → 0 ≤ ∫ x in Icc a b, q x ∂M) :
    ∀ x ∈ U, 0 ≤ q x := by
  intro x hx
  by_contra! hneg
  let V := U ∩ {z | q z < q x/2}
  have hV : V ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
    ((hq.continuousAt (hU.mem_nhds hx)).tendsto (Iio_mem_nhds (by linarith : q x < q x/2)))
  obtain ⟨ε,hε,hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let a : ι → ℝ := fun i => x i - ε
  let b : ι → ℝ := fun i => x i + ε
  have hEq : Metric.closedBall x ε = Icc a b := by
    rw [closedBall_pi x hε.le]
    simp_rw [Real.closedBall_eq_Icc]
    exact pi_univ_Icc a b
  rw [hEq] at hεV
  have hab : a ≤ b := fun i => by dsimp [a,b]; linarith
  have hSub : Icc a b ⊆ U := hεV.trans inter_subset_left
  have hInt : IntegrableOn q (Icc a b) M := (hq.mono hSub).integrableOn_Icc
  have hDom : IntegrableOn (fun _ : ι → ℝ => q x/2) (Icc a b) M :=
    continuous_const.integrableOn_Icc
  have hLe := setIntegral_mono_on hInt hDom measurableSet_Icc fun z hz => (hεV hz).2.le
  have hPos : 0 < M.real (Icc a b) := by
    rw [Measure.real]
    have hPos' : 0 < M (Icc a b) := by
      apply M.measure_pos_of_nonempty_interior
      rw [← hEq]
      exact ⟨x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hε)⟩
    exact ENNReal.toReal_pos hPos'.ne' isCompact_Icc.measure_ne_top
  rw [setIntegral_const,smul_eq_mul] at hLe
  exact (not_lt_of_ge (hBox a b hab hSub))
    (hLe.trans_lt (mul_neg_of_pos_of_neg hPos (by linarith)))

/-- Equality on smooth product tests in padded boxes identifies a finite
measure carried by an open set. The literal continuous signed density
is nonnegative there and yields the same measure. -/
private theorem measure_eq_withDensity_of_contDiff_products_inside_open
    {ι : Type*} [Fintype ι] (order : ℕ∞) (ν M : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (q : (ι → ℝ) → ℝ) (hq : ContinuousOn q U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ order (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂ν) = ∫ x in Icc l u, q x * ∏ i, f i (x i) ∂M) :
    (∀ z ∈ U, 0 ≤ q z) ∧ ν = (M.restrict U).withDensity (fun z => ENNReal.ofReal (q z)) := by
  have hSigned (a b : ι → ℝ) (hab : a ≤ b) (hB : Icc a b ⊆ U) :
      ν.real (Icc a b) = ∫ z in Icc a b, q z ∂M := by
    obtain ⟨l,u,hl,hu,hLU⟩ := exists_padded_closedBox_subset_open hU hab hB
    exact measureReal_closedBox_eq_density_of_contDiff_products order ν M q hl hab hu
      (hq.mono hLU).integrableOn_Icc (hTest l u (fun i => (hl i).trans_le ((hab i).trans (hu i).le)) hLU)
  have hNonneg := nonnegOn_of_integral_nonneg_on_closedBoxes M hU hq fun a b hab hB => by
    rw [← hSigned a b hab hB]
    exact ENNReal.toReal_nonneg
  refine ⟨hNonneg,?_⟩
  let N := (M.restrict U).withDensity (fun z => ENNReal.ofReal (q z))
  have hEq := measure_restrict_eq_of_closedBoxes_inside_open ν N hU fun a b hab hB => by
    have hI : IntegrableOn q (Icc a b) M := (hq.mono hB).integrableOn_Icc
    have hNN : 0 ≤ᵐ[M.restrict (Icc a b)] q :=
      (ae_restrict_mem measurableSet_Icc).mono fun z hz => hNonneg z (hB hz)
    rw [show N = _ from rfl,withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hB,
      ← ofReal_integral_eq_lintegral_ofReal hI hNN,← hSigned a b hab hB,ofReal_measureReal]
  rw [Measure.restrict_eq_self_of_ae_mem hν] at hEq
  convert hEq using 1
  change N = N.restrict U
  rw [show N = _ from rfl,restrict_withDensity hU.measurableSet,
    Measure.restrict_restrict hU.measurableSet,inter_self]

/-- Twice continuously differentiable product tests identify a continuous
signed density on the open carrier. -/
theorem measure_eq_withDensity_of_smooth_products_inside_open
    {ι : Type*} [Fintype ι] (ν M : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (q : (ι → ℝ) → ℝ) (hq : ContinuousOn q U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂ν) = ∫ x in Icc l u, q x * ∏ i, f i (x i) ∂M) :
    (∀ z ∈ U, 0 ≤ q z) ∧ ν = (M.restrict U).withDensity (fun z => ENNReal.ofReal (q z)) :=
  measure_eq_withDensity_of_contDiff_products_inside_open 2 ν M hU hν q hq hTest

/-- Product tests smooth at every order identify the literal continuous
signed density on the open carrier and show its pointwise nonnegativity. -/
theorem measure_eq_withDensity_of_smooth_products_inside_open_infty
    {ι : Type*} [Fintype ι] (ν M : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (q : (ι → ℝ) → ℝ) (hq : ContinuousOn q U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂ν) = ∫ x in Icc l u, q x * ∏ i, f i (x i) ∂M) :
    (∀ z ∈ U, 0 ≤ q z) ∧ ν = (M.restrict U).withDensity (fun z => ENNReal.ofReal (q z)) :=
  measure_eq_withDensity_of_contDiff_products_inside_open (⊤ : ℕ∞) ν M hU hν q hq hTest

private theorem measure_eq_of_contDiff_products_inside_open (order : ℕ∞)
    {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hμ : ∀ᵐ z ∂μ, z ∈ U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ order (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  have hEq := measure_restrict_eq_of_closedBoxes_inside_open μ ν hU fun a b hab hB => by
    obtain ⟨l,u,hl,hu,hLU⟩ := exists_padded_closedBox_subset_open hU hab hB
    exact measure_closedBox_eq_of_contDiff_products order μ ν hl hab hu
      (hTest l u (fun i => (hl i).trans_le ((hab i).trans (hu i).le)) hLU)
  simpa only [Measure.restrict_eq_self_of_ae_mem hμ,Measure.restrict_eq_self_of_ae_mem hν] using hEq

/-- Smooth product tests determine finite measures carried by an open set. -/
theorem measure_eq_of_smooth_products_inside_open
    {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hμ : ∀ᵐ z ∂μ, z ∈ U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν :=
  measure_eq_of_contDiff_products_inside_open 2 μ ν hU hμ hν hTest

/-- The measure identification also holds for product tests smooth to every order. -/
theorem measure_eq_of_smooth_products_inside_open_infty
    {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hμ : ∀ᵐ z ∂μ, z ∈ U) (hν : ∀ᵐ z ∂ν, z ∈ U)
    (hTest : ∀ l u : ι → ℝ, (∀ i, l i < u i) → Icc l u ⊆ U →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (l i) (u i)) →
        (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν :=
  measure_eq_of_contDiff_products_inside_open (⊤ : ℕ∞) μ ν hU hμ hν hTest

end InterlacingDiffusions
