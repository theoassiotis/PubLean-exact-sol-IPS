import VandermondeZeroDynamicsStoppedRatesConsumer
import VandermondeZeroDynamicsGeneratorConsumer
import VandermondeZeroDynamicsBracketConsumer

open Filter Function MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- The actual bracket rate in (25). -/
def vandermondeVarianceRate {N : ℕ} (C : Coefficients) (i j : Fin N) (z : Fin N → ℝ) : ℝ :=
  if i = j then 2 * C.a (z i) else 0

theorem vandermondeVarianceRate_continuous {N : ℕ} (C : Coefficients) (i j : Fin N) :
    Continuous (vandermondeVarianceRate C i j) := by
  by_cases h : i = j
  · change Continuous (fun z : Fin N → ℝ => if i = j then 2*C.a (z i) else 0)
    simp only [h,ite_true]
    unfold Coefficients.a
    fun_prop
  · change Continuous (fun z : Fin N → ℝ => if i = j then 2*C.a (z i) else 0)
    simpa only [h,ite_false] using continuous_const

/-- Chart- and gap-stopped coordinate paths, observed after time `s`. -/
def vandermondeShiftedStoppedPath {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (η : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  X (min (s+t) (η ω)) ω

/-- The exact positive-time stopped test premise used by both the weak-start
occupation estimate and the SDE continuation. -/
def HasVandermondeShiftedChartDynkin {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ) {N : ℕ} (C : Coefficients)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (l u : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (f : (Fin N → ℝ) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
  ∀ (s : ℝ≥0), 0 < s → ∀ (m : ℕ),
    Martingale (vandermondeShiftedChartDynkinTest C X f l u T s m) (shiftedFiltration F s) μ

/-- The exact stopped linear residuals and their compensated products
follow from the shifted smooth test martingales on the original cutoffs. -/
theorem vandermonde_stopped_dynamics_of_shifted_chart_dynkin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (C : Coefficients)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    {l u : ℝ} (hlu : l < u) (hInit : ∀ ω k, X 0 ω k ∈ Ioo l u)
    (T s : ℝ≥0) (hs : 0 < s) (m : ℕ)
    (hDynkin : HasVandermondeShiftedChartDynkin μ F C X l u T) :
    let τ := vandermondeChartClock X l u T
    let η := vandermondeStrictOccupationClock X τ T s m
    let Y := vandermondeShiftedStoppedPath X s η
    let β := fun k => vandermondeStoppedRate X (repulsiveDrift C k) s η
    let M := vandermondeCoordinateResidual Y β
    (∀ i, Martingale (M i) (shiftedFiltration F s) μ) ∧
      ∀ i j, Martingale (fun t ω => M i t ω * M j t ω -
        vandermondeTimePrimitive (vandermondeStoppedRate X (vandermondeVarianceRate C i j) s η) t ω)
        (shiftedFiltration F s) μ := by
  intro τ η Y β M
  let G := shiftedFiltration F s
  have hτST : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    vandermondeChartClock_isStoppingTime hXa hXc l u T
  have hηST : IsStoppingTime F (fun ω => (η ω : WithTop ℝ≥0)) :=
    vandermondeStrictOccupationClock_isStoppingTime hXa hXc hτST T s m
  have hηm : Measurable η := vandermonde_finite_stoppingClock_measurable hηST
  have hXm : Measurable (uncurry X) := measurable_uncurry_of_continuous_of_measurable hXc
    fun t => ((hXa t).mono (F.le t)).measurable
  have hYa : StronglyAdapted G Y := by
    intro t
    change StronglyMeasurable[F (s+t)] (Y t)
    have he : Y t = stoppedProcess X (fun ω => (η ω : WithTop ℝ≥0)) (s+t) := by
      funext ω
      simp only [Y,vandermondeShiftedStoppedPath,stoppedProcess,← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [he]
    exact (hXa.stoppedProcess hXc hηST) (s+t)
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) :=
    (hXc ω).comp ((continuous_const.add continuous_id).min continuous_const)
  have hβp (k : Fin N) : IsStronglyProgressive G (β k) :=
    vandermondeStoppedRate_isStronglyProgressive hXa hXc (measurable_repulsiveDrift C k) s hηST
  have hβm (k : Fin N) : Measurable (uncurry (β k)) :=
    vandermondeStoppedRate_measurable hXm (measurable_repulsiveDrift C k) s hηm
  have hητ (ω : Ω) : η ω ≤ τ ω := vandermondeStrictOccupationClock_le X τ T s m ω
  have hηT (ω : Ω) : η ω ≤ T := (hητ ω).trans (vandermondeChartClock_le X l u T ω)
  have hYSeg (t : ℝ≥0) (ω : Ω) (k : Fin N) : Y t ω k ∈ Icc l u :=
    vandermondeChartClock_mem_Icc_through hlu T (hXc ω) (hInit ω) _
      ((min_le_right _ _).trans (hητ ω)) k
  let K := max |l| |u|
  have hYB (k : Fin N) (t : ℝ≥0) (ω : Ω) : ‖Y t ω k‖ ≤ K := by
    rw [Real.norm_eq_abs]
    obtain ⟨hl,hu⟩ := hYSeg t ω k
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
      hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hε : 0 < vandermondeOccupationThreshold m := by
    unfold vandermondeOccupationThreshold
    positivity
  have hLive (r : ℝ≥0) (ω : Ω) (hr : 0 < r ∧ r ≤ η ω-s) :
      (∀ k, X (s+r) ω k ∈ Icc l u) ∧ vandermondeOccupationThreshold m ≤ vandermonde (X (s+r) ω) := by
    have hηs : s ≤ η ω := le_of_not_gt fun h => by
      rw [tsub_eq_zero_of_le h.le] at hr
      exact (not_le_of_gt hr.1) hr.2
    have hrle : s+r ≤ η ω := (add_le_add_right hr.2 s).trans_eq (add_tsub_cancel_of_le hηs)
    exact ⟨vandermondeChartClock_mem_Icc_through hlu T (hXc ω) (hInit ω) _ (hrle.trans (hητ ω)),
      vandermonde_ge_through_strictOccupationClock (hXc ω) T s m
        (lt_add_of_pos_right s hr.1) hrle⟩
  have hYLive (r : ℝ≥0) (ω : Ω) (hr : 0 < r ∧ r ≤ η ω-s) : Y r ω = X (s+r) ω := by
    have hηs : s ≤ η ω := le_of_not_gt fun h => by
      rw [tsub_eq_zero_of_le h.le] at hr
      exact (not_le_of_gt hr.1) hr.2
    have hrle : s+r ≤ η ω := (add_le_add_right hr.2 s).trans_eq (add_tsub_cancel_of_le hηs)
    simp only [Y,vandermondeShiftedStoppedPath,min_eq_left hrle]
  choose B₀ hB₀ using fun k : Fin N => exists_compactGap_bound
    (continuousOn_repulsiveDrift_injective C k) l u hε
  let B : ℝ := ∑ k : Fin N, max 0 (B₀ k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hβB (k : Fin N) (r : ℝ≥0) (ω : Ω) : ‖β k r ω‖ ≤ B := by
    change ‖vandermondeStoppedRate X (repulsiveDrift C k) s η r ω‖ ≤ _
    rw [vandermondeStoppedRate]
    split_ifs with hr
    · have hp := hLive r ω hr
      exact (hB₀ k _ hp.1 hp.2).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun k _ => le_max_left 0 (B₀ k)) (Finset.mem_univ k)))
    · simpa only [norm_zero] using hB
  have hβI (k : Fin N) (t : ℝ≥0) (ω : Ω) :
      ‖vandermondeTimePrimitive (β k) t ω‖ ≤ B * (T : ℝ) := by
    let d := min t (η ω-s)
    have hD : d ≤ T := (min_le_right _ _).trans ((tsub_le_self).trans (hηT ω))
    have hEq : vandermondeTimePrimitive (β k) t ω = vandermondeTimePrimitive (β k) d ω := by
      rw [vandermondeTimePrimitive_stoppedRate_eq,vandermondeTimePrimitive_stoppedRate_eq]
      by_cases hηs : s ≤ η ω
      · have hd : s+d = min (s+t) (η ω) := by
          change s + min t (η ω-s) = _
          rw [add_min,add_tsub_cancel_of_le hηs]
        rw [hd,min_eq_left (min_le_right _ _)]
      · have hd : d = 0 := by
          change min t (η ω-s) = 0
          rw [tsub_eq_zero_of_le (le_of_not_ge hηs),min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
        rw [hd,add_zero,min_eq_right (le_of_not_ge hηs),min_eq_right
          ((le_of_not_ge hηs).trans (le_add_of_nonneg_right bot_le))]
    rw [hEq]
    have hNorm : ‖vandermondeTimePrimitive (β k) d ω‖ ≤ B * (d : ℝ) := by
      simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg d.coe_nonneg] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (d : ℝ))
          (f := fun r => β k r.toNNReal ω) (fun r _ => hβB k r.toNNReal ω))
    exact hNorm.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hD) hB)
  have hMB (k : Fin N) (t : ℝ≥0) (ω : Ω) : ‖M k t ω‖ ≤ K+K+B*(T : ℝ) :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hYB k t ω) (hYB k 0 ω)))
      (hβI k t ω))
  have hM (k : Fin N) : Martingale (M k) G μ := by
    convert hDynkin (fun x => x k) (by fun_prop) s hs m using 1
    funext t ω
    simp only [M,vandermondeCoordinateResidual,β,vandermondeTimePrimitive_stoppedRate_eq,Y,η,τ,
      vandermondeShiftedStoppedPath,vandermondeShiftedChartDynkinTest,realRepulsiveGenerator_coordinate,add_zero]
  refine ⟨hM,?_⟩
  intro i j
  let Γ := vandermondeStoppedRate X (vandermondeVarianceRate C i j) s η
  have hg := vandermondeVarianceRate_continuous C i j
  have hΓm : Measurable (uncurry Γ) := vandermondeStoppedRate_measurable hXm hg.measurable s hηm
  obtain ⟨E,hE⟩ := exists_compactGap_bound hg.continuousOn l u hε
  have hΓB (r : ℝ≥0) (ω : Ω) : ‖Γ r ω‖ ≤ max 0 E := by
    change ‖vandermondeStoppedRate X (vandermondeVarianceRate C i j) s η r ω‖ ≤ _
    rw [vandermondeStoppedRate]
    split_ifs with hr
    · have hp := hLive r ω hr
      exact (hE _ hp.1 hp.2).trans (le_max_right _ _)
    · simp
  apply vandermonde_martingale_compensated_product_of_dynkin μ Y hYa hYc β hβp hβm i j Γ hΓm
    hB hYB hβB hΓB hMB hM
  convert hDynkin (fun x => x i*x j) (by fun_prop) s hs m using 1
  funext t ω
  let g (x : Fin N → ℝ) := realRepulsiveGenerator C (fun z => z i*z j) x
  have he : (fun r ξ => β i r ξ * Y r ξ j + Y r ξ i * β j r ξ + Γ r ξ) =
      vandermondeStoppedRate X g s η := by
    funext r ξ
    by_cases hr : 0 < r ∧ r ≤ η ξ-s
    · simp only [β,Γ,vandermondeStoppedRate,ite_eq_left hr,hYLive r ξ hr,g,
        realRepulsiveGenerator_coordinate_product,vandermondeVarianceRate]
    · simp only [β,Γ,vandermondeStoppedRate,ite_eq_right hr,zero_mul,mul_zero,add_zero]
  rw [he,vandermondeTimePrimitive_stoppedRate_eq]
  simp only [Y,η,τ,vandermondeShiftedStoppedPath,vandermondeShiftedChartDynkinTest,g,add_zero]

#print axioms vandermonde_stopped_dynamics_of_shifted_chart_dynkin

end ExactSolIPS
