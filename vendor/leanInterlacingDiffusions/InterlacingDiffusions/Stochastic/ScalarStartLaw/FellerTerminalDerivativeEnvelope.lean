module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualDensityTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularSecondDerivative
import Mathlib.Tactic

/-! Interior, off-diagonal terminal derivative estimates for the actual
speed-normalized scalar density. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k
local notation "scale" => scalarScaleDensity a b c k
local notation "Q" => actualKernelL2Riesz F R hNull hc hk
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "CEntry" =>
  (fun (t : ℝ≥0) (x y : ℝ) => scalarBlockCEntry a b c k
    (fun (s z : ℝ) => p (Real.toNNReal s) z y) (t : ℝ) x)
local notation "rho" => (fun (t : ℝ≥0) (x y : ℝ) => p t x y/m y)

theorem hasDerivAt_actualNormalizedDensity_terminal {t : ℝ≥0} (ht : 0 < t) (q y : I) :
    HasDerivAt (rho t q.val) (deriv (fun z => p t z q.val) y.val / m q.val) y.val := by
  have hC := actualLifetimeRegularDensity_start_contDiffOn_two F R hNull hc hk ht q
  have hd := (hC.contDiffAt (R.isOpen.mem_nhds y.property)).differentiableAt (by norm_num)
  change DifferentiableAt ℝ (fun z => p t z q.val) y.val at hd
  apply (hd.hasDerivAt.div_const (m q.val)).congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds y.property] with z hz
  exact F.actualDensity_div_speed_swap R hNull hc hk ht q ⟨z,hz⟩

/-- Off-diagonal derivatives at the fixed terminal coordinate have one
bound for all positive elapsed times across compact separated sets. -/
theorem exists_actualNormalizedDensity_terminalDeriv_envelope
    {l v w r ε : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) (q : I) (hq : q.val ∈ Icc v w) :
    ∃ M : ℝ≥0, ∀ (t : ℝ≥0), 0 < t → ∀ z : I, z.val ∈ Icc v w →
      ε ≤ |z.val-q.val| → |deriv (rho t q.val) z.val| ≤ (M : ℝ) := by
  have hw : v < (v+r)/2 := by linarith
  have hr : (v+r)/2 < r := by linarith
  have hinc : Icc v w ⊆ Icc l r := Icc_subset_Icc hlv.le hwr.le
  obtain ⟨C,hC,hRiesz,hRLip⟩ := actualKernelL2Riesz_local_inv_time_bounds F R hNull hc hk hlv hw hr hJ
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.scaleDensity_continuousOn hc k).mono hJ)
  obtain ⟨_,_,A,hA,hSmall⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    F R hNull hc hk hlv hvw hwr hJ hε
  let s : ℝ≥0 := 1/2
  have hs : 0 < s := by norm_num [s]
  have hs₁ : s ≤ 1 := by norm_num [s]
  let C₀ := C/(s:ℝ)
  let D₀ := max D 0
  have hC₀ : 0 ≤ C₀ := div_nonneg hC s.coe_nonneg
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hm : 0 < m q.val := R.speedDensity_pos hk q.property
  let M₀ := D₀ * A 0 / m q.val
  let M₁ : ℝ≥0 := ⟨C₀*C₀,mul_nonneg hC₀ hC₀⟩
  let M : ℝ≥0 := ⟨max M₀ (M₁ : ℝ),
    (div_nonneg (mul_nonneg hD₀ (hA 0)) hm.le).trans (le_max_left _ _)⟩
  refine ⟨M,?_⟩
  intro t ht z hz hSep
  by_cases ht₁ : t ≤ 1
  · have hSep' : ε ≤ |q.val-z.val| := by rwa [abs_sub_comm]
    have hCsmall := ((hSmall t ht ht₁ z q hz hq).2.2 hSep' 0).2
    rw [pow_zero,mul_one] at hCsmall
    have hCspec : |CEntry t z.val q.val| =
        |deriv (fun u => p t u q.val) z.val| / scale z.val := by
      have hzP := scalarScaleDensity_pos a b c hk z.val
      simp only [scalarBlockCEntry,Real.toNNReal_coe,abs_mul,abs_neg,
        abs_inv,abs_of_pos hzP,div_eq_mul_inv,mul_comm]
    have hD' : |scale z.val| ≤ D₀ :=
      ((by simpa only [Real.norm_eq_abs] using hD z.val (hinc hz) : |scale z.val| ≤ D)).trans
        (le_max_left _ _)
    have hEq : |deriv (fun u => p t u q.val) z.val| =
        |scale z.val| * |CEntry t z.val q.val| := by
      have hzP := scalarScaleDensity_pos a b c hk z.val
      rw [hCspec,abs_of_pos hzP, mul_div_cancel₀ _ hzP.ne']
    rw [(hasDerivAt_actualNormalizedDensity_terminal F R hNull hc hk ht q z).deriv,
      abs_div,abs_of_pos hm,hEq]
    exact (div_le_div_of_nonneg_right (mul_le_mul hD' hCsmall (abs_nonneg _) hD₀)
      hm.le).trans (le_max_left _ _)
  · have hst : s ≤ t/2 := by
      dsimp [s]
      gcongr
      exact le_of_lt (lt_of_not_ge ht₁)
    let g := S (t-2*s) (Q s q)
    have hg : ‖g‖ ≤ C₀ := calc
      _ ≤ ‖S (t-2*s)‖ * ‖Q s q‖ := (S (t-2*s)).le_opNorm _
      _ ≤ 1 * C₀ := mul_le_mul
        (actualLifetimeL2Operator_opNorm_le F R (fun N _ hN => hNull N hN) hc hk _)
        (hRiesz s hs hs₁ q (hinc hq)) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
    have hRep (y : I) : rho t q.val y.val = (inner ℂ (Q s y) g).re := by
      change p t q.val y.val / m y.val = _
      rw [F.actualDensity_div_speed_swap R hNull hc hk ht q y,
        actualLifetimeRegularDensity_eq_anchor F R hNull hc hk hs hst]
      exact mul_div_cancel_left₀ _ hm.ne'
    have hLip : LipschitzOnWith M₁ (rho t q.val) (Icc l r) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro u hu v' hv'
      let U : I := ⟨u,hJ hu⟩
      let V : I := ⟨v',hJ hv'⟩
      change dist (rho t q.val U.val) (rho t q.val V.val) ≤ (M₁ : ℝ)*dist U.val V.val
      rw [hRep U,hRep V,Real.dist_eq,Real.dist_eq,← Complex.sub_re,← inner_sub_left]
      calc
        _ ≤ ‖Q s U-Q s V‖*‖g‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (C₀*‖U.val-V.val‖)*C₀ := mul_le_mul
          (hRLip s hs hs₁ V U hv' hu) hg (norm_nonneg _) (by positivity)
        _ = (M₁ : ℝ)*|U.val-V.val| := by
          change (C₀*‖U.val-V.val‖)*C₀ = C₀*C₀*|U.val-V.val|
          rw [Real.norm_eq_abs]
          ring
    have hJN : Icc l r ∈ 𝓝 z.val := Icc_mem_nhds (hlv.trans_le hz.1) (hz.2.trans_lt hwr)
    have hn := norm_deriv_le_of_lipschitzOn hJN hLip
    exact (by simpa only [Real.norm_eq_abs] using hn : |deriv (rho t q.val) z.val| ≤ (M₁ : ℝ)).trans
      (le_max_right _ _)

/-- On a separated interior terminal interval the normalized rows have
positive-time Lipschitz constants and pointwise values bounded uniformly. -/
theorem exists_actualNormalizedDensity_terminalLip_of_separated_Ioo
    {l v w r u₁ u₂ ε : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) (q : I) (hq : q.val ∈ Icc v w)
    (hU : Ioo u₁ u₂ ⊆ Icc v w) (hSep : ∀ z ∈ Ioo u₁ u₂, ε ≤ |z-q.val|) :
    ∃ L M : ℝ≥0, ∀ (t : ℝ≥0), 0 < t →
      LipschitzOnWith L (rho t q.val) (Ioo u₁ u₂) ∧
      ∀ z ∈ Ioo u₁ u₂, |rho t q.val z| ≤ (M : ℝ) := by
  have hIn : Icc v w ⊆ Icc l r := Icc_subset_Icc hlv.le hwr.le
  have hUI : Ioo u₁ u₂ ⊆ I := hU.trans (hIn.trans hJ)
  obtain ⟨L,hL⟩ := exists_actualNormalizedDensity_terminalDeriv_envelope F R hNull hc hk
    hlv hvw hwr hJ hε q hq
  obtain ⟨C,hC⟩ := exists_actualDensity_envelope_separated_on_Icc F R hNull hc hk
    hlv hvw hwr hJ hε
  have hInv : ContinuousOn (fun z => (m z)⁻¹) (Icc l r) :=
    ((R.speedDensity_continuousOn hc hk).mono hJ).inv₀
      (fun z hz => (R.speedDensity_pos hk (hJ hz)).ne')
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hInv
  let M : ℝ≥0 := ⟨(C:ℝ)*max D 0, mul_nonneg C.coe_nonneg (le_max_right _ _)⟩
  refine ⟨L,M,fun t ht => ⟨?_,?_⟩⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy z hz
    have hD' (u : ℝ) (hu : u ∈ Ioo u₁ u₂) : DifferentiableAt ℝ (rho t q.val) u :=
      (hasDerivAt_actualNormalizedDensity_terminal F R hNull hc hk ht q ⟨u,hUI hu⟩).differentiableAt
    have hL' (u : ℝ) (hu : u ∈ Ioo u₁ u₂) : ‖deriv (rho t q.val) u‖ ≤ (L:ℝ) := by
      simpa only [Real.norm_eq_abs] using hL t ht ⟨u,hUI hu⟩ (hU hu) (hSep u hu)
    simpa only [Real.dist_eq,Real.norm_eq_abs] using
      (convex_Ioo u₁ u₂).norm_image_sub_le_of_norm_deriv_le hD' hL' hz hy
  · intro z hz
    have hC' := hC t ht q ⟨z,hUI hz⟩ hq (hU hz) (hSep z hz)
    have hD' : |(m z)⁻¹| ≤ max D 0 :=
      ((by simpa only [Real.norm_eq_abs] using hD z (hIn (hU hz)) : |(m z)⁻¹| ≤ D)).trans
        (le_max_left _ _)
    change |p t q.val z / m z| ≤ (M : ℝ)
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul hC' hD' (abs_nonneg _) C.coe_nonneg

end InterlacingDiffusions.Stochastic.ScalarStartLaw
