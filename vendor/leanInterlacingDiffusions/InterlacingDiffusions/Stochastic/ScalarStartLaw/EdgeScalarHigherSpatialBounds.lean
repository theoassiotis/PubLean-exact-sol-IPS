module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherGenerator
import Mathlib.Tactic

/-! Uniform compact inverse-power bounds for all source spatial derivatives
of all actual time jets, from the genuine backward generator chain. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I c k)
local notation "T" => (fun r : ℝ => actualLifetimeL2Operator F R
  (fun N _ hN => hNull N hN) hc hk (Real.toNNReal r))
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k

/-- Actual source spatial derivatives of every actual time jet are bounded
by some finite inverse power, uniformly on any interior compact chart. -/
theorem actualLifetimeRegularDensityReal_startJets_invPowerBound
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {l v w u : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I) :
    ∀ n j,EdgeHigherInvPowerBound (Icc v w)
      (fun t (y : {y : I // y.val∈Icc v w}) z =>
        iteratedDeriv n (fun x => iteratedDeriv j (fun r => p r x y.val.val) (t:ℝ)) z) := by
  let K := Icc v w
  let X := {y : I // y.val∈K}
  let U (j : ℕ) (t : ℝ≥0) (y : X) (z : ℝ) :=
    iteratedDeriv j (fun r => p r z y.val.val) (t:ℝ)
  have hbig : K⊆Icc l u := Icc_subset_Icc hlv.le hwu.le
  have hKI : K⊆I := hbig.trans hJ
  have hbase (j : ℕ) : EdgeHigherInvPowerBound K (U j) := by
    obtain ⟨C,hC,hbnd⟩ := actualLifetimeRegularDensityReal_timeJet_local_small_time_bounds
      F R hNull hc hk j hlv hvw hwu hJ
    refine ⟨C,hC,j+2,?_⟩
    intro t ht ht1 y z hz
    exact (hbnd t ht ht1).1 ⟨z,hKI hz⟩ y.val (hbig hz) (hbig y.property)
  have hfirst (j : ℕ) : EdgeHigherInvPowerBound K (fun t y z => deriv (U j t y) z) := by
    obtain ⟨C,hC,hbnd⟩ := actualLifetimeRegularDensityReal_timeJet_local_small_time_bounds
      F R hNull hc hk j hlv hvw hwu hJ
    refine ⟨C,hC,j+2,?_⟩
    intro t ht ht1 y z hz
    apply norm_deriv_le_of_lip' (div_nonneg hC (by positivity))
    have hlz : l<z := hlv.trans_le hz.1
    have hzu : z<u := hz.2.trans_lt hwu
    filter_upwards [Ioo_mem_nhds hlz hzu] with z' hz'
    exact (hbnd t ht ht1).2.1 ⟨z,hKI hz⟩ ⟨z',hJ (Ioo_subset_Icc_self hz')⟩ y.val
      (hbig hz) (Ioo_subset_Icc_self hz') (hbig y.property)
  have hα : ContDiffOn ℝ ∞ (fun z => 1/a z) I :=
    contDiffOn_const.div ha (fun z hz => (R.positive z hz).ne')
  have hβ : ContDiffOn ℝ ∞ (fun z => -(b z/a z)) I :=
    (hb.div ha (fun z hz => (R.positive z hz).ne')).neg
  apply edgeHigher_generator_chain_invPowerBound R.isOpen isCompact_Icc hKI
    (fun z => 1/a z) (fun z => -(b z/a z)) hα hβ U
    (fun j t ht y => actualLifetimeRegularDensityReal_timeJet_contDiffOn_start F R hNull hc hk
      ha hb j y.val (NNReal.coe_pos.mpr ht)) _ hbase hfirst
  intro j t ht y z hz
  have he := (actualLifetimeRegularDensityReal_timeJet_backward F R hNull hc hk j y.val
    (NNReal.coe_pos.mpr ht)).2 hz
  have hane : a z≠0 := (R.positive z hz).ne'
  change deriv (deriv (U j t y)) z=(1/a z)*U (j+1) t y z+(-(b z/a z))*deriv (U j t y) z
  field_simp
  dsimp only [U] at *
  unfold scalarDiffusionGenerator at he
  linear_combination he

/-- Actual terminal derivatives of every finite order admit a compact
uniform polynomial inverse-time envelope. Speed symmetry is differentiated
on the genuine open interval, retaining the actual speed factors. -/
theorem actualLifetimeRegularDensityReal_terminalJets_invPowerBound
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {l v w u : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I) :
    ∀ n,EdgeHigherInvPowerBound (Icc v w)
      (fun t (x : {x : I // x.val∈Icc v w}) z => iteratedDeriv n (p (t:ℝ) x.val.val) z) := by
  let K := Icc v w
  let X := {x : I // x.val∈K}
  have hKI : K⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
  have hm := contDiffOn_speedDensity_of_smooth R ha hb hc hk
  have hsource (n : ℕ) : EdgeHigherInvPowerBound K
      (fun t (y : X) z => iteratedDeriv n (fun x => p (t:ℝ) x y.val.val) z) := by
    simpa only [iteratedDeriv_zero] using actualLifetimeRegularDensityReal_startJets_invPowerBound
      F R hNull hc hk ha hb hlv hvw hwu hJ n 0
  have hmi : ContinuousOn (fun z => (m z)⁻¹) K :=
    (hm.continuousOn.inv₀ (fun z hz => (R.speedDensity_pos hk hz).ne')).mono hKI
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hmi
  have hinv : EdgeHigherInvPowerBound (X := X) K (fun _ x _ => (m x.val.val)⁻¹) := by
    refine ⟨max D 0,le_max_right _ _,0,?_⟩
    intro t ht ht1 x z hz
    simpa only [pow_zero,div_one] using (hD _ x.property).trans (le_max_left _ _)
  intro n
  have hsum : EdgeHigherInvPowerBound K (fun t (x : X) z =>
      ∑i∈Finset.range (n+1),(n.choose i:ℝ)*iteratedDeriv i m z*
        iteratedDeriv (n-i) (fun y => p (t:ℝ) y x.val.val) z) := by
    apply EdgeHigherInvPowerBound.finset_sum
    intro i hi
    have hcoef : ContinuousOn (fun z => (n.choose i:ℝ)*iteratedDeriv i m z) K :=
      continuousOn_const.mul ((edgeHigher_continuousOn_iteratedDeriv R.isOpen hm i).mono hKI)
    exact (EdgeHigherInvPowerBound.of_continuousOn isCompact_Icc _ hcoef).mul (hsource (n-i))
  apply (hinv.mul hsum).congr
  intro t ht ht1 x z hz
  have htR : 0<(t:ℝ) := NNReal.coe_pos.mpr ht
  have hmx : m x.val.val≠0 := (R.speedDensity_pos hk x.val.property).ne'
  have he : EqOn (p (t:ℝ) x.val.val)
      (fun y => m y*p (t:ℝ) y x.val.val/m x.val.val) I := by
    intro y hy
    apply (eq_div_iff hmx).mpr
    have he := (actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.2.2 x.val ⟨y,hy⟩
    simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe,mul_comm] using he
  have hp : ContDiffOn ℝ ∞ (fun y => p (t:ℝ) y x.val.val) I := by
    simpa only [iteratedDeriv_zero] using actualLifetimeRegularDensityReal_timeJet_contDiffOn_start
      F R hNull hc hk ha hb 0 x.val htR
  have hmn : ContDiffAt ℝ n m z := (hm.contDiffAt (R.isOpen.mem_nhds (hKI hz))).of_le (by simp)
  have hpn : ContDiffAt ℝ n (fun y => p (t:ℝ) y x.val.val) z :=
    (hp.contDiffAt (R.isOpen.mem_nhds (hKI hz))).of_le (by simp)
  rw [he.iteratedDeriv_of_isOpen R.isOpen n (hKI hz),iteratedDeriv_div_const,
    iteratedDeriv_fun_mul hmn hpn]
  ring

/-- Unpacked source-facing terminal derivative bound, uniformly over the
whole compact square and all positive times at most one. -/
theorem actualLifetimeRegularDensity_terminalDeriv_local_invPower_bound
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {l v w u : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I) (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∃ d : ℕ,∀ t : ℝ≥0,0<t → t≤1 →
      ∀x y : I,x.val∈Icc v w → y.val∈Icc v w →
        |iteratedDeriv n (actualLifetimeRegularDensity F R hNull hc hk t x.val) y.val|≤C/(t:ℝ)^d := by
  obtain ⟨C,hC,d,hbnd⟩ := actualLifetimeRegularDensityReal_terminalJets_invPowerBound
    F R hNull hc hk ha hb hlv hvw hwu hJ n
  refine ⟨C,hC,d,?_⟩
  intro t ht ht1 x y hx hy
  have he : p (t:ℝ) x.val=actualLifetimeRegularDensity F R hNull hc hk t x.val := by
    funext z
    simp only [actualLifetimeRegularDensityReal,Real.toNNReal_coe]
  have hh := hbnd t ht ht1 ⟨x,hx⟩ y.val hy
  change ‖iteratedDeriv n (p (t:ℝ) x.val) y.val‖≤_ at hh
  rwa [he,Real.norm_eq_abs] at hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
