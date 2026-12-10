module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAveragePoisson
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Actual scalar actions of polynomially bounded terminal tests. The
bounded approximations converge uniformly on bounded start/time sets. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Clip the value of a terminal payoff at the two symmetric levels. -/
def edgePayoffClip (n : ℕ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  max (-((n : ℝ)+1)) (min ((n : ℝ)+1) (g z))

theorem measurable_edgePayoffClip (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (edgePayoffClip n g) :=
  measurable_const.max (measurable_const.min hg)

theorem norm_edgePayoffClip_le (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :
    ‖edgePayoffClip n g z‖ ≤ (n : ℝ)+1 := by
  rw [Real.norm_eq_abs,abs_le]
  have hN : 0 ≤ (n : ℝ)+1 := by positivity
  exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hN).trans hN) (min_le_left _ _)⟩

theorem norm_edgePayoffClip_le_norm (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :
    ‖edgePayoffClip n g z‖ ≤ ‖g z‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  unfold edgePayoffClip
  have hN : 0 ≤ (n : ℝ)+1 := by positivity
  exact ⟨le_trans (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hN) (neg_abs_le _))
    (le_max_right _ _), max_le ((neg_nonpos.mpr hN).trans (abs_nonneg _))
    ((min_le_right _ _).trans (le_abs_self _))⟩

private theorem norm_edgePayoffClip_sub_le (n : ℕ) (g : ℝ → ℝ) (z : ℝ) :
    ‖edgePayoffClip n g z - g z‖ ≤ ‖g z‖^2 / ((n : ℝ)+1) := by
  let N : ℝ := (n : ℝ)+1
  have hN : 0 < N := by dsimp only [N]; positivity
  have h := norm_edgePayoffClip_le n g z
  have h₁ := norm_edgePayoffClip_le_norm n g z
  have hDiff : ‖edgePayoffClip n g z - g z‖ ≤ ‖g z‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    change -|g z| ≤ max (-N) (min N (g z)) - g z ∧
      max (-N) (min N (g z)) - g z ≤ |g z|
    by_cases hL : g z < -N
    · rw [min_eq_right (by linarith),max_eq_left hL.le,abs_of_neg (by linarith)]
      constructor <;> linarith
    · by_cases hU : N < g z
      · rw [min_eq_left hU.le,max_eq_right (by linarith),abs_of_pos (by linarith)]
        constructor <;> linarith
      · rw [min_eq_right (le_of_not_gt hU),max_eq_right (le_of_not_gt hL),sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  by_cases hSmall : ‖g z‖ ≤ N
  · rw [Real.norm_eq_abs,abs_le] at hSmall
    have hEq : edgePayoffClip n g z = g z := by
      change max (-N) (min N (g z)) = _
      rw [min_eq_right hSmall.2,max_eq_right hSmall.1]
    rw [hEq,sub_self,norm_zero]
    positivity
  · refine hDiff.trans ((le_div_iff₀ hN).mpr ?_)
    simpa only [pow_two] using
      mul_le_mul_of_nonneg_left (le_of_not_ge hSmall) (norm_nonneg (g z))

private theorem edgeEvenMomentTest_sq_le (d : ℕ) (z : ℝ) :
    edgeEvenMomentTest d z ^ 2 ≤ 2 * edgeEvenMomentTest (2*d+1) z := by
  have hpow : z^(2*((2*d+1)+1)) = (z^(2*(d+1)))^2 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold edgeEvenMomentTest
  rw [hpow]
  nlinarith only [sq_nonneg (z^(2*(d+1))-1)]

private theorem measurable_edgeTimeIntegral {u : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (s t : ℝ) :
    Measurable (fun x => ∫ r in Ioc s t, u r x) :=
  (hu.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc s t))).measurable

private theorem measurable_edgeTimeSlice {u : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (r : ℝ) : Measurable (u r) :=
  hu.comp ((measurable_const (a := r)).prodMk measurable_id)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    {A B₀ : ℝ} (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (ha : ∀ z ∈ I, a z ≤ A*(1+z^2)) (hb : ∀ z ∈ I, |b z| ≤ B₀*(1+|z|))

namespace LifetimeScalarKernelFamily

/-- The literal scalar semigroup action on a real terminal test. -/
def edgeScalarAction (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z, g z ∂F.realTimeKernel R t.toNNReal x

theorem measurable_edgeScalarAction {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (F.edgeScalarAction R g)) :=
  ((hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable).comp
    (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))

include hA hB₀ ha hb in
theorem integrable_realTimeKernel_of_edgeMoment_bound
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) (C : ℝ)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z) (t x : ℝ) :
    Integrable g (F.realTimeKernel R t.toNNReal x) := by
  by_cases hx : x ∈ I
  · rw [show F.realTimeKernel R t.toNNReal x = F.kernel R (⟨x,hx⟩,t.toNNReal) from
      F.realStartKernel_apply_of_mem R (x,t.toNNReal) hx]
    exact ((F.integrable_kernel_evenMoment R hA hB₀ ha hb d ⟨x,hx⟩ t.toNNReal).const_mul C).mono'
      hg.aestronglyMeasurable (ae_of_all _ hG)
  · rw [show F.realTimeKernel R t.toNNReal x = 0 from F.realStartKernel_apply_of_notMem R (x,t.toNNReal) hx]
    exact integrable_zero_measure

include hA hB₀ ha hb in
/-- A uniform bound for actual kernel actions over a bounded range of
starting points and deterministic times, allowing a signed payoff. -/
theorem norm_edgeScalarAction_le_on_bounded
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z)
    {M : ℝ} (hM : 0 ≤ M) (T : ℝ≥0) {t x : ℝ} (ht : t.toNNReal ≤ T) (hx : |x| ≤ M) :
    ‖F.edgeScalarAction R g t x‖ ≤
      C*(1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d*T) := by
  unfold edgeScalarAction
  by_cases hxI : x ∈ I
  · rw [show F.realTimeKernel R t.toNNReal x = F.kernel R (⟨x,hxI⟩,t.toNNReal) from
      F.realStartKernel_apply_of_mem R (x,t.toNNReal) hxI]
    let μ := F.kernel R (⟨x,hxI⟩,t.toNNReal)
    have hgi : Integrable g μ :=
      ((F.integrable_kernel_evenMoment R hA hB₀ ha hb d ⟨x,hxI⟩ t.toNNReal).const_mul C).mono'
        hg.aestronglyMeasurable (ae_of_all _ hG)
    have hLeap := integral_mono hgi.norm
      ((F.integrable_kernel_evenMoment R hA hB₀ ha hb d ⟨x,hxI⟩ t.toNNReal).const_mul C) hG
    rw [integral_const_mul] at hLeap
    apply (norm_integral_le_integral_norm g).trans (hLeap.trans _)
    have he := F.kernel_evenMoment_bound R hA hB₀ ha hb d ⟨x,hxI⟩ t.toNNReal
    change C*(∫ z, edgeEvenMomentTest d z ∂μ) ≤ _
    have hPow : x^(2*(d+1)) ≤ M^(2*(d+1)) := by
      calc
        _ = |x|^(2*(d+1)) := by
          rw [← abs_pow,abs_of_nonneg ((even_two_mul (d+1)).pow_nonneg x)]
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hx _
    have hTime := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (edgeEvenMomentCoeff_nonneg hA hB₀ d))
    have hNonneg := edgeEvenMomentTest_nonneg d x
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul (by dsimp only [edgeEvenMomentTest]; linarith only [hPow]) hTime
        (Real.exp_pos _).le (by positivity))) hC
  · rw [show F.realTimeKernel R t.toNNReal x = 0 from F.realStartKernel_apply_of_notMem R (x,t.toNNReal) hxI,
      integral_zero_measure,norm_zero]
    positivity

include hA hB₀ ha hb in
/-- The squared payoff and the next Lyapunov moment give a uniform
quantitative error bound for clipped actual actions. -/
theorem norm_edgeScalarAction_clip_sub_le
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z)
    {M : ℝ} (hM : 0 ≤ M) (T : ℝ≥0) {t x : ℝ} (ht : t.toNNReal ≤ T) (hx : |x| ≤ M)
    (n : ℕ) :
    ‖F.edgeScalarAction R (edgePayoffClip n g) t x - F.edgeScalarAction R g t x‖ ≤
      (2*C^2*(1+M^(2*((2*d+1)+1)))*Real.exp (edgeEvenMomentCoeff A B₀ (2*d+1)*T))/((n:ℝ)+1) := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hClip : ∀ z, ‖edgePayoffClip n g z‖ ≤ C*edgeEvenMomentTest d z :=
    fun z => (norm_edgePayoffClip_le_norm n g z).trans (hG z)
  have hMe := measurable_edgePayoffClip n hg
  have hi₁ := F.integrable_realTimeKernel_of_edgeMoment_bound R hA hB₀ ha hb hMe d C hClip t x
  have hi₂ := F.integrable_realTimeKernel_of_edgeMoment_bound R hA hB₀ ha hb hg d C hG t x
  have hErr (z : ℝ) : ‖edgePayoffClip n g z - g z‖ ≤
      (2*C^2/N) * edgeEvenMomentTest (2*d+1) z := by
    refine (norm_edgePayoffClip_sub_le n g z).trans ?_
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hG z) 2) hN.le).trans
    rw [mul_pow]
    calc
      _ = C^2/N * edgeEvenMomentTest d z^2 := by ring
      _ ≤ C^2/N * (2*edgeEvenMomentTest (2*d+1) z) :=
        mul_le_mul_of_nonneg_left (edgeEvenMomentTest_sq_le d z) (by positivity)
      _ = (2*C^2/N) * edgeEvenMomentTest (2*d+1) z := by ring
  have h := F.norm_edgeScalarAction_le_on_bounded R hA hB₀ ha hb (hMe.sub hg) (2*d+1)
    (by positivity : 0 ≤ 2*C^2/N) hErr hM T ht hx
  unfold edgeScalarAction at h ⊢
  rw [← integral_sub hi₁ hi₂]
  exact h.trans_eq (by ring)

include hA hB₀ ha hb in
/-- A polynomially bounded Borel terminal test gives a jointly
continuous actual scalar action at positive times and interior starts. -/
theorem continuousOn_edgeScalarAction
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z) :
    ContinuousOn (Function.uncurry (F.edgeScalarAction R g)) (Ioi (0 : ℝ) ×ˢ I) := by
  let D := Ioi (0 : ℝ) ×ˢ I
  let V (n : ℕ) := Function.uncurry (F.edgeScalarAction R (edgePayoffClip n g))
  have hD : IsOpen D := isOpen_Ioi.prod R.isOpen
  apply (show TendstoLocallyUniformlyOn V
      (Function.uncurry (F.edgeScalarAction R g)) atTop D from ?_).continuousOn
    (Frequently.of_forall fun n => F.continuousOn_realTimeKernel_bounded_posTime R hNull
      (edgePayoffClip n g) (measurable_edgePayoffClip n hg) ((n:ℝ)+1) (norm_edgePayoffClip_le n g))
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr
  intro K _ hK
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × ℝ => ‖z‖)
    continuous_norm.continuousOn
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  let T : ℝ≥0 := B.toNNReal
  let D₀ := 2*C^2*(1+B^(2*((2*d+1)+1)))*Real.exp (edgeEvenMomentCoeff A B₀ (2*d+1)*T)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (D₀/ε)
  refine eventually_atTop.mpr ⟨N,fun n hn z hz => ?_⟩
  have hZ : ‖z‖ ≤ B := by
    exact (by simpa only [norm_norm] using hM z hz : ‖z‖ ≤ M).trans (le_max_left _ _)
  have hT : z.1.toNNReal ≤ T := Real.toNNReal_mono (by
    exact (le_abs_self z.1).trans ((norm_fst_le z).trans hZ))
  have hX : |z.2| ≤ B := (norm_snd_le z).trans hZ
  rw [dist_eq_norm, norm_sub_rev]
  refine (F.norm_edgeScalarAction_clip_sub_le R hA hB₀ ha hb hg d hC hG hB T hT hX n).trans_lt ?_
  change D₀/((n:ℝ)+1) < ε
  rw [div_lt_iff₀ (by positivity)]
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith only [he,hn',hε,mul_nonneg hε.le (sub_nonneg.mpr hn')]

include hA hB₀ ha hb in
theorem tendsto_edgeScalarAction_clip
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z) (t x : ℝ) :
    Tendsto (fun n => F.edgeScalarAction R (edgePayoffClip n g) t x) atTop
      (𝓝 (F.edgeScalarAction R g t x)) := by
  let D := 2*C^2*(1+|x|^(2*((2*d+1)+1)))*
    Real.exp (edgeEvenMomentCoeff A B₀ (2*d+1)*t.toNNReal)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (D/ε)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (F.norm_edgeScalarAction_clip_sub_le R hA hB₀ ha hb hg d hC hG
    (abs_nonneg x) t.toNNReal le_rfl le_rfl n).trans_lt ?_
  change D/((n:ℝ)+1) < ε
  rw [div_lt_iff₀ (by positivity)]
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith only [he,hn',hε,mul_nonneg hε.le (sub_nonneg.mpr hn')]

include hA hB₀ ha hb in
set_option maxHeartbeats 900000 in
/-- Passing the bounded weak time-average identity to polynomial terminal
tests uses only even moments on the compact supports of the spatial tests. -/
theorem weak_generator_edgeScalarAction_timeAverage
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z)
    {s t : ℝ≥0} (hst : s ≤ t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    let μ := scalarSpeedMeasure a b I c k
    let u := F.edgeScalarAction R g
    (∫ x, scalarDiffusionGenerator a b f x * (∫ r in Ioc (s : ℝ) (t : ℝ), u r x) ∂μ) =
      ∫ x, f x * (u t x-u s x) ∂μ := by
  let μ := scalarSpeedMeasure a b I c k
  let J := Ioc (s : ℝ) (t : ℝ)
  let u := F.edgeScalarAction R g
  let U (n : ℕ) := F.edgeScalarAction R (edgePayoffClip n g)
  let Lf := scalarDiffusionGenerator a b f
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  let D := C*(1+M₀^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d*t)
  have hbnd (n : ℕ) {x r : ℝ} (hx : x ∈ tsupport f) (hr : r ≤ t) : ‖U n r x‖ ≤ D :=
    F.norm_edgeScalarAction_le_on_bounded R hA hB₀ ha hb (measurable_edgePayoffClip n hg)
      d hC (fun z => (norm_edgePayoffClip_le_norm n g z).trans (hG z)) hM₀ t
      (by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hr)
      ((hM x hx).trans (le_max_left _ _))
  have hMeas (n : ℕ) : Measurable (fun p : ℝ × ℝ => U n p.1 p.2) :=
    F.measurable_edgeScalarAction R (measurable_edgePayoffClip n hg)
  have hConv (r x : ℝ) := F.tendsto_edgeScalarAction_clip R hA hB₀ ha hb hg d hC hG r x
  have hAvg (x : ℝ) (hx : x ∈ tsupport f) :
      Tendsto (fun n => ∫ r in J, U n r x) atTop (𝓝 (∫ r in J, u r x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D)
    · exact fun n => ((hMeas n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbnd n hx hr.2
    · exact ae_of_all _ fun r => hConv r x
  have hAvgBnd (n : ℕ) (x : ℝ) (hx : x ∈ tsupport f) :
      ‖∫ r in J, U n r x‖ ≤ D * volume.real J := by
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    exact fun _ hr => hbnd n hx hr.2
  obtain ⟨hLf,hLfK,hLfKI⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  have hZero (x : ℝ) (hx : x ∉ tsupport f) : Lf x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hLfKI h))
  have hLeft : Tendsto (fun n => ∫ x, Lf x * (∫ r in J, U n r x) ∂μ) atTop
      (𝓝 (∫ x, Lf x * (∫ r in J, u r x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖Lf x‖ * (D * volume.real J))
    · intro n
      have hAvgMeas : Measurable (fun x => ∫ r in J, U n r x) :=
        measurable_edgeTimeIntegral (u := U n) (hMeas n) s t
      exact (hLf.measurable.mul hAvgMeas).aestronglyMeasurable
    · exact ((integrable_scalarSpeedMeasure_compactSupport R hc hk hLf hLfK (hLfKI.trans hKI)).norm).mul_const _
    · intro n
      apply ae_of_all
      intro x
      rw [norm_mul]
      by_cases hx : x ∈ tsupport f
      · exact mul_le_mul_of_nonneg_left (hAvgBnd n x hx) (norm_nonneg _)
      · simp only [hZero x hx,norm_zero,zero_mul,le_refl]
    · apply ae_of_all
      intro x
      by_cases hx : x ∈ tsupport f
      · exact tendsto_const_nhds.mul (hAvg x hx)
      · simpa only [hZero x hx,zero_mul]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hRight : Tendsto (fun n => ∫ x, f x * (U n t x-U n s x) ∂μ) atTop
      (𝓝 (∫ x, f x * (u t x-u s x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * (D+D))
    · intro n
      have hr := measurable_edgeTimeSlice (u := U n) (hMeas n)
      exact (hf.continuous.measurable.mul ((hr t).sub (hr s))).aestronglyMeasurable
    · exact ((integrable_scalarSpeedMeasure_compactSupport R hc hk hf.continuous hK hKI).norm).mul_const _
    · intro n
      apply ae_of_all
      intro x
      rw [norm_mul]
      by_cases hx : x ∈ tsupport f
      · exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hbnd n hx le_rfl) (hbnd n hx (NNReal.coe_le_coe.mpr hst)))) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_mul,zero_mul]
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul ((hConv t x).sub (hConv s x))
  refine tendsto_nhds_unique hLeft (hRight.congr fun n => ?_)
  simpa only [U,Lf,J,μ,edgeScalarAction,Real.toNNReal_coe] using
    (F.weak_generator_timeAverage R (fun N _ hN => hNull N hN) hc hk f hf hK hKI
      (edgePayoffClip n g) (measurable_edgePayoffClip n hg) ((n:ℝ)+1) (by positivity)
      (norm_edgePayoffClip_le n g) hst).symm

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
