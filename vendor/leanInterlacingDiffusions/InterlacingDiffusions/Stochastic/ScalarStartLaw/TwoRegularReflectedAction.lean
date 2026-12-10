module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedSpeedSymmetry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology BoundedContinuousFunction
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

include hNull hb in
/-- At all nonnegative times the actual two-wall scalar action on bounded
continuous tests is jointly continuous in time and the physical start. -/
theorem reflectedAction_continuous_joint (g : ℝ →ᵇ ℝ) :
    Continuous (fun q : ℝ≥0 × Icc l u => F.reflectedAction hlu g q.1 q.2) := by
  have hIntegral (t : ℝ≥0) (x : Icc l u) :
      F.reflectedAction hlu g t x = ∫ ω, g ((F.reflected x).path t ω) ∂P := by
    rw [reflectedAction, Real.toNNReal_coe, projIcc_of_mem hlu.le x.property]
    rw [← integral_map_of_stronglyMeasurable continuous_subtype_val.measurable
      g.continuous.stronglyMeasurable, F.map_reflectedTimeLaw_coe hlu]
    exact integral_map_of_stronglyMeasurable
      (((F.reflected x).path_adapted t).mono (ℱ.le t)).measurable g.continuous.stronglyMeasurable
  simp_rw [hIntegral]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hq
  let t := q.1
  let x := q.2
  let ts (n : ℕ) := (qs n).1
  let xs (n : ℕ) := (qs n).2
  have ht : Tendsto ts atTop (𝓝 t) := (continuous_fst.tendsto q).comp hq
  have hx : Tendsto xs atTop (𝓝 x) := (continuous_snd.tendsto q).comp hq
  let T := t + 1
  have htT : t < T := lt_add_of_pos_right _ (by norm_num)
  have hGap := F.reflectedPath_gap_tendstoInMeasure_of_start hlu hNull Lb hb xs x hx ts T
  let Z := (F.reflected x).path
  have hZc : ∀ᵐ ω ∂P, Continuous (fun s => Z s ω) :=
    ((F.reflected x).path_regular E.regular (mem_univ _) (by linarith) hlu (by linarith)
      (subset_univ _)).mono fun _ h => h.1
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hAe⟩ := (hGap.comp hns).exists_seq_tendsto_ae'
  refine ⟨ms, ?_⟩
  let j (n : ℕ) := ns (ms n)
  have hj : Tendsto j atTop atTop := hns.comp hms
  change Tendsto (fun n => ∫ ω, g ((F.reflected (xs (j n))).path (ts (j n)) ω) ∂P)
    atTop (𝓝 (∫ ω, g (Z t ω) ∂P))
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun n => ?_)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => g.norm_coe_le_norm _) ?_
  · exact (g.continuous.measurable.comp
      (((F.reflected (xs (j n))).path_adapted (ts (j n))).mono
        (ℱ.le _)).measurable).aestronglyMeasurable
  · filter_upwards [hAe, hZc] with ω hG hCont
    have hGap' : Tendsto (fun n => (F.reflected (xs (j n))).path (ts (j n)) ω -
        Z (ts (j n)) ω) atTop (𝓝 0) := by
      apply hG.congr'
      filter_upwards [(ht.comp hj).eventually (Iio_mem_nhds htT)] with n hn
      change (F.reflected (xs (j n))).path (min (ts (j n)) T) ω -
          Z (min (ts (j n)) T) ω = _
      change ts (j n) < T at hn
      rw [min_eq_left hn.le]
    have hY := (hCont.tendsto t).comp (ht.comp hj)
    have hXi : Tendsto (fun n => (F.reflected (xs (j n))).path (ts (j n)) ω)
        atTop (𝓝 (Z t ω)) := by
      simpa only [sub_add_cancel, zero_add, Function.comp_def] using hGap'.add hY
    exact (g.continuous.tendsto (Z t ω)).comp hXi

include hNull hb in
/-- The projected actual action is jointly continuous in time and the
ambient start. Its restriction is the original closed interval action. -/
theorem reflectedAction_continuous_ambient (g : ℝ →ᵇ ℝ) :
    Continuous (fun q : ℝ≥0 × ℝ => F.reflectedAction hlu g q.1 q.2) := by
  have hc : Continuous (fun q : ℝ≥0 × ℝ => (q.1, projIcc l u hlu.le q.2)) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  refine ((F.reflectedAction_continuous_joint hlu hNull Lb hb g).comp hc).congr ?_
  intro q
  simp only [Function.comp_apply, reflectedAction]
  rw [projIcc_of_mem hlu.le (projIcc l u hlu.le q.2).property]

/-- Package the actual action at a deterministic time as a resolvent test. -/
def reflectedActionTest (g : ℝ →ᵇ ℝ) (t : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => F.reflectedAction hlu g t x,
      (F.reflectedAction_continuous_ambient hlu hNull Lb hb g).comp
        (continuous_const.prodMk continuous_id)⟩
    (‖g‖ + ‖g‖) (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add
      (F.reflectedAction_norm_le hlu g t x) (F.reflectedAction_norm_le hlu g t y)))

/-- The bounded continuous scalar test composition is the actual
closed-interval Chapman–Kolmogorov identity, including wall starts. -/
theorem reflectedActionTest_add (g : ℝ →ᵇ ℝ) (s t : ℝ≥0) (x : ℝ) :
    F.reflectedAction hlu (F.reflectedActionTest hlu hNull Lb hb g t) s x =
      F.reflectedAction hlu g ((s+t : ℝ≥0) : ℝ) x := by
  let K := F.reflectedTimeKernel hlu hNull Lb hb
  let p := projIcc l u hlu.le x
  let (r : ℝ≥0) : IsMarkovKernel (K r) := F.reflectedTimeKernel_isMarkov hlu hNull Lb hb r
  have hSum : K (s+t) p = (K s p).bind (K t) := by
    have h := congrArg (fun (κ : Kernel (Icc l u) (Icc l u)) => κ p)
      (F.reflectedTimeKernel_add hlu hNull Lb hb s t)
    simpa only [Kernel.comp_apply] using h
  unfold reflectedAction
  simp only [Real.toNNReal_coe]
  change (∫ y : Icc l u, F.reflectedAction hlu g t y ∂K s p) =
    ∫ y : Icc l u, g y.val ∂K (s+t) p
  rw [hSum]
  let G (y : Icc l u) : ℝ := g y.val
  change (∫ y : Icc l u, F.reflectedAction hlu g t y ∂K s p) =
    ∫ y, G y ∂(K s p).bind (K t)
  rw [integral_bind_finiteKernel_bounded (K s p) (K t) G
    (g.continuous.measurable.comp measurable_subtype_coe) ‖g‖ (fun y => g.norm_coe_le_norm y.val)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change F.reflectedAction hlu g t y = ∫ z, G z ∂K t y
    rw [reflectedAction, Real.toNNReal_coe, projIcc_of_mem hlu.le y.property]
    rfl

include hNull hb in
/-- The normalized discounted action at each positive rate has the
original closed-interval Neumann profile. The resolvent source is the
actual positive-time scalar action at the base time. -/
theorem exists_reflectedAction_normalizedProfile (g : ℝ →ᵇ ℝ) (t : ℝ≥0)
    {rate : ℝ} (hRate : 0 < rate) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      deriv v l = 0 ∧ deriv v u = 0 ∧
      ∀ x ∈ Icc l u,
        v x = rate * (∫ r, F.reflectedAction hlu g ((r.toNNReal+t : ℝ≥0) : ℝ) x
          ∂scalarResolventTimeMeasure rate) ∧
        scalarDiffusionGenerator a b v x = rate * (v x - F.reflectedAction hlu g t x) := by
  let G := F.reflectedActionTest hlu hNull Lb hb g t
  obtain ⟨u₀, hu₀, hL, hU, hProfile⟩ := F.exists_reflectedAction_neumannProfile hlu G hRate
  let v := fun x => rate * u₀ x
  have hv : ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) := contDiffOn_const.mul hu₀
  have hDerivative : ∀ x ∈ Ioo (l-1) (u+1), deriv v x = rate * deriv u₀ x := by
    intro x hx
    exact (((hu₀.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.const_mul rate).deriv
  have hL' : l ∈ Ioo (l-1) (u+1) := ⟨by linarith, by linarith⟩
  have hU' : u ∈ Ioo (l-1) (u+1) := ⟨by linarith, by linarith⟩
  refine ⟨v, hv, by rw [hDerivative _ hL', hL, mul_zero],
    by rw [hDerivative _ hU', hU, mul_zero], ?_⟩
  intro x hx
  have hx' : x ∈ Ioo (l-1) (u+1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hvx, hGen⟩ := hProfile x hx
  refine ⟨?_, ?_⟩
  · unfold v
    rw [← hvx]
    congr 1
    simp only [integral_scalarResolventTimeMeasure]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hR : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (le_of_lt hr)
    have h := F.reflectedActionTest_add hlu hNull Lb hb g r.toNNReal t x
    rw [hR] at h
    exact congrArg (fun z => Real.exp (-rate*r) * z) h
  · have hSecond : deriv (deriv v) x = rate * deriv (deriv u₀) x := by
      have hEq : deriv v =ᶠ[𝓝 x] fun y => rate * deriv u₀ y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
        exact hDerivative y hy
      have hCont := (hu₀.contDiffAt (isOpen_Ioo.mem_nhds hx')).derivWithin (m := 1) (by norm_num)
      exact hEq.deriv_eq.trans
        ((hCont.differentiableAt (by norm_num)).hasDerivAt.const_mul rate).deriv
    change rate * u₀ x - scalarDiffusionGenerator a b u₀ x =
      F.reflectedAction hlu g t x at hGen
    rw [scalarDiffusionGenerator, hDerivative _ hx', hSecond]
    unfold scalarDiffusionGenerator at hGen
    change a x * (rate * deriv (deriv u₀) x) + b x * (rate * deriv u₀ x) =
      rate * (rate * u₀ x - F.reflectedAction hlu g t x)
    linear_combination -rate * hGen

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
