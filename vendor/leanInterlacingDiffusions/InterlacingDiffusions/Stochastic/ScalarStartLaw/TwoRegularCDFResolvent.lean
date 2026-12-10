module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedGraph
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RealKernelGraphBounds
public import InterlacingDiffusions.Analysis.TwoRegularCDFGraphReadout

/-! The genuine two-wall primal cumulative satisfies closed-interval graph
approximation by classical Neumann profiles. An earlier positive-time
CDF slice is the bounded continuous resolvent test. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "U" => (fun (t : ℝ) x y => F.reflectedClosedRealCDF hlu (Real.toNNReal t) x y)

/-- A genuine CDF value is bounded by one, including at projected starts. -/
theorem reflectedClosedRealCDF_norm_le (t : ℝ≥0) (x y : ℝ) :
    ‖F.reflectedClosedRealCDF hlu t x y‖ ≤ 1 := by
  unfold reflectedClosedRealCDF reflectedRealCDF
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hm : Measurable ((F.reflected (projIcc l u hlu.le x)).path t) :=
    (((F.reflected (projIcc l u hlu.le x)).path_adapted t).mono (ℱ.le t)).measurable
  rw [Measure.real_def,Measure.map_apply hm measurableSet_Iic]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))

include hNull hb in
/-- At an earlier positive time the actual CDF is a bounded continuous
spatial test for the true reflected semigroup. -/
def reflectedCDFTest {t : ℝ≥0} (ht : 0 < t) (y : ℝ) : ℝ →ᵇ ℝ := by
  have hc : Continuous (fun x : ℝ => F.reflectedClosedRealCDF hlu t x y) := by
    let f (x : ℝ) : ℝ × ℝ × ℝ := (t, x, y)
    have hf : Continuous f := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have h := (F.reflectedClosedRealCDF_joint_continuousOn hlu hNull Lb hb).comp hf.continuousOn
      (s := univ) (fun _ _ => ⟨NNReal.coe_pos.mpr ht,mem_univ _,mem_univ _⟩)
    simpa only [continuousOn_univ,Function.comp_def,f,Real.toNNReal_coe] using h
  exact BoundedContinuousFunction.mkOfBound ⟨_,hc⟩ 2 (fun x z =>
    (dist_le_norm_add_norm _ _).trans (by
      change ‖F.reflectedClosedRealCDF hlu t x y‖ + ‖F.reflectedClosedRealCDF hlu t z y‖ ≤ 2
      linarith [F.reflectedClosedRealCDF_norm_le hlu t x y,
        F.reflectedClosedRealCDF_norm_le hlu t z y]))

@[simp] theorem reflectedCDFTest_apply {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    F.reflectedCDFTest hlu hNull Lb hb ht y x = F.reflectedClosedRealCDF hlu t x y := by
  unfold reflectedCDFTest
  rfl

/-- Acting on the earlier CDF test is the actual CDF at the sum of the two
elapsed times. This is Chapman–Kolmogorov for the physical path laws. -/
theorem reflectedAction_CDFTest_add {t : ℝ≥0} (ht : 0 < t) (s : ℝ≥0) (x y : ℝ) :
    F.reflectedAction hlu (F.reflectedCDFTest hlu hNull Lb hb ht y) s x =
      F.reflectedClosedRealCDF hlu (s+t) x y := by
  let g (z : ℝ) : ℝ := (Iic y).indicator (fun _ => (1 : ℝ)) z
  have hg (w : ℝ) : (∫ z, g z ∂K t w) = (K t w).real (Iic y) :=
    integral_indicator_one measurableSet_Iic
  rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb _ s x,
    F.reflectedClosedRealCDF_eq_ambientReflectedTimeKernel hlu hNull Lb hb]
  have he : (∫ z, g z ∂K (s+t) x) = (K (s+t) x).real (Iic y) :=
    integral_indicator_one measurableSet_Iic
  rw [← he, F.ambientReflectedTimeKernel_add hlu hNull Lb hb]
  have hI : Integrable g ((K t ∘ₖ K s) x) :=
    (integrable_const (μ := ((K t ∘ₖ K s) x)) (1 : ℝ)).indicator measurableSet_Iic
  rw [Kernel.integral_comp hI]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change F.reflectedCDFTest hlu hNull Lb hb ht y w = ∫ z, g z ∂K t w
    rw [reflectedCDFTest_apply,hg,F.reflectedClosedRealCDF_eq_ambientReflectedTimeKernel hlu hNull Lb hb]

include R hNull hb in
/-- A bounded continuous test and its physical time derivative are limits
of classical two-wall Neumann profiles in the original speed graph norm. -/
theorem reflectedAction_exists_graph_profiles (g : ℝ →ᵇ ℝ)
    {t : ℝ≥0} (ht : 0 < t) (dt : ℝ → ℝ)
    (hDt : ∀ x ∈ Icc l u,
      HasDerivAt (fun r => F.reflectedAction hlu g r x) (dt x) (t : ℝ)) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧
        deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      (∀ n, MemLp (v n) 2 ν ∧ MemLp (scalarDiffusionGenerator a b (v n)) 2 ν) ∧
      MemLp (fun x => F.reflectedAction hlu g t x) 2 ν ∧ MemLp dt 2 ν ∧
      Tendsto (fun n => (eLpNorm (v n - fun x => F.reflectedAction hlu g t x) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - dt) 2 ν).toReal)
        atTop (𝓝 0) := by
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let gC (x : ℝ) : ℂ := (g x : ℂ)
  have hgM : MemLp gC 2 ν := by
    refine (memLp_top_of_bound (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable ‖g‖ ?_).mono_exponent le_top
    exact ae_of_all _ fun x => by
      change ‖(g x : ℂ)‖ ≤ ‖g‖
      rw [Complex.norm_real]
      exact g.norm_coe_le_norm _
  let f := hgM.toLp gC
  have hf : (fun x => f x) =ᵐ[ν] fun x => (g x : ℂ) := hgM.coeFn_toLp
  let eps (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have heps (n : ℕ) : 0 < eps n := by unfold eps; positivity
  have hArg : Tendsto eps atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall heps
  let V₀ (ε : ℝ) : H := ε⁻¹ • ∫ r in Ioi (0 : ℝ),
      Real.exp (-(ε⁻¹*r)) • (S (r.toNNReal+t) f)
  let V (n : ℕ) := V₀ (eps n)
  let W (n : ℕ) : H := (eps n)⁻¹ • (V n - S t f)
  let Vlim := S t f
  let Wlim := (deriv T (t : ℝ)) f
  have hVW : Tendsto (fun n => (V n,W n)) atTop (𝓝 (Vlim,Wlim)) :=
    (F.reflectedL2Operator_tendsto_graph hlu hNull Lb hb R f t ht).comp hArg
  have hProfiles (n : ℕ) := F.reflectedL2Operator_graph_pair_ae hlu hNull Lb hb R g f hf t
    (inv_pos.mpr (heps n))
  choose v hv hvl hvu hProfile hV hW using hProfiles
  have hVrep (n : ℕ) : (fun x => V n x) =ᵐ[ν] fun x => (v n x : ℂ) := by
    simpa only [V,V₀,neg_mul] using hV n
  have hWrep (n : ℕ) : (fun x => W n x) =ᵐ[ν]
      fun x => (scalarDiffusionGenerator a b (v n) x : ℂ) := by
    simpa only [W,V,V₀,neg_mul] using hW n
  let A (r x : ℝ) := F.reflectedAction hlu g r x
  have hVD (n : ℕ) (x : ℝ) (hx : x ∈ Icc l u) :
      v n x = (eps n)⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-(eps n)⁻¹ * r) * A (t+r) x := by
    rw [(hProfile n x hx).1,integral_scalarResolventTimeMeasure]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change Real.exp (-(eps n)⁻¹*r) * A (((r.toNNReal+t : ℝ≥0) : ℝ)) x =
      Real.exp (-(eps n)⁻¹*r) * A (t+r) x
    rw [NNReal.coe_add,Real.coe_toNNReal _ (le_of_lt hr),add_comm r (t : ℝ)]
  have hLD (n : ℕ) (x : ℝ) (hx : x ∈ Icc l u) :
      scalarDiffusionGenerator a b (v n) x = (eps n)⁻¹ * (v n x - A t x) :=
    (hProfile n x hx).2
  have hPoint (x : ℝ) (hx : x ∈ Icc l u) :
      Tendsto (fun n => (v n x,scalarDiffusionGenerator a b (v n) x)) atTop (𝓝 (A t x,dt x)) := by
    have hd := tendsto_normalizedDiscountedAverage_graph
      (F.reflectedAction_continuous_time hlu g x) (hDt x hx)
      (fun r => F.reflectedAction_norm_le hlu g r x)
    have h := hd.comp hArg
    let j (n : ℕ) := (eps n)⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-(eps n)⁻¹*r) * A (t+r) x
    have h' : Tendsto (fun n => (j n, (eps n)⁻¹ * (j n - A t x))) atTop (𝓝 (A t x,dt x)) := by
      simpa only [Function.comp_def, smul_eq_mul, ← neg_mul, j, A] using h
    refine h'.congr (fun n => ?_)
    rw [show j n = v n x from (hVD n x hx).symm, ← hLD n x hx]
  have hPhys : ∀ᵐ x ∂ν, x ∈ Icc l u := by
    have hI : ∀ᵐ x ∂ν, x ∈ Ioo l u :=
      ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
    exact hI.mono fun _ hx => Ioo_subset_Icc_self hx
  have hVlim : (fun x => Vlim x) =ᵐ[ν] fun x => (F.reflectedAction hlu g t x : ℂ) := by
    apply ae_eq_of_L2_tendsto_and_rep_tendsto V Vlim _ _ hVW.fst_nhds hVrep
    exact hPhys.mono fun x hx => (Complex.continuous_ofReal.tendsto _).comp (hPoint x hx).fst_nhds
  have hWlim : (fun x => Wlim x) =ᵐ[ν] fun x => (dt x : ℂ) := by
    apply ae_eq_of_L2_tendsto_and_rep_tendsto W Wlim _ _ hVW.snd_nhds hWrep
    exact hPhys.mono fun x hx => (Complex.continuous_ofReal.tendsto _).comp (hPoint x hx).snd_nhds
  have hU := (real_memLp_and_norm_of_complex_rep Vlim _ hVlim).1
  have hD := (real_memLp_and_norm_of_complex_rep Wlim _ hWlim).1
  have hVN (n : ℕ) : (eLpNorm (v n - fun x => F.reflectedAction hlu g t x) 2 ν).toReal = ‖V n - Vlim‖ := by
    apply (real_memLp_and_norm_of_complex_rep (V n - Vlim) _ ?_).2
    filter_upwards [Lp.coeFn_sub (V n) Vlim,hVrep n,hVlim] with x h xV xLim
    change (V n - Vlim) x = ((v n x - F.reflectedAction hlu g t x : ℝ) : ℂ)
    rw [h,Pi.sub_apply,xV,xLim,Complex.ofReal_sub]
  have hWN (n : ℕ) : (eLpNorm (scalarDiffusionGenerator a b (v n) - dt) 2 ν).toReal = ‖W n - Wlim‖ := by
    apply (real_memLp_and_norm_of_complex_rep (W n - Wlim) _ ?_).2
    filter_upwards [Lp.coeFn_sub (W n) Wlim,hWrep n,hWlim] with x h xV xLim
    change (W n - Wlim) x = ((scalarDiffusionGenerator a b (v n) x - dt x : ℝ) : ℂ)
    rw [h,Pi.sub_apply,xV,xLim,Complex.ofReal_sub]
  refine ⟨v,fun n => ⟨hv n,hvl n,hvu n⟩,fun n => ⟨
    (real_memLp_and_norm_of_complex_rep (V n) _ (hVrep n)).1,
    (real_memLp_and_norm_of_complex_rep (W n) _ (hWrep n)).1⟩,hU,hD,?_,?_⟩
  · simp_rw [hVN]
    simpa only [sub_self,norm_zero] using (hVW.fst_nhds.sub_const Vlim).norm
  · simp_rw [hWN]
    simpa only [sub_self,norm_zero] using (hVW.snd_nhds.sub_const Wlim).norm

/-- Real-time form of Chapman–Kolmogorov for a positive earlier CDF test. -/
theorem reflectedAction_CDFTest_add_real {t : ℝ≥0} (ht : 0 < t) {r : ℝ}
    (hr : 0 ≤ r) (x y : ℝ) :
    F.reflectedAction hlu (F.reflectedCDFTest hlu hNull Lb hb ht y) r x = U (r+t) x y := by
  have hC := F.reflectedAction_CDFTest_add hlu hNull Lb hb ht r.toNNReal x y
  have h₁ : F.reflectedAction hlu (F.reflectedCDFTest hlu hNull Lb hb ht y) (r.toNNReal : ℝ) x =
      F.reflectedAction hlu (F.reflectedCDFTest hlu hNull Lb hb ht y) r x := by
    rw [Real.coe_toNNReal _ hr]
  have h₂ : r.toNNReal+t = (r+(t : ℝ)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ (add_nonneg hr t.coe_nonneg)]
  rw [h₁,h₂] at hC
  exact hC

include R hNull hb in
/-- The actual closed CDF and its genuine time derivative are limits of
one sequence of classical two-wall Neumann profiles in speed graph norm. -/
theorem reflectedClosedRealCDF_exists_graph_profiles
    {t : ℝ} (ht : 0 < t) (y : ℝ) (dt : ℝ → ℝ)
    (hDt : ∀ x ∈ Icc l u, HasDerivAt (fun r => U r x y) (dt x) t) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧
        deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      (∀ n, MemLp (v n) 2 ν ∧ MemLp (scalarDiffusionGenerator a b (v n)) 2 ν) ∧
      MemLp (fun x => U t x y) 2 ν ∧ MemLp dt 2 ν ∧
      Tendsto (fun n => (eLpNorm (v n - fun x => U t x y) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - dt) 2 ν).toReal)
        atTop (𝓝 0) := by
  let s : ℝ≥0 := (t/2).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (half_pos ht)
  have hsReal : (s : ℝ) = t/2 := Real.coe_toNNReal _ (half_pos ht).le
  have hs2 : (s : ℝ)+(s : ℝ) = t := by rw [hsReal]; ring
  let g := F.reflectedCDFTest hlu hNull Lb hb hs y
  have hEq (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : F.reflectedAction hlu g r x = U (r+s) x y :=
    F.reflectedAction_CDFTest_add_real hlu hNull Lb hb hs hr x y
  have hAt : (fun x => F.reflectedAction hlu g (s : ℝ) x) = (fun x => U t x y) := by
    funext x
    rw [hEq _ s.coe_nonneg x,hs2]
  have hd (x : ℝ) (hx : x ∈ Icc l u) :
      HasDerivAt (fun r => F.reflectedAction hlu g r x) (dt x) (s : ℝ) := by
    have hShift : HasDerivAt (fun r : ℝ => r+s) 1 (s : ℝ) := (hasDerivAt_id _).add_const _
    have h₁ : HasDerivAt (fun r => U (r+s) x y) (dt x) (s : ℝ) := by
      simpa only [Function.comp_def,mul_one] using (hDt x hx).comp_of_eq (s : ℝ) hShift hs2.symm
    apply h₁.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (NNReal.coe_pos.mpr hs)] with r hr
    exact hEq r (le_of_lt hr) x
  simpa only [hAt] using F.reflectedAction_exists_graph_profiles hlu hNull Lb hb R g hs dt hd

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
