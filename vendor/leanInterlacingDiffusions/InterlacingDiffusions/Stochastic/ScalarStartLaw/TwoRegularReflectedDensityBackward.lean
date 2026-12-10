module

public import InterlacingDiffusions.Analysis.TwoRegularNeumannBackwardFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFResolvent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensityAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensityTime

/-! Backward jets for the actual A row of the two-wall determinant. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 950000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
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

local notation "m" => scalarSpeedDensity a b ((l+u)/2) 1
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "dp" => F.reflectedRelativeDensityTime hlu hNull Lb hb R
local notation "U" => (fun (y : Ioo l u) (t x : ℝ) => p (Real.toNNReal t) x y.val)
local notation "Ut" => (fun (y : Ioo l u) (t x : ℝ) => m y.val * dp t x y.val)

private theorem reflectedLebesgueDensity_graph_profiles (y : Ioo l u) {t : ℝ} (ht : 0 < t) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧ deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      Tendsto (fun n => (eLpNorm (v n - U y t) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - Ut y t) 2 ν).toReal)
        atTop (𝓝 0) := by
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
  have hr' : (r : ℝ) = t/2 := Real.coe_toNNReal _ (half_pos ht).le
  have hSum : r + r = t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, hr', Real.coe_toNNReal _ ht.le]
    ring
  let g := m y.val • F.reflectedRelativeDensityTest hlu hNull Lb hb R hr y.val
  have hAction (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
      F.reflectedAction hlu g s x = p (s+r) x y.val := by
    rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb]
    change (∫ z, (m y.val) * F.reflectedRelativeDensityTest hlu hNull Lb hb R hr y.val z
      ∂F.ambientReflectedTimeKernel hlu hNull Lb hb s x) = _
    rw [integral_const_mul, F.integral_ambientReflectedTimeKernel hlu hNull Lb hb,
      F.reflectedAction_relativeDensityTest_add hlu hNull Lb hb R hr hs]
    rfl
  have hDt (x : ℝ) (_ : x ∈ Icc l u) :
      HasDerivAt (fun s => F.reflectedAction hlu g s x) (Ut y t x) (r : ℝ) := by
    let shift (s : ℝ) := s+(r : ℝ)
    have hAt : shift r = t := by dsimp [shift]; rw [hr']; ring
    have hDerivative := F.reflectedLebesgueDensity_hasDerivAt_time hlu hNull Lb hb R ht x y.val
    rw [← hAt] at hDerivative
    have hS : HasDerivAt shift 1 (r : ℝ) := (hasDerivAt_id (r : ℝ)).add_const (r : ℝ)
    have h := hDerivative.scomp (r : ℝ) hS
    rw [hAt, one_smul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (NNReal.coe_pos.mpr hr)] with s hs
    have he : (s.toNNReal+r : ℝ≥0) = (shift s).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hs.le]
      exact (Real.coe_toNNReal _ (add_nonneg hs.le r.coe_nonneg)).symm
    change F.reflectedAction hlu g s x = p (shift s).toNNReal x y.val
    rw [← he, ← hAction s.toNNReal (Real.toNNReal_pos.mpr hs) x,
      Real.coe_toNNReal _ hs.le]
  obtain ⟨v,hv,_,_,_,hV,hW⟩ :=
    F.reflectedAction_exists_graph_profiles hlu hNull Lb hb R g hr (Ut y t) hDt
  have he : (fun x => F.reflectedAction hlu g r x) = U y t := by
    funext x
    rw [hAction r hr x, hSum]
  exact ⟨v,hv,by simpa only [he] using hV,hW⟩

/-- Proposition 5.6, A row. The physical density extends evenly, with
joint backward jets and genuine Neumann values at both reflectors. -/
theorem exists_reflectedLebesgueDensity_even_jointC12 :
    ∃ Q : C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ Ioo (2*l-u) (2*u-l))
        (fun y : Ioo l u => twoWallNeumannEven l u (U y)),
      (∀ y t, 0 < t → (Q.jets y).space t l 1 = 0 ∧ (Q.jets y).space t u 1 = 0) ∧
      ∀ y t, 0 < t → ∀ x ∈ Icc l u,
        (Q.jets y).time t x =
          a x * (Q.jets y).hessian t x 1 1 + b x * (Q.jets y).space t x 1 := by
  let big := (Ioi (0 : ℝ) ×ˢ Icc l u) ×ˢ (univ : Set (Ioo l u))
  let e (q : (ℝ × ℝ) × Ioo l u) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2.val)
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hm : MapsTo e big (Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ioo l u)) :=
    fun q hq => ⟨hq.1.1,mem_univ _,q.2.property⟩
  have hU : ContinuousOn (fun q : (ℝ × ℝ) × Ioo l u => U q.2 q.1.1 q.1.2) big :=
    (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).comp he.continuousOn hm
  have hm₀ : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hmc : ContinuousOn (fun q : (ℝ × ℝ) × Ioo l u => m q.2.val) big :=
    (R.speedDensity_continuousOn hm₀ (show (0 : ℝ) < 1 by norm_num)).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun q _ => q.2.property)
  have hUt : ContinuousOn (fun q : (ℝ × ℝ) × Ioo l u => Ut q.2 q.1.1 q.1.2) big := by
    have h := (F.reflectedRelativeDensityTime_continuousOn_positive hlu hNull Lb hb R).comp
      he.continuousOn (s := big) (fun _ hq => ⟨hq.1.1,mem_univ _⟩)
    exact hmc.mul h
  exact exists_twoRegularNeumannEven_backwardFamily E hlu U Ut hU hUt
    (fun y _ ht x _ => F.reflectedLebesgueDensity_hasDerivAt_time hlu hNull Lb hb R ht x y.val)
    (fun y _ ht => F.reflectedLebesgueDensity_graph_profiles hlu hNull Lb hb R y ht)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
