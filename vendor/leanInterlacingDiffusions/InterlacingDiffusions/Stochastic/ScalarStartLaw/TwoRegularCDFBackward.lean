module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFResolvent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedRiesz
public import InterlacingDiffusions.Analysis.TwoRegularNeumannBackwardFamily

/-! The actual full cumulative has backward C¹,² jets across both regular
reflecting starts, with joint dependence on the terminal threshold. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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
local notation "U" => (fun (t : ℝ) x y => F.reflectedClosedRealCDF hlu (Real.toNNReal t) x y)
local notation "A" => Ioi (0 : ℝ)
local notation "J" => Icc l u
local notation "D" => (A ×ˢ Ioo (2*l-u) (2*u-l))

include hNull hb R in
/-- The full CDF has its actual time derivative throughout the positive-time
half-space, including all projections of reflecting starts. -/
theorem exists_reflectedClosedRealCDF_joint_timeDerivative :
    ∃ dt : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun q : ℝ × ℝ × ℝ => dt q.1 q.2.1 q.2.2) (A ×ˢ (univ ×ˢ univ)) ∧
      ∀ t > 0, ∀ x y : ℝ, HasDerivAt (fun s => U s x y) (dt t x y) t := by
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  exact F.exists_reflectedClosedRealCDF_joint_timeDerivative_of_riesz hlu hNull Lb hb R
    (F.reflectedRieszRow hlu hNull Lb hb R)
    (fun ht x S hS hνS => F.reflectedRieszRow_indicator hlu hNull Lb hb R ht x S hS hνS)
    (fun hr s x => F.reflectedRieszRow_add hlu hNull Lb hb R hr s x)
    (fun ht => F.reflectedRieszRow_continuous hlu hNull Lb hb R ht)

include hNull hb R in
/-- Proposition 5.6, B row. The even extension of the actual closed
cumulative has genuine backward jets on an open neighbourhood of both
walls. Its first derivatives vanish at the two physical reflectors and
its original diffusion generator agrees with the time jet on the entire
closed physical interval. -/
theorem exists_reflectedClosedRealCDF_even_jointC12 :
    ∃ Q : C12JointFamilyOn D (fun z : ℝ => twoWallNeumannEven l u (fun t x => U t x z)),
      (∀ z t : ℝ, 0 < t → (Q.jets z).space t l 1 = 0 ∧ (Q.jets z).space t u 1 = 0) ∧
      ∀ z t : ℝ, 0 < t → ∀ x ∈ J,
        (Q.jets z).time t x =
          a x * (Q.jets z).hessian t x 1 1 + b x * (Q.jets z).space t x 1 := by
  obtain ⟨dt,hdtC,hdt⟩ := F.exists_reflectedClosedRealCDF_joint_timeDerivative hlu hNull Lb hb R
  let B₀ (z t x : ℝ) := U t x z
  let Bt (z t x : ℝ) := dt t x z
  let big := (A ×ˢ J) ×ˢ (univ : Set ℝ)
  let e (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2)
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hm : MapsTo e big (A ×ˢ ((univ : Set ℝ) ×ˢ univ)) := fun _ h =>
    ⟨h.1.1,mem_univ _,mem_univ _⟩
  have hB₀ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => B₀ q.2 q.1.1 q.1.2) big := by
    have h := (F.reflectedClosedRealCDF_joint_continuousOn hlu hNull Lb hb).comp
      (f := e) (s := big) he.continuousOn hm
    simpa only [B₀,e,Function.comp_def] using h
  have hBt : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Bt q.2 q.1.1 q.1.2) big := by
    have h := hdtC.comp (f := e) (s := big) he.continuousOn hm
    simpa only [Bt,e,Function.comp_def] using h
  have hGraphs (z t : ℝ) (ht : 0 < t) : ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧ deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      Tendsto (fun n => (eLpNorm (v n - B₀ z t) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - Bt z t) 2 ν).toReal)
        atTop (𝓝 0) := by
    obtain ⟨v,hv,_,_,_,hV,hW⟩ :=
      F.reflectedClosedRealCDF_exists_graph_profiles hlu hNull Lb hb R ht z (Bt z t)
        (fun x _ => hdt t ht x z)
    exact ⟨v,hv,hV,hW⟩
  exact exists_twoRegularNeumannEven_backwardFamily E hlu B₀ Bt hB₀ hBt
    (fun z t ht x _ => hdt t ht x z) hGraphs

variable {c : ℝ} {D₀ : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D₀ hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

include G hNull hc hk in
/-- The extended cumulative's actual derivative at a moving-wall contact
in the strict physical interior is minus the killed dual density used by
the source determinant cancellation. -/
theorem reflectedClosedRealCDF_even_hasDerivAt_of_mem
    {t : ℝ} (ht : 0 < t) (x y : Ioo l u) :
    HasDerivAt (twoWallNeumannEven l u (fun r z => U r z y.val) t)
      (-actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk
        t.toNNReal y.val x.val) x.val := by
  have hD := F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk
    (Real.toNNReal_pos.mpr ht) x y
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds x.property.1 x.property.2] with z hz
  exact twoWallNeumannEven_eq_of_mem (fun r v => U r v y.val) (t := t) (Ioo_subset_Icc_self hz)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
