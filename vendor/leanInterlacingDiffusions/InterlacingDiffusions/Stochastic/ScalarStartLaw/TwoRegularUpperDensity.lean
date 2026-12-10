module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperAlternating
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperWeakLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeDensity
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! The literal two-wall upper Karlin–McGregor transition is the
actual independently driven reflected law killed only at collision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "I" => Ioo l u
local notation "J" => Icc l u

/-- The positive-time literal determinant on the strict interior
terminal chamber is the unrestricted observation of independent actual
two-wall reflected coordinates on the event of no closed collision. -/
theorem twoRegularUpperCollisionKilledLaw_eq_reflectedDensity
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω-A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, ScalarTwoRegularSiegmundFamily Q (A i) (hA i) 𝒢 (hAa i) (hindA i) E)
    (x : interiorStrictChamber J (n+1)) {t : ℝ≥0} (ht : 0 < t) :
    let μ := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
    (0 ≤ᵐ[μ] determinantKernel (p t) x.val) ∧
      twoRegularUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t =
        μ.withDensity (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y)) := by
  let X (i : Fin (n+1)) : Icc l u := ⟨x.val i,x.property.2 i⟩
  let ν := twoRegularUpperCollisionKilledLaw V X t
  let q (i : Fin (n+1)) := Q.map (((V i).reflected (X i)).path t)
  let d (x : ℝ) := (Ioo l u).indicator (p t x)
  let μ := (volume : Measure ℝ).restrict I
  let M := (Measure.pi (fun _ : Fin (n+1) => μ)).restrict (strictChamber (n+1))
  let (i : Fin (n+1)) : IsFiniteMeasure (q i) := by unfold q; infer_instance
  have hM : M = (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1)) := by
    rw [show M = (Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict
      (strictChamber (n+1)) from rfl]
    rw [← Measure.restrict_pi_pi, ← scalarInteriorProduct_eq_pi, ← volume_pi,
      Measure.restrict_restrict (measurableSet_strictChamber (n+1)), interiorStrictChamber]
  have hd := F.indicator_reflectedLebesgueDensity_properties hlu hNull L hb R ht
  have hp (i : Fin (n+1)) : Integrable (d (x.val i)) μ :=
    (hd (x.val i)).2.2.1.mono_measure Measure.restrict_le_self
  have hRow (i : Fin (n+1)) : q i = μ.withDensity (fun y => ENNReal.ofReal (d (x.val i) y)) := by
    change Q.map (((V i).reflected (X i)).path t) = _
    rw [← F.ambientReflectedTimeKernel_eq_of_brownian_bases (V i) hlu hNull hNullA L hb (X i) t]
    rw [F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R ht (x.val i)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    rw [show d (x.val i) y = p t (x.val i) y from indicator_of_mem hy _]
  have hInt : Integrable (determinantKernel d x.val) M :=
    (integrable_determinantKernel_of_scalar μ d x.val hp).integrableOn
  have hTest (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f)
      (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, determinantKernel d x.val y * f y ∂M := by
    obtain ⟨C,hC,hBound⟩ := hBound
    rw [integral_twoRegularUpperCollisionKilledLaw_eq V X hlu L hb hNullA hPaths hVector
      0 x.property.1 t f hf C hC hBound]
    exact integral_alternating_of_killed_scalar_rows μ d x.val q
      (fun i => (hd (x.val i)).1) (fun i => (hd (x.val i)).2.1) hp hRow f hf C hC hBound
  have hEq : determinantKernel d x.val =ᵐ[M] determinantKernel (p t) x.val := by
    rw [hM]
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet]
      with y hy
    unfold determinantKernel
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  change (0 ≤ᵐ[_] determinantKernel (p t) x.val) ∧ ν = _
  rw [← hM]
  refine ⟨?_,?_⟩
  · filter_upwards [ae_nonneg_of_bounded_test_integrals ν M _ hInt hTest,hEq] with y hy he
    exact he ▸ hy
  · rw [measure_eq_withDensity_of_bounded_test_integrals ν M _ hInt hTest]
    exact withDensity_congr_ae (hEq.mono (fun _ he => congrArg ENNReal.ofReal he))

/-- Continuity promotes the upper Karlin–McGregor sign to every strict
interior terminal, from either reflecting-wall start. -/
theorem twoRegularUpperDensity_nonneg_of_ae {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : Fin n → ℝ) (y : interiorStrictChamber I n)
    (hPos : 0 ≤ᵐ[(volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)]
      determinantKernel (p t) x) :
    0 ≤ determinantKernel (p t) x y.val := by
  let U : Set (Fin n → ℝ) := interiorStrictChamber I n
  let g := determinantKernel (p t) x
  have hU : IsOpen U := isOpen_interiorStrictChamber isOpen_Ioo n
  have hContinuous : ContinuousOn g U := by
    have hM : ContinuousOn (fun q : (Fin n → ℝ) => fun i j : Fin n => p t (x i) (q j)) U := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      have hs : ContinuousOn (p t (x i)) I := by
        let e (z : ℝ) := ((t : ℝ),x i,z)
        have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
        simpa only [e,Function.comp_def,Real.toNNReal_coe] using
          (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull L hb R).comp he.continuousOn
            (fun _ hz => ⟨NNReal.coe_pos.mpr ht,mem_univ _,hz⟩)
      exact hs.comp (continuous_apply j).continuousOn (fun q hq => hq.2 j)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have heq : g =ᵐ[volume.restrict U] (fun q => max (g q) 0) :=
    hPos.mono fun _ h => (max_eq_left h).symm
  have he := (Measure.eqOn_open_of_ae_eq (μ := volume) heq hU hContinuous
    (hContinuous.sup continuousOn_const)) y.property
  change 0 ≤ g y.val
  rw [he]
  exact le_max_right (g y.val) 0

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
