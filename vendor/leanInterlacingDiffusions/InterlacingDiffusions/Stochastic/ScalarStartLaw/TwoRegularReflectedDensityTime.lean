module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFTime

/-! The time derivative of the actual reflected density from its
fixed earlier-time speed-L² representation. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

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

local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "T" => (fun s : ℝ => S (Real.toNNReal s))
local notation "q" => F.reflectedRieszRow hlu hNull Lb hb R
local notation "d" => F.reflectedRelativeDensity hlu hNull Lb hb R

/-- Positive-time derivative of the speed density, read through a fixed
quarter-time row on each side of the differentiated operator. -/
def reflectedRelativeDensityTime (t x y : ℝ) : ℝ :=
  let r := (t/4).toNNReal
  (inner ℂ (q r x) ((deriv T (t/2)) (q r y))).re

local notation "dt" => F.reflectedRelativeDensityTime hlu hNull Lb hb R

theorem reflectedRelativeDensity_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => d s.toNNReal x y) (dt t x y) t := by
  let r := (t/4).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hr' : (r : ℝ) = t/4 := Real.coe_toNNReal _ (by positivity)
  have hrt : (r : ℝ)+(r : ℝ) < t := by rw [hr']; linarith
  have hd := F.hasDerivAt_realInner_reflectedL2Operator_shift hlu hNull Lb hb R (q r x) (q r y) hrt
  have hArg : t - ((r : ℝ)+(r : ℝ)) = t/2 := by rw [hr']; ring
  rw [hArg] at hd
  change HasDerivAt (fun s : ℝ => d s.toNNReal x y)
    (inner ℂ (q r x) (deriv T (t/2) (q r y))).re t
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hrt] with s hs
  change (r : ℝ) + (r : ℝ) < s at hs
  have hs' : 0 < s := (add_nonneg r.coe_nonneg r.coe_nonneg).trans_lt hs
  have hSplit : r ≤ s.toNNReal/2 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div, Real.coe_toNNReal _ hs'.le, NNReal.coe_ofNat]
    linarith only [hs]
  have hTime : s.toNNReal - (r+r) = (s-((r : ℝ)+(r : ℝ))).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_add, Real.coe_toNNReal _ hs'.le]
      exact hs.le), NNReal.coe_add, Real.coe_toNNReal _ hs'.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
  exact (F.reflectedRelativeDensity_eq_fixed_split hlu hNull Lb hb R hr hSplit x y).trans
    (by rw [hTime])

theorem reflectedRelativeDensityTime_continuousOn_positive :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => dt p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  let Dom := Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))
  let v (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1/4,p.2.1)
  let w (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1/4,p.2.2)
  have hv : Continuous v := (continuous_fst.div_const 4).prodMk continuous_snd.fst
  have hw : Continuous w := (continuous_fst.div_const 4).prodMk continuous_snd.snd
  have hvMap : MapsTo v Dom (Ioi (0 : ℝ) ×ˢ univ) :=
    fun _ hp => ⟨div_pos hp.1 (by norm_num),mem_univ _⟩
  have hwMap : MapsTo w Dom (Ioi (0 : ℝ) ×ˢ univ) :=
    fun _ hp => ⟨div_pos hp.1 (by norm_num),mem_univ _⟩
  have hq := F.reflectedRieszRow_continuousOn_positive hlu hNull Lb hb R
  have h₁ := hq.comp hv.continuousOn hvMap
  have h₂ := hq.comp hw.continuousOn hwMap
  have hS := (F.reflectedL2Operator_deriv_continuousOn hlu hNull Lb hb R).comp
    (continuous_fst.div_const 2).continuousOn (s := Dom) (fun _ hp => half_pos hp.1)
  exact Complex.continuous_re.comp_continuousOn (h₁.inner (hS.clm_apply h₂))

/-- Time derivative of the actual interior Lebesgue density. -/
theorem reflectedLebesgueDensity_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => F.reflectedLebesgueDensity hlu hNull Lb hb R s.toNNReal x y)
      (scalarSpeedDensity a b ((l+u)/2) 1 y * dt t x y) t :=
  (F.reflectedRelativeDensity_hasDerivAt_time hlu hNull Lb hb R ht x y).const_mul _

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
