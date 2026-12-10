module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedRiesz

/-! The actual transition density with respect to the original speed
measure and the corresponding interior Lebesgue density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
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

local notation "Interior" => Ioo l u
local notation "speed" => scalarSpeedMeasure a b Interior ((l+u)/2) 1
local notation "m" => scalarSpeedDensity a b ((l+u)/2) 1
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "q" => F.reflectedRieszRow hlu hNull Lb hb R

/-- Symmetric pointwise density for the actual reflected transition
with respect to the original speed measure. -/
def reflectedRelativeDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  halfTimeRieszDensity speed (q (t/2)) x y

/-- Actual interior Lebesgue density, using the original terminal
speed factor at the midpoint normalization. -/
def reflectedLebesgueDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  m y * F.reflectedRelativeDensity hlu hNull Lb hb R t x y

local notation "d" => F.reflectedRelativeDensity hlu hNull Lb hb R
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R

theorem reflectedRelativeDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    0 ≤ d t x y := by
  have hs : 0 < t/2 := div_pos ht (by norm_num)
  exact halfTimeRieszDensity_nonneg speed (K (t/2))
    (F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R hs)
    (q (t/2)) (I := univ) (fun z _ => F.reflectedRieszRow_indicator hlu hNull Lb hb R hs z)
    (mem_univ x) (mem_univ y)

theorem reflectedLebesgueDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x : ℝ)
    {y : ℝ} (hy : y ∈ Interior) : 0 ≤ p t x y :=
  mul_nonneg (R.speedDensity_pos (show (0 : ℝ) < 1 by norm_num) hy).le
    (F.reflectedRelativeDensity_nonneg hlu hNull Lb hb R ht x y)

theorem reflectedRelativeDensity_symm (t : ℝ≥0) (x y : ℝ) : d t x y = d t y x :=
  halfTimeRieszDensity_symm speed (q (t/2)) x y

/-- The actual reflected row has the pointwise symmetric density
against speed, including for either reflecting initial endpoint. -/
theorem ambientReflectedTimeKernel_eq_reflectedRelativeDensity {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    K t x = (speed).withDensity (fun y => ENNReal.ofReal (d t x y)) := by
  have hs : 0 < t/2 := div_pos ht (by norm_num)
  have hT : t/2 + t/2 = t := by
    apply NNReal.eq
    push_cast
    ring
  have he := kernel_comp_eq_withDensity_halfTimeRieszDensity speed (K (t/2))
    (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb (t/2))
    (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb (t/2))
    (I := univ) (ae_of_all _ mem_univ)
    (F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R hs)
    (q (t/2)) (fun z _ => F.reflectedRieszRow_indicator hlu hNull Lb hb R hs z) x (mem_univ x)
  rw [← F.ambientReflectedTimeKernel_add hlu hNull Lb hb, hT] at he
  exact he.2

theorem reflectedRelativeDensity_continuousOn_positive :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => d w.1.toNNReal w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  let e (w : ℝ × ℝ × ℝ) := (w.1/2,w.2.1)
  let e' (w : ℝ × ℝ × ℝ) := (w.1/2,w.2.2)
  have he : Continuous e := (continuous_fst.div_const 2).prodMk continuous_snd.fst
  have he' : Continuous e' := (continuous_fst.div_const 2).prodMk continuous_snd.snd
  have hQ := F.reflectedRieszRow_continuousOn_positive hlu hNull Lb hb R
  let Dom := Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))
  have heMap : MapsTo e Dom (Ioi (0 : ℝ) ×ˢ univ) :=
    fun _ h => ⟨half_pos h.1, mem_univ _⟩
  have heMap' : MapsTo e' Dom (Ioi (0 : ℝ) ×ˢ univ) :=
    fun _ h => ⟨half_pos h.1, mem_univ _⟩
  have h₁ := hQ.comp he.continuousOn heMap
  have h₂ := hQ.comp he'.continuousOn heMap'
  refine (Complex.continuous_re.comp_continuousOn (h₁.inner h₂)).congr ?_
  intro w hw
  change (inner ℂ (q (w.1.toNNReal/2) w.2.1) (q (w.1.toNNReal/2) w.2.2)).re =
    (inner ℂ (q (w.1 / 2).toNNReal w.2.1) (q (w.1 / 2).toNNReal w.2.2)).re
  rw [show (w.1 / 2).toNNReal = w.1.toNNReal/2 by
    apply NNReal.eq
    rw [NNReal.coe_div, Real.coe_toNNReal _ (half_pos hw.1).le, Real.coe_toNNReal _ hw.1.le]
    rfl]

theorem reflectedLebesgueDensity_continuousOn_positive :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => p w.1.toNNReal w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Interior)) := by
  have hc : (l+u)/2 ∈ Interior := ⟨by linarith, by linarith⟩
  exact ((R.speedDensity_continuousOn hc (show (0 : ℝ) < 1 by norm_num)).comp
      continuous_snd.snd.continuousOn (fun _ hw => hw.2.2)).mul
    ((F.reflectedRelativeDensity_continuousOn_positive hlu hNull Lb hb R).mono
      (fun _ hw => ⟨hw.1,mem_univ _⟩))

/-- Positive-time rows in the physical real coordinate have Lebesgue
density on the strictly interior terminal state. -/
theorem ambientReflectedTimeKernel_eq_reflectedLebesgueDensity {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    K t x = (volume.restrict Interior).withDensity (fun y => ENNReal.ofReal (p t x y)) := by
  rw [F.ambientReflectedTimeKernel_eq_reflectedRelativeDensity hlu hNull Lb hb R ht x,
    twoRegular_speed_measure_eq_restrict_withDensity hlu E,
    ← withDensity_mul]
  · apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    have hc : (l+u)/2 ∈ Icc l u := ⟨by linarith, by linarith⟩
    have hy' := Ioo_subset_Icc_self hy
    have he : scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1 y = m y := by
      rw [scalarSpeedDensity, scalarSpeedDensity, E.diffusion_eq hy', E.scaleDensity_eq hc hy']
    change ENNReal.ofReal (scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1 y) *
        ENNReal.ofReal (d t x y) = ENNReal.ofReal (m y * d t x y)
    rw [he, ENNReal.ofReal_mul (R.speedDensity_pos (show (0 : ℝ) < 1 by norm_num) hy).le]
  · have hCont : Continuous (scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1) :=
      continuousOn_univ.mp
        (E.regular.speedDensity_continuousOn (mem_univ ((l+u)/2)) (show (0 : ℝ) < 1 by norm_num))
    exact hCont.measurable.ennreal_ofReal
  · have hs : 0 < t/2 := div_pos ht (by norm_num)
    have h : Continuous (fun y => inner ℂ (q (t/2) x) (q (t/2) y)) :=
      continuous_const.inner (F.reflectedRieszRow_continuous hlu hNull Lb hb R hs)
    exact (Complex.continuous_re.comp h).measurable.ennreal_ofReal

/-- A fixed earlier positive split gives the same pointwise density. -/
theorem reflectedRelativeDensity_eq_fixed_split {r t : ℝ≥0} (hr : 0 < r)
    (hrt : r ≤ t/2) (x y : ℝ) :
    d t x y = (inner ℂ (q r x) (S (t - (r+r)) (q r y))).re := by
  let s := t/2-r
  have hS : r + s = t/2 := by dsimp [s]; exact add_tsub_cancel_of_le hrt
  have hTime : s+s = t-(r+r) := by
    apply (eq_tsub_iff_add_eq_of_le ?_).2
    · rw [show s+s+(r+r) = r+s+(r+s) by ac_rfl, hS]
      apply NNReal.eq
      push_cast
      ring
    · calc
        r+r ≤ t/2+t/2 := add_le_add hrt hrt
        _ = t := by apply NNReal.eq; push_cast; ring
  have hSym := (F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb s).isSymmetric
  change (inner ℂ (q (t/2) x) (q (t/2) y)).re = _
  rw [← hS, F.reflectedRieszRow_add hlu hNull Lb hb R hr,
    F.reflectedRieszRow_add hlu hNull Lb hb R hr]
  have hPair : inner ℂ (S s (q r x)) (S s (q r y)) =
      inner ℂ (q r x) (S s (S s (q r y))) := hSym _ _
  rw [hPair, ← mul_apply_eq_comp, ← F.reflectedL2Operator_add hlu hNull Lb hb, hTime]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
