module

public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! The scale and speed primitives of the two-wall Neumann graph.
The lower Neumann condition fixes the integration constant in the first
spatial derivative. The actual coefficients are used on the closed interval. -/

@[expose] public section
noncomputable section

open Function Set
open scoped Interval

namespace InterlacingDiffusions.Analysis

variable {a b : ℝ → ℝ} {l r : ℝ} (E : ScalarTwoRegularExtension a b l r)

local notation "c" => (l+r)/2
local notation "J" => Icc l r
local notation "s" => scalarScaleDensity E.diffusion E.drift c 1
local notation "speedD" => scalarSpeedDensity E.diffusion E.drift c 1

/-- The spatial derivative determined by a generator profile and a
reflecting lower endpoint. The speed and scale are in the same normalization. -/
def twoRegularSpatialJet (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  s x * scalarSpeedIntegral E.diffusion E.drift c 1 l w x

@[simp] theorem twoRegularSpatialJet_lower (w : ℝ → ℝ) :
    twoRegularSpatialJet E w l = 0 := by
  simp [twoRegularSpatialJet, scalarSpeedIntegral]

private theorem twoRegularSpatialJet_hasDerivAt {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (twoRegularSpatialJet E w)
      ((w x - E.drift x * twoRegularSpatialJet E w x) / E.diffusion x) x := by
  have h := (E.regular.hasDerivAt_scaleDensity (mem_univ c) (mem_univ x) 1).mul
    (E.regular.hasDerivAt_speedIntegral hw.continuousOn (mem_univ c) (k := 1) (by norm_num)
      (mem_univ l) (mem_univ x))
  apply h.congr_deriv
  unfold twoRegularSpatialJet scalarSpeedDensity
  field_simp [(E.regular.positive x (mem_univ x)).ne',
    (scalarScaleDensity_pos E.diffusion E.drift c (show (0 : ℝ) < 1 by norm_num) x).ne']
  ring

/-- Equality of generator profiles on the physical interval preserves the
first Neumann jet everywhere on that interval. -/
theorem twoRegularSpatialJet_congr {w z : ℝ → ℝ} (h : EqOn w z J) :
    EqOn (twoRegularSpatialJet E w) (twoRegularSpatialJet E z) J := by
  intro x hx
  unfold twoRegularSpatialJet scalarSpeedIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  change speedD y * w y = speedD y * z y
  rw [h (uIcc_subset_Icc ⟨le_rfl, hx.1.trans hx.2⟩ hx hy)]

/-- The first spatial derivative itself has the second derivative forced by
the original generator. At the physical endpoints this derivative is within
the closed interval. -/
theorem twoRegularSpatialJet_hasDerivWithinAt (hlr : l ≤ r)
    {w : ℝ → ℝ} (hw : ContinuousOn w J) {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (twoRegularSpatialJet E w)
      ((w x - b x * twoRegularSpatialJet E w x) / a x) J x := by
  let w₀ (y : ℝ) : ℝ := w (projIcc l r hlr y)
  have hC : Continuous w₀ := (continuousOn_iff_continuous_domRestrict.mp hw).comp
    continuous_projIcc
  have hEq : EqOn w₀ w J := fun y hy => by
    dsimp [w₀]
    rw [projIcc_of_mem _ hy]
  have hJet := twoRegularSpatialJet_congr E hEq
  have hd := twoRegularSpatialJet_hasDerivAt E hC x
  rw [hEq hx, E.drift_eq hx, E.diffusion_eq hx, hJet hx] at hd
  exact hd.hasDerivWithinAt.congr (fun y hy => (hJet hy).symm) (hJet hx).symm

theorem continuousOn_twoRegularSpatialJet (hlr : l ≤ r) {w : ℝ → ℝ}
    (hw : ContinuousOn w J) : ContinuousOn (twoRegularSpatialJet E w) J :=
  fun _ hx => (twoRegularSpatialJet_hasDerivWithinAt E hlr hw hx).continuousWithinAt

/-- Each classical profile with zero lower derivative satisfies the
first-derivative formula on the whole physical interval. -/
theorem deriv_eq_twoRegularSpatialJet {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ioo (l-1) (r+1))) (hvl : deriv v l = 0)
    {x : ℝ} (hx : x ∈ J) :
    deriv v x = twoRegularSpatialJet E (scalarDiffusionGenerator a b v) x := by
  have hSeg (z : ℝ) (hz : z ∈ uIcc l x) : z ∈ J :=
    uIcc_subset_Icc ⟨le_rfl, hx.1.trans hx.2⟩ hx hz
  have hSub : J ⊆ Ioo (l-1) (r+1) := fun y hy => ⟨
    (sub_lt_self l zero_lt_one).trans_le hy.1, hy.2.trans_lt (lt_add_one r)⟩
  let g := scalarDiffusionGenerator E.diffusion E.drift v
  have hD (z : ℝ) (hz : z ∈ J) : ContDiffAt ℝ 1 (deriv v) z :=
    (hv.contDiffAt (Ioo_mem_nhds (hSub hz).1 (hSub hz).2)).derivWithin (by norm_num)
  have hD' : ContinuousOn (deriv (deriv v)) J := fun z hz =>
    ((hD z hz).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g J := by
    unfold g scalarDiffusionGenerator
    exact ((E.regular.diffusion.continuousOn.mono (subset_univ _)).mul hD').add
      ((E.regular.drift.mono (subset_univ _)).mul
        (fun z hz => (hD z hz).continuousAt.continuousWithinAt))
  let R₀ : ScalarDiffusionRegularOn E.diffusion E.drift (Ioo (l-1) (r+1)) :=
    { isOpen := isOpen_Ioo
      ordConnected := ordConnected_Ioo
      diffusion := E.regular.diffusion.mono (subset_univ _)
      positive := fun y _ => E.regular.positive y (mem_univ y)
      drift := E.regular.drift.mono (subset_univ _) }
  have hc : c ∈ J := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hs : ∀ z ∈ uIcc l x,
      HasDerivAt (scalarScaleFlux E.diffusion E.drift c 1 v) (speedD z * g z) z := by
    intro z hz
    exact R₀.hasDerivAt_scaleFlux hv (hSub hc) (by norm_num) (hSub (hSeg z hz))
  have hIntegral : scalarSpeedIntegral E.diffusion E.drift c 1 l g x =
      scalarScaleFlux E.diffusion E.drift c 1 v x := by
    unfold scalarSpeedIntegral
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hs
      ((((E.regular.speedDensity_continuousOn (mem_univ c) (show (0 : ℝ) < 1 by norm_num)).mono
        (subset_univ J)).mul hg).mono (fun z hz => hSeg z hz)).intervalIntegrable]
    simp [scalarScaleFlux, hvl]
  have hJet : twoRegularSpatialJet E g x =
      twoRegularSpatialJet E (scalarDiffusionGenerator a b v) x :=
    twoRegularSpatialJet_congr E (fun z hz => E.source_generator_eq hz v) hx
  rw [← hJet, twoRegularSpatialJet, hIntegral, scalarScaleFlux, mul_comm]
  exact (div_mul_cancel₀ _ (scalarScaleDensity_pos E.diffusion E.drift c
    (show (0 : ℝ) < 1 by norm_num) x).ne').symm

end InterlacingDiffusions.Analysis
