module

public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A continuous vector row with scalar classical equations under all
real continuous linear evaluations has a classical vector equation.
Integrating the scale-flux equation gives its two genuine derivatives. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Interval Topology

namespace InterlacingDiffusions

private theorem hasDerivAt_interior_intervalPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    {f : ℝ → E} (hf : ContinuousOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    HasDerivAt (fun z => ∫ w in c..z, f w) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hf.mono (hIC.uIcc_subset hc hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hI x hx) (hf.continuousAt (hI.mem_nhds hx))

private theorem scalar_eq_zero_of_twoZeros_of_zero_generator
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c r : ℝ} (hc : c ∈ I) (hr : r ∈ I) (hcr : c < r)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I)
    (hJ : EqOn (scalarDiffusionGenerator a b f) 0 I)
    (hfc : f c = 0) (hfr : f r = 0) :
    EqOn f 0 I := by
  let s := scalarScaleDensity a b c 1
  let F := scalarScaleFlux a b c 1 f
  have hfFlux (x : ℝ) (hx : x ∈ I) : F x = F c := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun _ => 0)
      (fun z hz => by
        have hz' := R.ordConnected.uIcc_subset hc hx hz
        have h := R.hasDerivAt_scaleFlux hf hc (by norm_num : (0 : ℝ) < 1) hz'
        have hz0 : scalarDiffusionGenerator a b f z = 0 := hJ hz'
        simpa only [hz0,mul_zero] using h)
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)) (a := c) (b := x))
    exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using he.symm)
  have hfD (x : ℝ) (hx : x ∈ I) : HasDerivAt f (s x * F c) x := by
    have hd := ((hf.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have he := hfFlux x hx
    change deriv f x / s x = F c at he
    have hne : s x ≠ 0 := (scalarScaleDensity_pos a b c (by norm_num : (0 : ℝ) < 1) x).ne'
    rw [show deriv f x = s x * F c from by rw [mul_comm]; exact (div_eq_iff hne).mp he] at hd
    exact hd
  have hInt (x : ℝ) (hx : x ∈ I) : f x = (∫ z in c..x, s z) * F c := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hfD z (R.ordConnected.uIcc_subset hc hx hz))
      (((R.scaleDensity_continuousOn hc 1).mul continuousOn_const).mono
        (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable
    rwa [intervalIntegral.integral_mul_const,hfc,sub_zero,eq_comm] at he
  have hSr : 0 < ∫ z in c..r, s z := by
    have hC := (R.scaleDensity_continuousOn hc 1).mono (R.ordConnected.uIcc_subset hc hr)
    exact intervalIntegral.intervalIntegral_pos_of_pos hC.intervalIntegrable
      (fun z => scalarScaleDensity_pos a b c (by norm_num : (0 : ℝ) < 1) z) hcr
  have hF : F c = 0 := (mul_eq_zero.mp (hfr ▸ (hInt r hr).symm)).resolve_left hSr.ne'
  intro x hx
  rw [hInt x hx,hF,mul_zero]
  rfl

private theorem eq_of_all_real_dual_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E}
    (h : ∀ L : E →L[ℝ] ℝ, L u = L v) : u = v := by
  rcases exists_dual_vector'' ℝ (u-v) with ⟨L,_,hL⟩
  have hz : ‖u-v‖ = 0 := calc
    ‖u-v‖ = L (u-v) := hL.symm
    _ = 0 := by rw [map_sub,h L,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Recover the vector-valued second order equation, using the scalar
equations of all bounded linear evaluations. -/
theorem contDiffOn_two_of_weak_scalarGenerator
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c ∈ I)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u w : ℝ → E) (hw : ContinuousOn w I)
    (hWeak : ∀ L : E →L[ℝ] ℝ, ContDiffOn ℝ 2 (fun z => L (u z)) I ∧
      EqOn (scalarDiffusionGenerator a b (fun z => L (u z))) (fun z => L (w z)) I) :
    ContDiffOn ℝ 2 u I ∧
      EqOn (fun z => a z • deriv (deriv u) z + b z • deriv u z) w I := by
  obtain ⟨l,u₀,hcu,hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (R.isOpen.mem_nhds hc)
  let r := (c+u₀)/2
  have hcr : c < r := by dsimp [r]; linarith only [hcu.2]
  have hr : r ∈ I := hU ⟨hcu.1.trans hcr,by dsimp [r]; linarith only [hcu.2]⟩
  let s := scalarScaleDensity a b c 1
  let m := scalarSpeedDensity a b c 1
  let W (z : ℝ) := ∫ y in c..z, m y • w y
  have hWfun : ContinuousOn (fun y => m y • w y) I :=
    (R.speedDensity_continuousOn hc (by norm_num : (0 : ℝ) < 1)).smul hw
  have hWd (z : ℝ) (hz : z ∈ I) : HasDerivAt W (m z • w z) z :=
    hasDerivAt_interior_intervalPrimitive R.isOpen R.ordConnected hWfun hc hz
  have hW : ContinuousOn W I := fun z hz => (hWd z hz).continuousAt.continuousWithinAt
  let denom := ∫ z in c..r, s z
  have hDenom : 0 < denom := by
    exact intervalIntegral.intervalIntegral_pos_of_pos
      ((R.scaleDensity_continuousOn hc 1).mono (R.ordConnected.uIcc_subset hc hr)).intervalIntegrable
      (fun z => scalarScaleDensity_pos a b c (by norm_num : (0 : ℝ) < 1) z) hcr
  let K := denom⁻¹ • (u r - u c - ∫ z in c..r, s z • W z)
  let V (z : ℝ) := u c + ∫ y in c..z, s y • (K + W y)
  let D (z : ℝ) := s z • (K + W z)
  let DD (z : ℝ) := (-(b z / a z) * s z) • (K + W z) + s z • (m z • w z)
  have hD : ContinuousOn D I := (R.scaleDensity_continuousOn hc 1).smul (continuousOn_const.add hW)
  have hDD : ContinuousOn DD I := by
    have hB := R.drift.div R.diffusion.continuousOn (fun z hz => (R.positive z hz).ne')
    exact ((hB.neg.mul (R.scaleDensity_continuousOn hc 1)).smul (continuousOn_const.add hW)).add
      ((R.scaleDensity_continuousOn hc 1).smul hWfun)
  have hVD (z : ℝ) (hz : z ∈ I) : HasDerivAt V (D z) z :=
    (hasDerivAt_interior_intervalPrimitive R.isOpen R.ordConnected hD hc hz).const_add (u c)
  have hDDD (z : ℝ) (hz : z ∈ I) : HasDerivAt D (DD z) z := by
    have hS : HasDerivAt s (-(b z / a z) * s z) z :=
      R.hasDerivAt_scaleDensity hc hz 1
    have he := hS.smul ((hWd z hz).const_add K)
    convert he using 1
    dsimp only [DD]
    abel
  have hV₂ : ContDiffOn ℝ 2 V I := by
    have hD₁ : ContDiffOn ℝ 1 D I := by
      rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
      exact ⟨fun z hz => (hDDD z hz).differentiableAt.differentiableWithinAt,by simp,
        contDiffOn_zero.mpr (hDD.congr fun z hz => (hDDD z hz).deriv)⟩
    rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
    exact ⟨fun z hz => (hVD z hz).differentiableAt.differentiableWithinAt,by simp,
      hD₁.congr fun z hz => (hVD z hz).deriv⟩
  have hVc : V c = u c := by simp [V]
  have hVr : V r = u r := by
    have hSeg := R.ordConnected.uIcc_subset hc hr
    have hI₁ : IntervalIntegrable (fun z => s z • K) volume c r :=
      (((R.scaleDensity_continuousOn hc 1).smul continuousOn_const).mono hSeg).intervalIntegrable
    have hI₂ : IntervalIntegrable (fun z => s z • W z) volume c r :=
      (((R.scaleDensity_continuousOn hc 1).smul hW).mono hSeg).intervalIntegrable
    simp only [V,smul_add]
    rw [intervalIntegral.integral_add hI₁ hI₂,intervalIntegral.integral_smul_const]
    change u c + (denom • K + ∫ z in c..r, s z • W z) = u r
    dsimp only [K]
    rw [smul_smul,mul_inv_cancel₀ hDenom.ne',one_smul,sub_add_cancel]
    abel
  have hVec (z : ℝ) (hz : z ∈ I) : a z • DD z + b z • D z = w z := by
    have ha : a z ≠ 0 := (R.positive z hz).ne'
    have hs : s z ≠ 0 := (scalarScaleDensity_pos a b c (by norm_num : (0 : ℝ) < 1) z).ne'
    have h1 : a z * (-(b z / a z) * s z) = -(b z * s z) := by field_simp
    have h2 : a z * (s z * m z) = 1 := by
      dsimp only [m,scalarSpeedDensity]
      change a z * (s z * (1 / (a z * s z))) = 1
      field_simp
    simp only [DD,D,smul_add,smul_smul,h1,h2,one_smul,neg_smul]
    abel
  have heq : EqOn u V I := by
    intro x hx
    apply eq_of_all_real_dual_eq
    intro L
    let d := fun z => L (u z) - L (V z)
    have hd := (hWeak L).1.sub (L.contDiff.comp_contDiffOn hV₂)
    have hDL (z : ℝ) (hz : z ∈ I) : HasDerivAt (fun y => L (V y)) (L (D z)) z :=
      L.hasFDerivAt.comp_hasDerivAt z (hVD z hz)
    have hDDL (z : ℝ) (hz : z ∈ I) : HasDerivAt (fun y => L (D y)) (L (DD z)) z :=
      L.hasFDerivAt.comp_hasDerivAt z (hDDD z hz)
    have hDG : EqOn (scalarDiffusionGenerator a b d) 0 I := by
      intro z hz
      have hu := ((hWeak L).1.contDiffAt (R.isOpen.mem_nhds hz))
      have hd' (y : ℝ) (hy : y ∈ I) : deriv d y = deriv (fun y => L (u y)) y - L (D y) := by
        have hu' := ((hWeak L).1.contDiffAt (R.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
        exact (hu'.hasDerivAt.sub (hDL y hy)).deriv
      have hDiff := (hu.derivWithin (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
      have hdd' : deriv (deriv d) z = deriv (deriv (fun y => L (u y))) z - L (DD z) :=
        ((hDiff.hasDerivAt.sub (hDDL z hz)).congr_of_eventuallyEq
          (by
            filter_upwards [R.isOpen.mem_nhds hz] with y hy
            exact hd' y hy)).deriv
      have hOrig := (hWeak L).2 hz
      have hV := congrArg L (hVec z hz)
      simp only [map_add,map_smul,smul_eq_mul] at hV
      change a z * deriv (deriv d) z + b z * deriv d z = 0
      rw [hdd',hd' z hz]
      change a z*deriv (deriv (fun y => L (u y))) z + b z*deriv (fun y => L (u y)) z = L (w z) at hOrig
      linarith only [hOrig,hV]
    have hz := scalar_eq_zero_of_twoZeros_of_zero_generator R hc hr hcr hd hDG
      (by simp [hVc]) (by simp [hVr]) hx
    exact sub_eq_zero.mp hz
  refine ⟨hV₂.congr heq,?_⟩
  intro z hz
  have hD' (y : ℝ) (hy : y ∈ I) : HasDerivAt u (D y) y :=
    (hVD y hy).congr_of_eventuallyEq (by
      filter_upwards [R.isOpen.mem_nhds hy] with z hz
      exact heq hz)
  have hDD' : HasDerivAt (deriv u) (DD z) z := (hDDD z hz).congr_of_eventuallyEq (by
    filter_upwards [R.isOpen.mem_nhds hz] with y hy
    exact (hD' y hy).deriv)
  change a z • deriv (deriv u) z + b z • deriv u z = w z
  rw [(hD' z hz).deriv,hDD'.deriv]
  exact hVec z hz

/-- Smooth coefficients and a sequence of second-order vector equations
give arbitrary classical spatial derivatives of every vector row. -/
theorem contDiffOn_of_vectorGenerator_chain
    {I : Set ℝ} (hI : IsOpen I) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (ha₀ : ∀ z ∈ I, a z ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → ℝ → E) (hC : ∀ j, ContDiffOn ℝ 2 (u j) I)
    (hJ : ∀ j, EqOn (fun z => a z • deriv (deriv (u j)) z + b z • deriv (u j) z)
      (u (j+1)) I) :
    ∀ j, ContDiffOn ℝ ∞ (u j) I := by
  have hSteps (n : ℕ) : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (u j) I := by
    induction n with
    | zero =>
        intro j
        exact (hC j).of_le (by norm_num)
    | succ n ih =>
        intro j
        have hn : ContDiffOn ℝ (n+1 : ℕ) (u j) I := ih j
        have hn' : ContDiffOn ℝ n (deriv (u j)) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
            (show ContDiffOn ℝ ((n : ℕ∞ω)+1) (u j) I from by exact_mod_cast hn) |>.2.2
        have hSecond : ContDiffOn ℝ n (deriv (deriv (u j))) I := by
          have hr : ContDiffOn ℝ n (fun z => (a z)⁻¹ • (u (j+1) z - b z • deriv (u j) z)) I :=
            ((ha.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).inv ha₀).smul
              (((ih (j+1)).of_le (by exact_mod_cast (Nat.le_succ n))).sub
                ((hb.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).smul hn'))
          apply hr.congr
          intro z hz
          have he := hJ j hz
          change a z • deriv (deriv (u j)) z + b z • deriv (u j) z = u (j+1) z at he
          rw [← he,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (ha₀ z hz),one_smul]
        have hPrev := (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
          (show ContDiffOn ℝ (1 + 1) (u j) I from hC j)
        have hNext : ContDiffOn ℝ ((n : ℕ∞ω)+1) (deriv (u j)) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
            ⟨hPrev.2.2.differentiableOn one_ne_zero,by simp,hSecond⟩
        have hAll : ContDiffOn ℝ (((n : ℕ∞ω)+1)+1) (u j) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr ⟨hPrev.1,by simp,hNext⟩
        exact_mod_cast hAll
  intro j
  apply contDiffOn_infty.mpr
  intro n
  exact (hSteps n j).of_le (by exact_mod_cast (Nat.le_succ n))

end InterlacingDiffusions
