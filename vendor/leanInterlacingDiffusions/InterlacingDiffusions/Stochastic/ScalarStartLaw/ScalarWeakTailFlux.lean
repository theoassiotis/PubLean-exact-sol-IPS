module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! A local distributional identification for the actual tail and a
continuous interior flux. Compact test functions permit Fubini on
bounded rectangles. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions.Stochastic

/-- Pairing the tail increment with compact tests determines the pointwise
interior increment. The compact window may depend on the test. -/
theorem eqOn_tail_sub_eq_intervalIntegral_of_weak_flux
    {I : Set ℝ} (hO : IsOpen I) {U W : ℝ → ℝ → ℝ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hUtime : ∀ r > 0, ContinuousOn (U r) I)
    (hW : ContinuousOn (uncurry W) (Ioi (0 : ℝ) ×ˢ I))
    (hWeak : ∀ (ψ : ℝ → ℝ) (_ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ),
      HasCompactSupport ψ → tsupport ψ ⊆ I →
      ∃ l u : ℝ, l ≤ u ∧ Icc l u ⊆ I ∧ tsupport ψ ⊆ Ioo l u ∧
        (∫ x, ψ x * U t x) = (∫ x, ψ x * U s x) + ∫ r in s..t, ∫ x in l..u, ψ x * W r x) :
    EqOn (fun x => U t x - U s x) (fun x => ∫ r in s..t, W r x) I := by
  have hWX : ContinuousOn (uncurry (fun x r => W r x)) (I ×ˢ Icc s t) :=
    hW.comp continuous_swap.continuousOn (fun _ h => ⟨hs.trans_le h.2.1,h.1⟩)
  have hIntCont : ContinuousOn (fun x => ∫ r in s..t, W r x) I :=
    ScalarStartLaw.OneWallLifetimeKernelFamily.continuousOn_intervalIntegral_param hst hWX
      continuousOn_const continuousOn_const (fun _ _ => ⟨le_rfl,hst⟩) (fun _ _ => ⟨hst,le_rfl⟩)
  let Z (x : ℝ) := U t x - U s x - ∫ r in s..t, W r x
  have hZ : ContinuousOn Z I := ((hUtime t (hs.trans_le hst)).sub (hUtime s hs)).sub hIntCont
  have hTest (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hK : HasCompactSupport ψ) (hKI : tsupport ψ ⊆ I) :
      (∫ x, ψ x • Z x) = 0 := by
    obtain ⟨l,u,hlu,hI,hSup,hTestEq⟩ := hWeak ψ hψ hK hKI
    have hOut (x : ℝ) (hx : x ∉ Ioo l u) : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hSup h))
    have hSwitch : (∫ r in s..t, ∫ x in l..u, ψ x * W r x) =
        ∫ x in l..u, ψ x * (∫ r in s..t, W r x) := by
      simp only [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hlu]
      have hI₁ : Integrable (fun pair : ℝ × ℝ => ψ pair.2 * W pair.1 pair.2)
          ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc l u))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        apply IntegrableOn.mono_set ?_ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        exact ((hψ.continuous.comp continuous_snd).continuousOn.mul
          (hW.mono (fun _ h => ⟨hs.trans_le h.1.1,hI h.2⟩))).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [integral_integral_swap (f := fun r x => ψ x * W r x) hI₁]
      simp_rw [integral_const_mul]
    rw [hSwitch] at hTestEq
    have hRestrict (g : ℝ → ℝ) : (∫ x, ψ x * g x) = ∫ x in l..u, ψ x * g x := by
      rw [intervalIntegral.integral_of_le hlu,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ Ioc l u
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          change ψ x * g x = 0
          rw [hOut x (fun h => hx ⟨h.1,h.2.le⟩),zero_mul]
    rw [← hRestrict] at hTestEq
    have hIntProduct (g : ℝ → ℝ) (hg : ContinuousOn g I) :
        Integrable (fun x => ψ x * g x) volume := by
      have hi : IntegrableOn (fun x => ψ x * g x) (Icc l u) :=
        (hψ.continuous.continuousOn.mul (hg.mono hI)).integrableOn_compact isCompact_Icc
      refine (hi.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Icc l u
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        change 0 = ψ x * g x
        rw [hOut x (fun h => hx (Ioo_subset_Icc_self h)),zero_mul]
    have hAtT := hIntProduct (U t) (hUtime t (hs.trans_le hst))
    have hAtS := hIntProduct (U s) (hUtime s hs)
    have hA := hIntProduct (fun x => ∫ r in s..t, W r x) hIntCont
    have hEq (x : ℝ) : ψ x • Z x =
        (ψ x * U t x - ψ x * U s x) - ψ x * (∫ r in s..t, W r x) := by
      simp only [Z,smul_eq_mul]
      ring
    simp_rw [hEq]
    rw [integral_sub (f := fun x => ψ x * U t x - ψ x * U s x)
      (g := fun x => ψ x * ∫ r in s..t, W r x) (hAtT.sub hAtS) hA,
      integral_sub (f := fun x => ψ x * U t x) (g := fun x => ψ x * U s x) hAtT hAtS]
    linarith only [hTestEq]
  have hAe := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hZ.locallyIntegrableOn hO.measurableSet) hTest
  have hAe' : Z =ᵐ[volume.restrict I] (fun _ => 0) :=
    (ae_restrict_iff' hO.measurableSet).2 hAe
  have hzEq := Measure.eqOn_open_of_ae_eq hAe' hO hZ continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (hzEq hx)


end InterlacingDiffusions.Stochastic
