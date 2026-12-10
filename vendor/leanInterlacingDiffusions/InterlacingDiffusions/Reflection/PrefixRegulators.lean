module

public import InterlacingDiffusions.Reflection.RegulatorUniqueness

/-! Uniqueness of the original Stieltjes regulators on a prefix. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

private theorem stopped_contact_null_of_restrict (k : StieltjesFunction ℝ≥0)
    (f g : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (h : ∀ᵐ t ∂k.measure.restrict (Iic T), f t = g t) :
    (stoppedStieltjes k T).measure {t | stoppedContinuous f T t < stoppedContinuous g T t} = 0 := by
  rw [stoppedStieltjes_measure]
  have he : ∀ᵐ t ∂k.measure.restrict (Iic T), ¬ stoppedContinuous f T t < stoppedContinuous g T t := by
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hT
    change t ≤ T at hT
    rw [stoppedContinuous_apply,stoppedContinuous_apply,min_eq_left hT,ht]
    exact lt_irrefl _
  simpa only [not_not] using ae_iff.mp he

private def twoWallPrefix (X l u : C(ℝ≥0, ℝ))
    (L U : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (hLc : Continuous L) (hUc : Continuous U) (hL₀ : L 0 = 0) (hU₀ : U 0 = 0)
    (hL : ∀ t ≤ T, l t ≤ X t) (hU : ∀ t ≤ T, X t ≤ u t)
    (hCL : ∀ᵐ t ∂L.measure.restrict (Iic T), X t = l t)
    (hCU : ∀ᵐ t ∂U.measure.restrict (Iic T), X t = u t) :
    TwoWallSolution (stoppedContinuous ⟨fun t => X t-L t+U t,(X.continuous.sub hLc).add hUc⟩ T)
      (stoppedContinuous l T) (stoppedContinuous u T) where
  path := stoppedContinuous X T
  lowerPush := stoppedStieltjes L T
  upperPush := stoppedStieltjes U T
  continuous_lower := continuous_stoppedStieltjes _ hLc T
  continuous_upper := continuous_stoppedStieltjes _ hUc T
  lower_zero := by simpa only [stoppedStieltjes_apply,zero_le,min_eq_left] using hL₀
  upper_zero := by simpa only [stoppedStieltjes_apply,zero_le,min_eq_left] using hU₀
  decomposition t := by
    change X (min t T) = X (min t T) - L (min t T) + U (min t T) + L (min t T) - U (min t T)
    ring
  lower_bound t := hL _ (min_le_right _ _)
  upper_bound t := hU _ (min_le_right _ _)
  lower_contact := stopped_contact_null_of_restrict L l X T (hCL.mono fun _ h => h.symm)
  upper_contact := stopped_contact_null_of_restrict U X u T hCU

/-- Common actual walls and equality of the path and signed net determine
both individual regulator prefixes from their restricted contact measures. -/
theorem regulators_eq_on_prefix_of_path_net_contact (X Y l u : C(ℝ≥0, ℝ))
    (L U L' U' : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (hLc : Continuous L) (hUc : Continuous U) (hL'c : Continuous L') (hU'c : Continuous U')
    (hL₀ : L 0 = 0) (hU₀ : U 0 = 0) (hL'₀ : L' 0 = 0) (hU'₀ : U' 0 = 0)
    (hL : ∀ t ≤ T, l t ≤ X t) (hU : ∀ t ≤ T, X t ≤ u t)
    (hL' : ∀ t ≤ T, l t ≤ Y t) (hU' : ∀ t ≤ T, Y t ≤ u t)
    (hCL : ∀ᵐ t ∂L.measure.restrict (Iic T), X t = l t)
    (hCU : ∀ᵐ t ∂U.measure.restrict (Iic T), X t = u t)
    (hCL' : ∀ᵐ t ∂L'.measure.restrict (Iic T), Y t = l t)
    (hCU' : ∀ᵐ t ∂U'.measure.restrict (Iic T), Y t = u t)
    (hsep : ∀ t ≤ T, l t < u t)
    (hPath : ∀ t ≤ T, X t = Y t)
    (hNet : ∀ t ≤ T, L t - U t = L' t - U' t) :
    ∀ t ≤ T, L t = L' t ∧ U t = U' t := by
  let S := twoWallPrefix X l u L U T hLc hUc hL₀ hU₀ hL hU hCL hCU
  let R := twoWallPrefix Y l u L' U' T hL'c hU'c hL'₀ hU'₀ hL' hU' hCL' hCU'
  have hInput : stoppedContinuous ⟨fun t => Y t-L' t+U' t,(Y.continuous.sub hL'c).add hU'c⟩ T =
      stoppedContinuous ⟨fun t => X t-L t+U t,(X.continuous.sub hLc).add hUc⟩ T := by
    ext t
    change Y (min t T) - L' (min t T) + U' (min t T) = X (min t T) - L (min t T) + U (min t T)
    linarith only [hPath _ (min_le_right t T),hNet _ (min_le_right t T)]
  have h := S.regulators_unique (R.reframe hInput rfl rfl)
    (fun t => hsep _ (min_le_right _ _))
  intro t ht
  refine ⟨?_,?_⟩
  · simpa only [S,R,twoWallPrefix,TwoWallSolution.reframe,stoppedStieltjes_apply,min_eq_left ht]
      using congrArg (fun v : StieltjesFunction ℝ≥0 => v t) h.1
  · simpa only [S,R,twoWallPrefix,TwoWallSolution.reframe,stoppedStieltjes_apply,min_eq_left ht]
      using congrArg (fun v : StieltjesFunction ℝ≥0 => v t) h.2

end InterlacingDiffusions.Reflection
