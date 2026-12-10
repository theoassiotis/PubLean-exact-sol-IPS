module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockContinuity

/-! Scalar evaluation recovers joint continuity of the actual
continuous-linear spatial jets. -/

@[expose] public section
noncomputable section

open Set

namespace InterlacingDiffusions.Analysis.C12JointFamilyOn

variable {A : Type*} [TopologicalSpace A]

/-- For scalar source space, joint continuity of the first and second
spatial jets evaluated at one is equivalent to joint operator continuity
of those jets. This packages the forward implication. -/
def of_scalar_evaluations {D : Set (ℝ × ℝ)} {F : A → ℝ → ℝ → ℝ}
    (J : ∀ z, C12JetsOn D (F z))
    (hv : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) (D ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2).time q.1.1 q.1.2) (D ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2).space q.1.1 q.1.2 1) (D ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2).hessian q.1.1 q.1.2 1 1) (D ×ˢ univ)) :
    C12JointFamilyOn D F := by
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  have hL (X : ℝ →L[ℝ] ℝ) : L (X 1) = X := L.apply_symm_apply X
  have hLL (X : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) : LL (X 1) = X := LL.apply_symm_apply X
  refine ⟨J,hv,ht,?_,?_⟩
  · exact (L.continuous.comp_continuousOn hx).congr (fun _ _ => (hL _).symm)
  · exact (LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hxx)).congr
      (fun q _ => by
        change (J q.2).hessian q.1.1 q.1.2 =
          LL (L ((J q.2).hessian q.1.1 q.1.2 1 1))
        rw [hL,hLL])

/-- A continuous map of terminal parameters preserves all genuine
joint source and terminal jets. -/
def comp_terminal
    {A' E : Type*} [TopologicalSpace A'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℝ × E)} {F : A → ℝ → E → ℝ}
    (J : C12JointFamilyOn D F) (f : A' → A) (hf : Continuous f) :
    C12JointFamilyOn D (fun z t x => F (f z) t x) where
  jets z := J.jets (f z)
  value := J.value.comp (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn
    (fun _ h => ⟨h.1, mem_univ _⟩)
  time := J.time.comp (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn
    (fun _ h => ⟨h.1, mem_univ _⟩)
  space := J.space.comp (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn
    (fun _ h => ⟨h.1, mem_univ _⟩)
  hessian := J.hessian.comp (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn
    (fun _ h => ⟨h.1, mem_univ _⟩)

end InterlacingDiffusions.Analysis.C12JointFamilyOn
