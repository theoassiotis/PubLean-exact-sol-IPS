module

public import InterlacingDiffusions.Kernel.MarkovFunctions
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! An ambient Markov presentation of transition rows supported in the
weak edge chamber. The complement is held fixed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {V : Type*} [MeasurableSpace V] {D : Set V}
  (K : ℝ≥0 → Kernel V V) (hD : MeasurableSet D)

/-- The lag-zero identity and the positive-lag kernel on the edge states.
Off the edge chamber take the identity, so the ambient kernel is Markov. -/
def completedEdgeTimeKernel (t : ℝ≥0) : Kernel V V := by
  classical
  exact if t = 0 then Kernel.id else Kernel.piecewise hD (K t) Kernel.id

variable {K hD}

theorem completedEdgeTimeKernel_apply {t : ℝ≥0} (ht : 0 < t) {x : V} (hx : x ∈ D) :
    completedEdgeTimeKernel K hD t x = K t x := by
  simp [completedEdgeTimeKernel,ht.ne',Kernel.piecewise_apply,hx]

theorem completedEdgeTimeKernel_apply_outside (t : ℝ≥0) {x : V} (hx : x ∉ D) :
    completedEdgeTimeKernel K hD t x = Measure.dirac x := by
  by_cases ht : t = 0 <;> simp [completedEdgeTimeKernel,ht,Kernel.piecewise_apply,hx,Kernel.id_apply]

theorem completedEdgeTimeKernel_comp_measure {t : ℝ≥0} (ht : 0 < t) {μ : Measure V}
    (hμ : ∀ᵐ x ∂μ, x ∈ D) : completedEdgeTimeKernel K hD t ∘ₘ μ = K t ∘ₘ μ :=
  Measure.comp_congr (hμ.mono fun _ hx => completedEdgeTimeKernel_apply ht hx)

variable (K hD)

/-- Complete the edge semigroup on the ambient space, retaining literal
transitions on the weak chamber and taking the identity at lag zero. -/
def completedEdgeMarkovFamily
    (hMass : ∀ t > 0, ∀ x ∈ D, K t x univ = 1)
    (hSupport : ∀ t > 0, ∀ x ∈ D, ∀ᵐ y ∂K t x, y ∈ D)
    (hComp : ∀ s > 0, ∀ t > 0, ∀ x ∈ D, (K t ∘ₖ K s) x = K (s+t) x) :
    MarkovTransitionFamily V where
  kernel := fun s t => completedEdgeTimeKernel K hD (t-s)
  markov := by
    intro s t
    have hm (r : ℝ≥0) : IsMarkovKernel (completedEdgeTimeKernel K hD r) := by
      refine ⟨fun x => ⟨?_⟩⟩
      by_cases hx : x ∈ D
      · rcases eq_zero_or_pos r with hr | hr
        · simp [completedEdgeTimeKernel,hr]
        · rw [completedEdgeTimeKernel_apply hr hx]
          exact hMass r hr x hx
      · rw [completedEdgeTimeKernel_apply_outside r hx]
        simp
    exact hm (t-s)
  identity := by intro s; simp [completedEdgeTimeKernel]
  composition := by
    intro s t u hst htu
    have hadd : (t-s)+(u-t) = u-s := by
      simpa only [add_comm] using tsub_add_tsub_cancel htu hst
    rw [← hadd]
    rcases eq_zero_or_pos (t-s) with h₁ | h₁
    · simp [h₁,completedEdgeTimeKernel]
    rcases eq_zero_or_pos (u-t) with h₂ | h₂
    · simp [h₂,completedEdgeTimeKernel]
    ext1 x
    by_cases hx : x ∈ D
    · rw [Kernel.comp_apply,completedEdgeTimeKernel_apply h₁ hx,
        completedEdgeTimeKernel_apply (add_pos h₁ h₂) hx,
        ← hComp _ h₁ _ h₂ x hx,Kernel.comp_apply]
      exact Measure.bind_congr_right (by
        filter_upwards [hSupport _ h₁ x hx] with y hy
        exact completedEdgeTimeKernel_apply h₂ hy)
    · rw [Kernel.comp_apply,completedEdgeTimeKernel_apply_outside _ hx,
        Measure.dirac_bind (Kernel.measurable _),completedEdgeTimeKernel_apply_outside _ hx,
        completedEdgeTimeKernel_apply_outside _ hx]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
