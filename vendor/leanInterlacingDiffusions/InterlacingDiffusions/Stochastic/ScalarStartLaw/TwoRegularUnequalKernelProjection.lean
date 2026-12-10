module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Kernel.LiveYProjection

/-! The actual unequal two-wall kernel at every nonnegative time and
its projection to the killed dual Karlin–McGregor law. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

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
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

variable {n : ℕ}

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Live" => twoRegularUnequalBlockLiveSet l u n
local notation "Ψ" => liveYProjectionKernel weak J I
local notation "kd" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "K" => actualFellerKMKernel G (dualInteriorRegular (E := E)) hNull hc kd
local notation "Q" => F.actualTwoRegularUnequalBlockKernel (n := n) hlu hNull Lb hb R G hc

/-- The determinant kernel for positive time and the identity at zero
on the live carrier with both physical reflecting walls. -/
def actualTwoRegularUnequalSemigroupKernel (t : ℝ≥0) : Kernel Live Live :=
  if ht : t = 0 then Kernel.id else Q ⟨t,pos_iff_ne_zero.mpr ht⟩

local notation "S" => F.actualTwoRegularUnequalSemigroupKernel (n := n) hlu hNull Lb hb R G hc

@[simp] theorem actualTwoRegularUnequalSemigroupKernel_zero : S 0 = Kernel.id := by
  simp [actualTwoRegularUnequalSemigroupKernel]

/-- At positive time the all-time kernel is the literal unequal-size
block kernel. -/
theorem actualTwoRegularUnequalSemigroupKernel_pos (t : ℝ≥0) (ht : 0 < t) :
    S t = Q ⟨t,ht⟩ := by
  simp only [actualTwoRegularUnequalSemigroupKernel,dite_eq_right ht.ne']

/-- Every genuine killed row, including the time-zero identity, is finite. -/
theorem actualTwoRegularUnequalSemigroupKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (S t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualTwoRegularUnequalSemigroupKernel_zero hlu hNull Lb hb R G hc]
    infer_instance
  · rw [F.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull Lb hb R G hc t ht]
    exact F.actualTwoRegularUnequalBlockKernel_isFinite hlu hNull Lb hb R G hc ⟨t,ht⟩

/-- The lower observation of the positive-time block is the autonomous
dual killed Karlin–McGregor kernel (Proposition 2.15). -/
theorem actualTwoRegularUnequalBlockKernel_project_y (t : ScalarPositiveTime) :
    Ψ ∘ₖ Q t = K t.val ∘ₖ Ψ := by
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
  intro z
  exact (F.map_snd_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc t z).trans
    (actualFellerKMKernel_map G (dualInteriorRegular (E := E)) hNull hc kd t.property
      (liveYProjection z)).symm

/-- Projection of the actual unequal kernel to the strict dual chamber
holds at all times, including for either physical primal wall start. -/
theorem actualTwoRegularUnequalSemigroupKernel_project_y (t : ℝ≥0) :
    Ψ ∘ₖ S t = K t ∘ₖ Ψ := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualTwoRegularUnequalSemigroupKernel_zero,actualFellerKMKernel_zero,
      Kernel.id_comp]
    exact Kernel.comp_id Ψ
  · rw [F.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull Lb hb R G hc t ht]
    exact F.actualTwoRegularUnequalBlockKernel_project_y hlu hNull Lb hb R G hc ⟨t,ht⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
