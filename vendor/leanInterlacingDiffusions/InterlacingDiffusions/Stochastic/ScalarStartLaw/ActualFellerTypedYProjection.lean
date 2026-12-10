module

public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel

/-! The actual block kernels project to the typed strict dual
Karlin–McGregor kernel in both source nonregular endpoint regimes. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Khat" => actualFellerKMKernel G R.dual hNull hc kd

theorem actualFellerKMKernel_subprobability {n : ℕ}
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    actualFellerKMKernel F R hNull hc hk t x univ ≤ 1 :=
  lifetimeKMInteriorTransition_mass_le_one_of_regular
    (fun q : I × ScalarPositiveTime =>
      actualLifetimeRegularDensity F R hNull hc hk q.2.val q.1.val)
    F R hc (fun N _ hN => hNull N hN)
    (actualLifetimeRegularDensity_measurable F R hNull hc hk)
    (fun q z => (actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).2.1 q.1 z)
    (fun q => ((actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).1 q.1).2) t x

theorem actualFellerKMKernel_isFinite {n : ℕ} (t : ℝ≥0) :
    IsFiniteKernel (actualFellerKMKernel (n := n) F R hNull hc hk t) :=
  ⟨⟨1,ENNReal.one_lt_top,actualFellerKMKernel_subprobability F R hNull hc hk t⟩⟩

section Unequal
variable {n : ℕ}
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "Ψ" => liveYProjectionKernel weak I I

/-- The actual unequal projection `Ψ ∘ₖ Qₜ = ŴPₜ ∘ₖ Ψ`, at every
nonnegative time, with strict surviving Y as codomain. -/
theorem actualUnequalFellerBlockKernel_project_y {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    Ψ ∘ₖ actualUnequalFellerBlockKernel F G R hNull hc hk t = Khat t ∘ₖ Ψ := by
  by_cases ht : 0 < t
  · apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
    intro z
    exact (actualUnequalFellerBlockKernel_map_snd F G R hNull hc hk hv hl hu ht z).trans
      (actualFellerKMKernel_map G R.dual hNull hc kd ht (liveYProjection z)).symm
  · have h₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    have hz : actualUnequalFellerBlockKernel (n := n) F G R hNull hc hk 0 = Kernel.id :=
      actualFellerBlockKernel_zero F G R hNull hc hk weak
        (fun i j => if i.val ≤ j.val then 1 else 0) (isClosed_unequalInterlacing n)
    rw [h₀,hz,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]

end Unequal

section Equal
variable {n : ℕ}
local notation "weak" => {z : (Fin n → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2}
local notation "Ψ" => liveYProjectionKernel weak I I

/-- The actual equal-size projection onto the typed strict Y chamber,
including the time-zero identity. -/
theorem actualEqualFellerBlockKernel_project_y {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    Ψ ∘ₖ actualEqualFellerBlockKernel F G R hNull hc hk t = Khat t ∘ₖ Ψ := by
  by_cases ht : 0 < t
  · apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
    intro z
    exact (actualEqualFellerBlockKernel_map_snd F G R hNull hc hk hv hl hu ht z).trans
      (actualFellerKMKernel_map G R.dual hNull hc kd ht (liveYProjection z)).symm
  · have h₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    have hz : actualEqualFellerBlockKernel (n := n) F G R hNull hc hk 0 = Kernel.id :=
      actualFellerBlockKernel_zero F G R hNull hc hk weak
        (fun i j => if i.val < j.val then 1 else 0) (isClosed_equalInterlacing n)
    rw [h₀,hz,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
