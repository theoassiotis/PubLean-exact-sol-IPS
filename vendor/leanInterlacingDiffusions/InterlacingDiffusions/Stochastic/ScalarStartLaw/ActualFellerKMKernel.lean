module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMChamberSemigroup

/-! The canonical density supplies the actual strict interior
Karlin–McGregor semigroups, including their time-zero identities. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "d" => (fun q : I × ScalarPositiveTime =>
  actualLifetimeRegularDensity F R hNull hc hk q.2.val q.1.val)

/-- The genuine Karlin–McGregor kernel on the strict physical chamber. -/
def actualFellerKMKernel {n : ℕ} (t : ℝ≥0) :
    Kernel (interiorStrictChamber I n) (interiorStrictChamber I n) :=
  lifetimeKMInteriorTransition d R.isOpen t

local notation "K" => actualFellerKMKernel F R hNull hc hk

@[simp] theorem actualFellerKMKernel_zero {n : ℕ} :
    actualFellerKMKernel (n := n) F R hNull hc hk 0 = Kernel.id := by
  simp only [actualFellerKMKernel,lifetimeKMInteriorTransition_zero]

theorem actualFellerKMKernel_add {n : ℕ} (s t : ℝ≥0) :
    actualFellerKMKernel (n := n) F R hNull hc hk (s+t) =
      K t ∘ₖ K s := by
  exact lifetimeKMInteriorTransition_add_of_regular d F R hc (fun N _ hN => hNull N hN)
    (actualLifetimeRegularDensity_measurable F R hNull hc hk)
    (fun q z => (actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).2.1 q.1 z)
    (fun q => ((actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).1 q.1).2) s t

theorem actualFellerKMKernel_map {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber I n) :
    Measure.map Subtype.val (K t x) = actualLifetimeRegularKMMeasure F R hNull hc hk t x.val := by
  let q : interiorStrictChamber I n × ScalarPositiveTime := (x,⟨t,ht⟩)
  have hMeas := actualLifetimeRegularDensity_measurable F R hNull hc hk
  have hLive := (lifetimeKMPositiveKernel_properties_of_regular d F R hc
    (fun N _ hN => hNull N hN) hMeas
    (fun q z => (actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).2.1 q.1 z)
    (fun q => ((actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).1 q.1).2) q).2.2
  rw [actualFellerKMKernel,lifetimeKMInteriorTransition_apply_pos d R.isOpen ⟨t,ht⟩ x,
    lifetimeKMInteriorPositiveKernel_map d R.isOpen q hLive,
    lifetimeKMPositiveKernel_apply d R.isOpen.measurableSet hMeas q]
  unfold actualLifetimeRegularKMMeasure lifetimeKMPositiveDensity determinantKernel
  have hx (i : Fin n) : x.val i ∈ I := x.property.2 i
  simp only [q,realStartDensity,hx,dite_true]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
