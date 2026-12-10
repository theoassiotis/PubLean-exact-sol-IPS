module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMKernel

/-! The literal canonical determinant row on a weakly ordered starting
configuration, with its actual interior-lifetime collision killing. -/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

/-- The actual canonical Karlin–McGregor density row, including weak starts. -/
def actualLifetimeRegularKMMeasure {n : ℕ} (t : ℝ≥0) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
    (fun z => ENNReal.ofReal (determinantKernel (p t) x z))

/-- For a weakly ordered interior start this row is the law from actual
independent diffusion paths killed on collision and scalar lifetime. -/
theorem actualLifetimeRegularKMMeasure_eq_collisionKilled {n : ℕ}
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {D : Fin n → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hD : ∀ i, IsBrownianReal (D i) Q} {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
    {hindD : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (𝒢 s) Q}
    (hNullQ : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω - D i s ω) inferInstance) (𝒢 s) Q)
    (x : Fin n → I) (hx : Monotone (fun i => (x i).val)) (t : ℝ≥0) (ht : 0 < t)
    (L : ∀ i, ScalarInteriorExhaustion I (x i).val)
    (K : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (L i)) :
    actualLifetimeRegularKMMeasure F R hNull hc hk t (fun i => (x i).val) =
      lifetimeCollisionKilledLaw Q (fun r ω i => (K i).path r ω)
        (fun i => (K i).lifetime) t := by
  let T : ScalarPositiveTime := ⟨t, ht⟩
  have hp : ∀ i, Measurable (p t (x i).val) := fun i =>
    (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun z : ℝ => ((x i, T), z)))
  have hP := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  exact (lifetime_source_karlinMcGregor_of_monotone (D := D) (𝒢 := 𝒢)
    (hD := hD) (hDa := hDa) (hindD := hindD) F R hc (fun N _ hN => hNull N hN)
    hNullQ hPaths hVector x hx t ht L K _ hp
    (fun i z => hP.2.1 (x i) z) (fun i => (hP.1 (x i)).2)).2.symm

/-- The actual weak-start determinant law is supported inside the scalar
interior and has at most unit mass. Colliding starts have zero mass. -/
theorem actualLifetimeRegularKMMeasure_properties {n : ℕ}
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) (hxOrder : Monotone x) (t : ℝ≥0) (ht : 0 < t) :
    let law := actualLifetimeRegularKMMeasure F R hNull hc hk t x
    law univ ≤ 1 ∧ (∀ᵐ z ∂law, z ∈ scalarInteriorProduct I n) := by
  let law := actualLifetimeRegularKMMeasure F R hNull hc hk t x
  change law univ ≤ 1 ∧ (∀ᵐ z ∂law, z ∈ scalarInteriorProduct I n)
  by_cases hstrict : StrictMono x
  · let X : interiorStrictChamber I n := ⟨x, hstrict, hx⟩
    let T : ScalarPositiveTime := ⟨t, ht⟩
    let d (q : I × ScalarPositiveTime) (z : ℝ) := p q.2.val q.1.val z
    have hMeas : Measurable (uncurry d) := actualLifetimeRegularDensity_measurable F R hNull hc hk
    have hNonneg (q : I × ScalarPositiveTime) (z : ℝ) : 0 ≤ d q z :=
      (actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).2.1 q.1 z
    have hRows (q : I × ScalarPositiveTime) : F.kernel R (q.1,q.2.val) =
        volume.withDensity (fun z => ENNReal.ofReal (d q z)) :=
      ((actualLifetimeRegularDensity_properties F R hNull hc hk q.2.property).1 q.1).2
    have hLaw : lifetimeKMPositiveKernel d (X,T) = law := by
      rw [lifetimeKMPositiveKernel_apply d R.isOpen.measurableSet hMeas (X,T)]
      unfold law actualLifetimeRegularKMMeasure lifetimeKMPositiveDensity determinantKernel
      simp only [X, T, realStartDensity, hx, dite_true, d]
    obtain ⟨_, hMass, hsupp⟩ := lifetimeKMPositiveKernel_properties_of_regular d F R hc
      (fun N _ hN => hNull N hN) hMeas hNonneg hRows (X,T)
    rw [← hLaw]
    exact ⟨hMass, hsupp.mono fun _ hz => hz.2⟩
  · have hn : ¬ Injective x := fun hi => hstrict (hxOrder.strictMono_of_injective hi)
    obtain ⟨i, j, hEq, hne⟩ := Function.not_injective_iff.mp hn
    have hd (z : Fin n → ℝ) : determinantKernel (p t) x z = 0 := by
      unfold determinantKernel
      apply Matrix.det_zero_of_row_eq hne
      funext k
      exact congrArg (fun r => p t r (z k)) hEq
    simp [law, actualLifetimeRegularKMMeasure, hd]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
