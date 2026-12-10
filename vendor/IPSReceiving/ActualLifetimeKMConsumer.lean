import ExactSolIPS.DoobTilt
import ScalarFellerConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section

variable {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {n : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
  {D : Fin n → ℝ≥0 → Ξ → ℝ} {G : Filtration ℝ≥0 mΞ}
  {hD : ∀ i, IsBrownianReal (D i) Q} {hDa : ∀ i, StronglyAdapted G (D i)}
  {hindD : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (G s) Q}

/-- The actual independent scalar paths killed at collision and scalar
lifetime have the source determinant density against the IPS chamber
reference. The determinant's a.e. sign is part of the conclusion. A weak
start with a collision gives the actual zero killed row. -/
theorem actualKilledLaw_eq_IPS_chamberDensity
    (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hNullQ : ∀ U : Set Ξ, Q U = 0 → MeasurableSet[G 0] U)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => D i t ω - D i s ω) inferInstance) (G s) Q)
    (x : Fin n → I.carrier) (hx : Monotone (fun i => (x i).val)) (t : ℝ≥0) (ht : 0 < t)
    (L : ∀ i, ScalarInteriorExhaustion I.carrier (x i).val)
    (K : ∀ i, ScalarInteriorFamily Q (D i) (hD i) G (hDa i) (hindD i) C.a C.b (L i)) :
    let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
    let X := fun i => (x i).val
    let kill := lifetimeCollisionKilledLaw Q (fun r ω i => (K i).path r ω)
      (fun i => (K i).lifetime) t
    (0 ≤ᵐ[chamberLebesgue I n] scalarTransitionDeterminant p (t : ℝ) X) ∧
    kill = (chamberLebesgue I n).withDensity
      (fun z => ENNReal.ofReal (scalarTransitionDeterminant p (t : ℝ) X z)) := by
  let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
  let f := actualLifetimeRegularDensity H R hNull hc hk t
  let X := fun i => (x i).val
  let U := scalarInteriorProduct I.carrier n
  let ν := (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (InterlacingDiffusions.strictChamber n)
  let qRow := ν.withDensity fun z => ENNReal.ofReal (determinantKernel f X z)
  have hDet : scalarTransitionDeterminant p (t : ℝ) X = determinantKernel f X := by
    funext z
    simp only [scalarTransitionDeterminant, determinantKernel, p, f, Real.toNNReal_coe]
    rfl
  have hU : MeasurableSet U := measurableSet_scalarInteriorProduct R.isOpen.measurableSet n
  have hLeb : chamberLebesgue I n = ν.restrict U := by
    unfold chamberLebesgue ν
    rw [Measure.restrict_restrict hU]
    rfl
  have hInside : ∀ᵐ z ∂qRow, z ∈ U :=
    (actualLifetimeRegularKMMeasure_properties H R hNull hc hk X (fun i => (x i).property) hx t ht).2
  have hDensityProp := actualLifetimeRegularDensity_properties H R hNull hc hk ht
  have hf : ∀ i, Measurable (f (x i).val) := fun i =>
    (actualLifetimeRegularDensity_measurable H R hNull hc hk).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun y : ℝ => ((x i, (⟨t, ht⟩ : {s : ℝ≥0 // 0 < s})), y)))
  have h := lifetime_source_karlinMcGregor_of_monotone H R hc (fun A _ hA => hNull A hA)
    hNullQ hPaths hVector x hx t ht L K f hf
    (fun i z => hDensityProp.2.1 (x i) z) (fun i => (hDensityProp.1 (x i)).2)
  change _ ∧ lifetimeCollisionKilledLaw Q (fun r ω i => (K i).path r ω)
    (fun i => (K i).lifetime) t = _
  rw [hDet, hLeb]
  refine ⟨ae_restrict_of_ae h.1, h.2.trans ?_⟩
  change qRow = _
  calc
    _ = qRow.restrict U := (Measure.restrict_eq_self_of_ae_mem hInside).symm
    _ = _ := by unfold qRow; rw [restrict_withDensity hU]

/-- The scalar survival condition drops out under Definition 1.1. This
uses actual infinite lifetimes of all independent coordinate constructions
on one probability-one event. The collision time includes the endpoint and
time zero, as in the Karlin–McGregor producer. -/
theorem lifetimeCollisionKilledLaw_eq_collision_only_of_standing
    {C₁ : Coefficients} {m : ℕ} (h : Standing I C₁ m) (j : Fin m)
    (x : Fin n → I.carrier) (t : ℝ≥0) (L : ∀ i, ScalarInteriorExhaustion I.carrier (x i).val)
    (K : ∀ i, ScalarInteriorFamily Q (D i) (hD i) G (hDa i) (hindD i)
      (C₁.atLevel m (j.val + 1)).a (C₁.atLevel m (j.val + 1)).b (L i)) :
    let X : ℝ≥0 → Ξ → Fin n → ℝ := fun r ω i => (K i).path r ω
    lifetimeCollisionKilledLaw Q X (fun i => (K i).lifetime) t =
      Measure.map (X t) (Q.restrict (collisionEvent X t)ᶜ) := by
  let X : ℝ≥0 → Ξ → Fin n → ℝ := fun r ω i => (K i).path r ω
  have hInfinite : ∀ᵐ ω ∂Q, ∀ i, (K i).lifetime ω = ⊤ :=
    ae_all_iff.mpr fun i => levelLifetime_eq_top_of_standing h j (K i)
  have hSet : ((collisionEvent X t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (K i).lifetime ω})
      =ᵐ[Q] (collisionEvent X t)ᶜ := by
    filter_upwards [hInfinite] with ω hω
    have hs : ∀ i, (t : WithTop ℝ≥0) < (K i).lifetime ω := fun i => by
      rw [hω i]
      exact WithTop.coe_lt_top t
    change (ω ∈ (collisionEvent X t)ᶜ ∧
      (∀ i, (t : WithTop ℝ≥0) < (K i).lifetime ω)) = (ω ∈ (collisionEvent X t)ᶜ)
    exact propext ⟨And.left, fun hmem => ⟨hmem, hs⟩⟩
  change Measure.map (X t) (Q.restrict ((collisionEvent X t)ᶜ ∩
    {ω | ∀ i, (t : WithTop ℝ≥0) < (K i).lifetime ω})) = _
  rw [Measure.restrict_congr_set hSet]

#print axioms actualKilledLaw_eq_IPS_chamberDensity
#print axioms lifetimeCollisionKilledLaw_eq_collision_only_of_standing
