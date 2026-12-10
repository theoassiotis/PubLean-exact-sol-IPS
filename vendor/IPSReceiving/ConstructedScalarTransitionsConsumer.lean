import CanonicalScalarDynamicsConsumer

/-! A complete receiving `ScalarTransitions` from the actual canonical scalar
families: no intrinsic law-identification, Markov or smoothness premise. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
  (h : Standing I C N) (i : Fin N)
  (H : LifetimeScalarKernelFamily (C.atLevel N (i.val+1)).a
    (C.atLevel N (i.val+1)).b E hB F hBa hind)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
  (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)

/-- The actual same-basis scalar laws, transported to `ScalarSample`.
Exterior starts use the interior anchor only to make the family total. -/
def actualCanonicalScalarLaw (x : ℝ) : Process ScalarSample 1 := by
  classical
  exact if hx : x ∈ I.carrier then
    (nonarrivingFamilyProcess (H.interior ⟨x,hx⟩)
      (levelLifetime_eq_top_of_standing h i (H.interior ⟨x,hx⟩))).canonicalScalarProcess
  else (nonarrivingFamilyProcess (H.interior ⟨c,hc⟩)
    (levelLifetime_eq_top_of_standing h i (H.interior ⟨c,hc⟩))).canonicalScalarProcess

theorem actualCanonicalScalarLaw_of_mem (x : ℝ) (hx : x ∈ I.carrier) :
    actualCanonicalScalarLaw h i H hc x =
      (nonarrivingFamilyProcess (H.interior ⟨x,hx⟩)
        (levelLifetime_eq_top_of_standing h i (H.interior ⟨x,hx⟩))).canonicalScalarProcess := by
  simp only [actualCanonicalScalarLaw,dite_eq_left hx]

/-- No law, density, or martingale premise is added: all scalar
transition fields are proved from the supplied actual Brownian construction. -/
def constructedScalarTransitions : ScalarTransitions I (C.atLevel N (i.val+1)) where
  density := actualScalarDensity h i H hNull hc hk
  transition t z := actualScalarTransitionKernel h i H t z
  law := actualCanonicalScalarLaw h i H hc
  dynamics x hx := by
    rw [actualCanonicalScalarLaw_of_mem h i H hc x hx]
    apply Process.canonicalScalarProcess_isScalarDiffusion _ I _ x hNull
    exact isScalarDiffusion_of_nonarrivingFamily (H.interior ⟨x,hx⟩)
      (levelLifetime_eq_top_of_standing h i (H.interior ⟨x,hx⟩)) hNull
      (fun z hz => (h.1 z hz).le)
  transitionZero x hx := actualScalarTransitionKernel_zero h i H ⟨x,hx⟩
  transitionProbability t x hx := actualScalarTransitionKernel_probability h i H t ⟨x,hx⟩
  transitionMeasurable t A hA := (actualScalarTransitionKernel h i H t).measurable_coe hA
  markov x hx := by
    rw [actualCanonicalScalarLaw_of_mem h i H hc x hx]
    apply Process.canonicalScalarProcess_hasTransitions _ hNull (actualScalarTransitionKernel h i H) ?_
      (actualScalar_hasTransitions h i H (fun A _ hA => hNull A hA) ⟨x,hx⟩)
    intro t z
    rw [actualScalarTransitionKernel_apply,Measure.map_apply (by change Measurable (fun y : ℝ => fun _ : Fin 1 => y); fun_prop) MeasurableSet.univ]
    simpa only [preimage_univ] using H.realStartKernel_mass_le_one
      (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (z 0,t)
  densityFormula t ht x hx := actualScalarTransitionKernel_densityFormula h i H hNull hc hk ht ⟨x,hx⟩
  nonnegative t ht x hx y hy := actualScalarDensity_nonnegative h i H hNull hc hk ht ⟨x,hx⟩ ⟨y,hy⟩
  smooth t ht := actualScalarDensity_smooth h i H hNull hc hk ht

/-- The scalar comparison premise of both reflected-kernel adapters is
exact by construction for these receiving scalar transitions. -/
theorem constructedScalarTransitions_coordinateKernel (t : ℝ≥0) (x : I.carrier) :
    (constructedScalarTransitions h i H hNull hc hk).coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t) := by
  rw [ScalarTransitions.coordinateKernel_apply _ t x.val x.property]
  change Measure.map (fun z : Fin 1 → ℝ => z 0) (actualScalarTransitionKernel h i H t (fun _ => x.val)) = _
  rw [actualScalarTransitionKernel_coordinate,H.realStartKernel_apply_of_mem _ (_,_) x.property]
  rfl

#print axioms constructedScalarTransitions
#print axioms constructedScalarTransitions_coordinateKernel

end ExactSolIPS
