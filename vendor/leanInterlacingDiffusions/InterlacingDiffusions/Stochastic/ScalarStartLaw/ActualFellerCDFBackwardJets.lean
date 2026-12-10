module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerCDFBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
public import InterlacingDiffusions.Analysis.SpeedSymmetricTerminalDerivative

/-! Receiving adapter for the actual Riesz density and the full
nonregular Feller Siegmund comparison. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- For the actual regular density at a fixed interior start, the
canonical terminal derivative is genuine and jointly continuous with
strictly positive time. -/
theorem actualLifetimeRegularDensityReal_terminal_deriv (z : I) :
    let p := actualLifetimeRegularDensityReal F R hNull hc hk
    let w (t x : ℝ) := deriv (p t z.val) x
    ContinuousOn (fun v : ℝ × ℝ => p v.1 z.val v.2) (Ioi (0 : ℝ) ×ˢ I) ∧
      ContinuousOn (uncurry w) (Ioi (0 : ℝ) ×ˢ I) ∧
      ∀ (t : ℝ), 0 < t → ∀ x ∈ I, HasDerivAt (p t z.val) (w t x) x := by
  let p := actualLifetimeRegularDensityReal F R hNull hc hk
  obtain ⟨J,_,_⟩ := exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z
  let d (t x : ℝ) := J.space t x 1
  have hd : ContinuousOn (uncurry d) (Ioi (0 : ℝ) ×ˢ I) :=
    J.continuous_space.clm_apply continuousOn_const
  have hD (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun y => p t y z.val) (d t x) x :=
    J.scalar_hasDerivAt_space (show (t,x) ∈ Ioi (0 : ℝ) ×ˢ I from ⟨ht,hx⟩)
  have hSym (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      scalarSpeedDensity a b c k x * p t x z.val =
        scalarSpeedDensity a b c k z.val * p t z.val x :=
    (actualLifetimeRegularDensity_properties F R hNull hc hk
      (Real.toNNReal_pos.mpr ht)).2.2.2 ⟨x,hx⟩ z
  obtain ⟨hp,he,hE⟩ := R.continuousOn_terminal_derivative_of_speed_symmetry_parameter hc hk
    (z := fun _ : ℝ => z.val) continuousOn_const (fun _ _ => z.property)
    (p := p) (d := d) J.continuous_value hd hD hSym
  refine ⟨hp,he.congr (fun q hq => (hE q.1 hq.1 q.2 hq.2).deriv),?_⟩
  exact fun t ht x hx => (hE t ht x hx).differentiableAt.hasDerivAt

private theorem joint_terminal_deriv_of_speed_symmetry
    {a₀ b₀ : ℝ → ℝ} {I₀ : Set ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I₀)
    {c₀ k₀ : ℝ} (hc₀ : c₀ ∈ I₀) (hk₀ : 0 < k₀)
    (p : ℝ → ℝ → ℝ → ℝ)
    (hJoint : ContinuousOn (fun v : ℝ × ℝ × ℝ => p v.1 v.2.1 v.2.2)
      (Ioi (0 : ℝ) ×ˢ (I₀ ×ˢ I₀)))
    (hd : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (fun y => p v.1.1 y v.1.2) v.2)
      ((Ioi (0 : ℝ) ×ˢ I₀) ×ˢ I₀))
    (hD : ∀ t > 0, ∀ x ∈ I₀, ∀ z ∈ I₀,
      HasDerivAt (fun y => p t y z) (deriv (fun y => p t y z) x) x)
    (hSym : ∀ t > 0, ∀ x ∈ I₀, ∀ z ∈ I₀,
      scalarSpeedDensity a₀ b₀ c₀ k₀ x * p t x z =
        scalarSpeedDensity a₀ b₀ c₀ k₀ z * p t z x) :
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => p v.1.1 v.1.2 v.2) ((Ioi (0 : ℝ) ×ˢ I₀) ×ˢ I₀) ∧
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (p v.1.1 v.1.2) v.2)
      ((Ioi (0 : ℝ) ×ˢ I₀) ×ˢ I₀) := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ I₀
  let Q (v : ℝ × ℝ) := p v.1
  let d (v : ℝ × ℝ) (x : ℝ) := deriv (fun y => p v.1 y v.2) x
  let e (v : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (v.1.1,v.2,v.1.2)
  have he : Continuous e :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hp : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => Q v.1 v.2 v.1.2) (D ×ˢ I₀) :=
    hJoint.comp he.continuousOn (fun _ h => ⟨h.1.1,h.2,h.1.2⟩)
  obtain ⟨hP,hdx,hX⟩ := R₀.continuousOn_terminal_derivative_of_speed_symmetry_parameter hc₀ hk₀
    (z := Prod.snd) continuous_snd.continuousOn (fun _ h => h.2) (p := Q) (d := d) hp hd
    (fun v hv x hx => hD v.1 hv.1 x hx v.2 hv.2)
    (fun v hv x hx => hSym v.1 hv.1 x hx v.2 hv.2)
  exact ⟨hP,hdx.congr (fun v hv => (hX v.1 hv.1 v.2 hv.2).deriv)⟩

/-- The actual density and its genuine terminal derivative are jointly
continuous in positive time and both interior points. -/
theorem actualLifetimeRegularDensityReal_joint_terminal_deriv :
    let p := actualLifetimeRegularDensityReal F R hNull hc hk
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => p v.1.1 v.1.2 v.2) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) ∧
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (p v.1.1 v.1.2) v.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  let p := actualLifetimeRegularDensityReal F R hNull hc hk
  apply joint_terminal_deriv_of_speed_symmetry R hc hk p
  · intro v hv
    have hAt : ContinuousAt (fun v : ℝ × ℝ × ℝ => p v.1 v.2.1 v.2.2) v :=
      actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk (z := v) hv.1 hv.2.1 hv.2.2
    exact hAt.continuousWithinAt
  · exact (actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk).1
  · intro t ht x hx z hz
    have hC2 := (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨z,hz⟩ ht).1
    exact ((hC2.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  · intro t ht x hx z hz
    exact (actualLifetimeRegularDensity_properties F R hNull hc hk
      (Real.toNNReal_pos.mpr ht)).2.2.2 ⟨x,hx⟩ ⟨z,hz⟩

namespace LifetimeScalarKernelFamily

set_option maxHeartbeats 900000 in
/-- The literal full CDF in the B row for Propositions 5.4 and 5.5 has
genuine C¹,² jets and solves the primal backward PDE. Both the spatial
and the time derivatives are obtained from the actual source laws. -/
theorem exists_actualFellerCDF_backward_jets
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
    {q : ℝ} (hq : q ∈ I) (z : I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤) :
    let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
    let hkHat : 0 < 1 / (a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    let phat := actualLifetimeRegularDensityReal G R.dual hNull hc hkHat
    ∃ J : C12JetsOn (Ioi (0 : ℝ) ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t z.val x ∧
      J.hessian t x 1 1 = -deriv (phat t z.val) x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let hkHat : 0 < 1 / (a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let phat := actualLifetimeRegularDensityReal G R.dual hNull hc hkHat
  have hDensity (t : ℝ) (ht : 0 < t) :
      G.kernel R.dual (z,t.toNNReal) = volume.withDensity
        (fun x => ENNReal.ofReal (phat t z.val x)) :=
    ((actualLifetimeRegularDensity_properties G R.dual hNull hc hkHat
      (Real.toNNReal_pos.mpr ht)).1 z).2
  have hNonneg (t : ℝ) (ht : 0 < t) (x : ℝ) (_hx : x ∈ I) :
      0 ≤ phat t z.val x :=
    (actualLifetimeRegularDensity_properties G R.dual hNull hc hkHat
      (Real.toNNReal_pos.mpr ht)).2.1 z x
  have hDeriv := actualLifetimeRegularDensityReal_terminal_deriv G R.dual hNull hc hkHat z
  exact F.exists_absorbedCDF_backward_jets_of_feller_ends R hNull G hc hk hq z hLower hUpper
    (phat := fun t x => phat t z.val x) (dphat := fun t x => deriv (phat t z.val) x)
    hDeriv.1 hDeriv.2.1 hNonneg hDeriv.2.2 hDensity

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
