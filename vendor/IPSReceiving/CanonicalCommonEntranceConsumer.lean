import ActualDoobNormalizationConsumer
import VandermondeDriftConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentActualDoob
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarSmoothRows

/-! Common coinciding-start entrance laws. Only common coinciding starts are covered here. The strict continuation is the actual lifetime-source Vandermonde Doob kernel and is identified with (24). -/







open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology BigOperators ContDiff

noncomputable section
set_option maxHeartbeats 1200000

namespace CanonicalCommonEntrance

def monomials (n : ℕ) : Fin n → ℝ → ℝ := fun j r => r ^ j.val

theorem evaluation_monomials {n : ℕ} (z : Fin n → ℝ) :
    evaluationDeterminant (monomials n) z = ExactSolIPS.vandermonde z := by
  rw [ipsVandermonde_eq_upstream]
  rfl

/-- The Wronskian normalization is exactly the product of factorials. -/
theorem derivative_monomials (n : ℕ) (x : ℝ) :
    derivativeDeterminant (monomials n) x = coalescenceFactorials n := by
  have h := tendsto_evaluationDeterminant_div_vandermonde
    (g := monomials n) (x := x) (fun _ => by unfold monomials; fun_prop)
  have he : (fun z : Fin n → ℝ => evaluationDeterminant (monomials n) z /
      InterlacingDiffusions.vandermonde z) =ᶠ[coalescingStarts n x] fun _ => (1 : ℝ) :=
    (eventually_coalescingStarts_strictMono x).mono fun z hz => by
      change evaluationDeterminant (monomials n) z / InterlacingDiffusions.vandermonde z = 1
      rw [evaluation_monomials, ipsVandermonde_eq_upstream]
      exact div_self (InterlacingDiffusions.vandermonde_pos hz).ne'
  have hc : Tendsto (fun _ : Fin n → ℝ => (1 : ℝ)) (coalescingStarts n x) (𝓝 1) :=
    tendsto_const_nhds
  have h1 := tendsto_nhds_unique' (coalescingStarts_neBot n x) (h.congr' he) hc
  exact (div_eq_iff (coalescenceFactorials_pos n).ne').mp h1 |>.trans (one_mul _)

theorem donorChamber_eq_ips (I : Interval) (n : ℕ) :
    interiorStrictChamber I.carrier n = {z | ExactSolIPS.strictChamber I z} := by
  ext z
  exact and_comm

theorem donorReference_eq_ips (I : Interval) (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I.carrier n) = chamberLebesgue I n := by
  rw [donorChamber_eq_ips, volume_pi]
  rfl

theorem measurable_vandermonde_typed (I : Interval) (n : ℕ) :
    Measurable (fun y : interiorStrictChamber I.carrier n => ExactSolIPS.vandermonde y.val) :=
  (ExactSolIPS.continuous_vandermonde n).measurable.comp measurable_subtype_coe

theorem monomials_positive (I : Interval) (n : ℕ) (y : interiorStrictChamber I.carrier n) :
    0 < evaluationDeterminant (monomials n) y.val := by
  rw [evaluation_monomials]
  exact ExactSolIPS.vandermonde_pos_of_strictMono y.property.1

theorem affine_lipschitz (s q : ℝ) : LipschitzWith ‖s‖₊ (fun x : ℝ => s * x + q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |s * x + q - (s * y + q)| ≤ |s| * |x - y|
  rw [show s * x + q - (s * y + q) = s * (x - y) by ring, abs_mul]

theorem deriv_diffusion (C : Coefficients) :
    deriv C.a = fun x => 2 * C.a₂ * x + C.a₁ := by
  funext x
  have h := ((((hasDerivAt_id x).pow 2).const_mul C.a₂).add
    ((hasDerivAt_id x).const_mul C.a₁)).add_const C.a₀
  have h' : HasDerivAt (fun y : ℝ => C.a₂ * y ^ 2 + C.a₁ * y + C.a₀)
      (C.a₂ * (2 * x) + C.a₁) x := by
    simpa using h
  change deriv (fun y : ℝ => C.a₂ * y ^ 2 + C.a₁ * y + C.a₀) x = _
  rw [h'.deriv]
  ring

theorem drift_lipschitz (C : Coefficients) :
    LipschitzWith ‖C.b₁‖₊ C.b := affine_lipschitz C.b₁ C.b₀

theorem dualDrift_lipschitz (C : Coefficients) :
    LipschitzWith ‖2 * C.a₂ - C.b₁‖₊ (fun x => deriv C.a x - C.b x) := by
  have heq : (fun x => deriv C.a x - C.b x) =
      fun x => (2 * C.a₂ - C.b₁) * x + (C.a₁ - C.b₀) := by
    funext x
    rw [deriv_diffusion]
    unfold Coefficients.b
    ring
  rw [heq]
  exact affine_lipschitz _ _

/-- Reverse the h-transform mass formula at one strictly positive finite
weight; this adapter does not assume the desired killed eigenrelation. -/
theorem eigenrelation_of_doob_mass {A : Type*} [MeasurableSpace A]
    (K : Kernel A A) [IsSFiniteKernel K] (η : ℝ≥0∞) (hη0 : η ≠ 0) (hηtop : η ≠ ⊤)
    (W : A → ℝ≥0∞) (hWM : Measurable W) (y : A) (hW0 : W y ≠ 0) (hWtop : W y ≠ ⊤)
    (hMass : weightedKernel K η⁻¹ W W y univ = 1) :
    (∫⁻ z, W z ∂K y) = η * W y := by
  rw [weightedKernel_apply_univ _ _ hWM hWM y] at hMass
  have hmul : η⁻¹ * (∫⁻ z, W z ∂K y) = W y :=
    (ENNReal.div_eq_one_iff hW0 hWtop).mp hMass
  calc
    _ = η * (η⁻¹ * ∫⁻ z, W z ∂K y) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hη0 hηtop, one_mul]
    _ = _ := by rw [hmul]

/-- Scalar Lebesgue-version changes do not alter the actual IPS strict
Doob row. Only the finitely many starting-coordinate rows are needed. -/
theorem doobRows_eq_of_scalar_versions {n : ℕ} (I : Interval) (C : Coefficients)
    (p q : ScalarDensity) (t : ℝ) (x : Fin n → ℝ)
    (hp : ∀ r, p t (x r) =ᵐ[volume.restrict I.carrier] q t (x r)) :
    (chamberLebesgue I n).withDensity (fun y => ENNReal.ofReal (doobDensity C p t x y)) =
      (chamberLebesgue I n).withDensity (fun y => ENNReal.ofReal (doobDensity C q t x y)) := by
  have hRef : chamberLebesgue I n =
      (Measure.pi (fun _ : Fin n => volume.restrict I.carrier)).restrict {y | StrictMono y} :=
    (restricted_product_measure_strictChamber I n).symm
  rw [hRef]
  apply withDensity_congr_ae
  have hEntries : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => volume.restrict I.carrier),
      ∀ r j, p t (x r) (y j) = q t (x r) (y j) := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => volume.restrict I.carrier) (i := j)).eventually (hp r)
  filter_upwards [ae_restrict_of_ae hEntries] with y hy
  apply congrArg ENNReal.ofReal
  unfold doobDensity
  congr 1
  apply congrArg Matrix.det
  funext r j
  exact hy r j

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- Exact ambient IPS density (24) of the actual strict lifetime-source
Doob kernel. No eigenfunction or normalization assumption is used here. -/
theorem actualVandermondeDoob_map_eq_ips {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber I.carrier n) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
    Measure.map Subtype.val (actualFellerKMDoobKernel H R hNull hc hk t
      (fellerDoobEigenvalue (vandermondeEigenvalue D n) t)
      (fun y : interiorStrictChamber I.carrier n => ENNReal.ofReal (ExactSolIPS.vandermonde y.val)) x) =
      (chamberLebesgue I n).withDensity
        (fun y => ENNReal.ofReal (doobDensity D p t x.val y)) := by
  intro D R p
  have hd := actualFellerKMDoobKernel_map_weighted_density H R hNull hc hk
    ExactSolIPS.vandermonde (ExactSolIPS.continuous_vandermonde n).measurable
    (fun z hz => ExactSolIPS.vandermonde_pos_of_strictMono hz.1)
    (vandermondeEigenvalue D n) t ht x
  rw [donorReference_eq_ips] at hd
  rw [hd]
  apply withDensity_congr_ae
  filter_upwards [] with y
  congr 1
  simp only [doobDensity, determinantKernel, p, Real.toNNReal_coe]
  rw [show -(vandermondeEigenvalue D n) * (t : ℝ) = -(t : ℝ) * vandermondeEigenvalue D n by ring]
  rfl

/-- The continuation row agrees with any IPS strict semigroup
whose scalar density is the actual canonical version. The only remaining
bridge in this formulation is explicitly the scalar density-version equality. -/
theorem actualVandermondeDoob_map_eq_transition {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (Q : NoncollidingSemigroup I (C.atLevel L (i.val + 1)) n p)
    (hp : ∀ (s : ℝ), 0 < s → ∀ u ∈ I.carrier,
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) hStanding.1) hNull hc hk s.toNNReal u)
    {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber I.carrier n) :
    Measure.map Subtype.val (actualFellerKMDoobKernel H
      (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) hStanding.1) hNull hc hk t
      (fellerDoobEigenvalue (vandermondeEigenvalue (C.atLevel L (i.val + 1)) n) t)
      (fun y : interiorStrictChamber I.carrier n => ENNReal.ofReal (ExactSolIPS.vandermonde y.val)) x) =
      Q.transition t x.val := by
  rw [actualVandermondeDoob_map_eq_ips hStanding i H hNull hc hk ht x,
    Q.strictStartDensity t ht x.val ⟨x.property.2, x.property.1⟩]
  apply doobRows_eq_of_scalar_versions
  intro r
  exact (hp t (by exact_mod_cast ht) (x.val r) (x.property.2 r)).symm

/-- Literal common-start density in IPS orientation: the denominator is
exactly the coalescence factorial product and the exponential has sign −λt. -/
theorem commonDensity_eq_ips {n : ℕ} (d : ℝ≥0 → ℝ → ℝ → ℝ)
    (C : Coefficients) (x : ℝ) {t : ℝ≥0} (ht : 0 < t)
    (y : interiorStrictChamber I.carrier n) :
    confluentDoobDeterminantDensity (I := I.carrier) d (monomials n)
      (vandermondeEigenvalue C n) x t y =
      ENNReal.ofReal (Real.exp (-(vandermondeEigenvalue C n) * t) * ExactSolIPS.vandermonde y.val *
        ((Matrix.of (fun r j : Fin n => iteratedDeriv r.val (fun u => d t u (y.val j)) x)).det /
          coalescenceFactorials n)) := by
  rw [confluentDoobDeterminantDensity, ite_eq_right ht.ne', evaluation_monomials, derivative_monomials]
  rfl

                                                                        
                                                               
theorem strictDensity_eq_ips {n : ℕ} (I : Interval) (C : Coefficients)
    (d : ℝ≥0 → ℝ → ℝ → ℝ) (t : ℝ≥0) (u y : interiorStrictChamber I.carrier n) :
    strictDoobDeterminantDensity (I := I.carrier) d (monomials n)
      (vandermondeEigenvalue C n) t u y =
      ENNReal.ofReal (doobDensity C (fun s => d s.toNNReal) t u.val y.val) := by
  unfold strictDoobDeterminantDensity doobDeterminantDensity
  rw [evaluation_monomials, evaluation_monomials]
  apply congrArg ENNReal.ofReal
  simp only [evaluationDeterminant, doobDensity, Real.toNNReal_coe]
  rw [show -(vandermondeEigenvalue C n) * (t : ℝ) = -(t : ℝ) * vandermondeEigenvalue C n by ring]
  change Real.exp (-(t : ℝ) * vandermondeEigenvalue C n) * ExactSolIPS.vandermonde y.val *
    (Matrix.det (fun r j : Fin n => d t (u.val r) (y.val j)) / ExactSolIPS.vandermonde u.val) = _
  ring

/-- Exact equality of kernels on the physical strict subtype, in addition
to the ambient row equality above. This lets positive-time entrance
consistency be read literally with the IPS density (24). -/
theorem ipsStrictDensityKernel_eq_actual {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let d := actualLifetimeRegularDensity H R hNull hc hk
    let σ := interiorChamberReferenceMeasure (n := n) volume I.carrier
    let : SigmaFinite σ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    densityKernel σ (fun u y => ENNReal.ofReal
      (doobDensity D (fun s => d s.toNNReal) t u.val y.val)) =
      actualFellerKMDoobKernel H R hNull hc hk t
        (fellerDoobEigenvalue (vandermondeEigenvalue D n) t)
        (fun y : interiorStrictChamber I.carrier n => ENNReal.ofReal (ExactSolIPS.vandermonde y.val)) := by
  intro D R d σ
  let : SigmaFinite σ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  have hM : Measurable (fun y : interiorStrictChamber I.carrier n =>
      evaluationDeterminant (monomials n) y.val) := by
    simp only [evaluation_monomials]
    exact measurable_vandermonde_typed I n
  have h := densityKernel_lifetime_strictDoobDeterminant_eq_actual H R hNull hc hk
    (monomials n) (vandermondeEigenvalue D n) hM (monomials_positive I n) ht
  have hfunc : strictDoobDeterminantDensity (I := I.carrier) d (monomials n)
      (vandermondeEigenvalue D n) t = fun u y => ENNReal.ofReal
        (doobDensity D (fun s => d s.toNNReal) t u.val y.val) := by
    funext u y
    exact strictDensity_eq_ips I D d t u y
  rw [hfunc] at h
  simpa only [evaluation_monomials] using h

/-- The existing canonical IPS normalization and actual independent-source
Karlin–McGregor theorem supply strict probability rows, without supplying
any extra coordinate process as an assumption to the consumer. -/
theorem canonicalStrictDoob_probability {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber I.carrier n) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
    IsProbabilityMeasure ((chamberLebesgue I n).withDensity
      (fun y => ENNReal.ofReal (doobDensity D p t x.val y))) := by
  intro D R p
  let ν := constructedBrownianDriverMeasure (Fin n)
  let Bs := constructedBrownianDriver (Fin n)
  let G := constructedBrownianDriverFiltration (Fin n)
  let : IsProbabilityMeasure ν := constructedBrownianDriverMeasure_probability _
  obtain ⟨hBs, hBsa, hinds, _, _, hNulls⟩ := constructedBrownianDrivers_contract (Fin n)
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  let X (j : Fin n) : I.carrier := ⟨x.val j, x.property.2 j⟩
  let A (j : Fin n) := exhaustionAtStart E (startingStage E (X j)) (mem_startingStage E (X j))
  let S (j : Fin n) := (exists_regular_family_for_exhaustion (hBs j) G (hBsa j) (hinds j)
    (fun _ _ hN => hNulls _ hN) R (A j)).some
  have h := actualDoobProbability hStanding i H hNull hc hk hNulls hPaths hVector
    X x.property.1 ht A S
  exact h.1

/-- Inverting the checked normalized h-transform mass recovers the actual
killed-kernel eigenfunction relation, including time zero. -/
theorem actualVandermonde_eigenfunction {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let W (y : interiorStrictChamber I.carrier n) := ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
    ∀ t y, (∫⁻ z, W z ∂actualFellerKMKernel H R hNull hc hk t y) =
      fellerDoobEigenvalue (vandermondeEigenvalue D n) t * W y := by
  intro D R W t y
  by_cases ht : 0 < t
  · let η := fellerDoobEigenvalue (vandermondeEigenvalue D n) t
    have hη0 : η ≠ 0 := (fellerDoobEigenvalue_pos_finite _ _).1.ne'
    have hηtop : η ≠ ⊤ := (fellerDoobEigenvalue_pos_finite _ _).2.ne
    have hW0 : W y ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
      (ExactSolIPS.vandermonde_pos_of_strictMono y.property.1))
    have hWtop : W y ≠ ⊤ := ENNReal.ofReal_ne_top
    have hWM : Measurable W := (measurable_vandermonde_typed I n).ennreal_ofReal
    have hMap := actualVandermondeDoob_map_eq_ips hStanding i H hNull hc hk ht y
    have hProb := canonicalStrictDoob_probability hStanding i H hNull hc hk ht y
    have hMass : actualFellerKMDoobKernel H R hNull hc hk t η W y univ = 1 := by
      have hMapMass := congrArg (fun m : Measure (Fin n → ℝ) => m univ) hMap
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hMapMass
      let := hProb
      exact hMapMass.trans measure_univ
    let := actualFellerKMKernel_isFinite (n := n) H R hNull hc hk t
    change weightedKernel (actualFellerKMKernel H R hNull hc hk t) η⁻¹ W W y univ = 1 at hMass
    exact eigenrelation_of_doob_mass _ η hη0 hηtop W hWM y hW0 hWtop hMass
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst t
    rw [actualFellerKMKernel_zero H R hNull hc hk]
    change (∫⁻ z, W z ∂Measure.dirac y) = _
    rw [lintegral_dirac]
    simp

/-- The exact actual strict continuation is a conservative semigroup;
its eigenfunction relation has been proved from canonical IPS units. -/
theorem canonicalVandermondeDoob_semigroup {n : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let W (y : interiorStrictChamber I.carrier n) := ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
    let Q (t : ℝ≥0) := actualFellerKMDoobKernel H R hNull hc hk t
      (fellerDoobEigenvalue (vandermondeEigenvalue D n) t) W
    Q 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Q t)) ∧
      ∀ s t, Q (s + t) = Q t ∘ₖ Q s := by
  intro D R W Q
  exact actualFellerKMDoobKernel_semigroup H R hNull hc hk
    (fellerDoobEigenvalue (vandermondeEigenvalue D n)) W
    (measurable_vandermonde_typed I n).ennreal_ofReal
    (fun y => ⟨ENNReal.ofReal_pos.mpr (ExactSolIPS.vandermonde_pos_of_strictMono y.property.1),
      ENNReal.ofReal_lt_top⟩)
    (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_add _)
    (actualVandermonde_eigenfunction hStanding i H hNull hc hk)

/-- Polynomial Pearson coefficients discharge every finite canonical
start-coordinate jet required by the common-start theorem. -/
theorem canonicalDensity_startJet
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (x : ℝ) (hx : x ∈ I.carrier) (r : ℕ) {t : ℝ≥0} (ht : 0 < t)
    (y : ℝ) (hy : y ∈ I.carrier) :
    ContDiffAt ℝ r (fun z => actualLifetimeRegularDensity H
      (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) hStanding.1) hNull hc hk t z y) x := by
  let D := C.atLevel L (i.val + 1)
  let R := scalarRegularOfPositive I D hStanding.1
  have ha : ContDiffOn ℝ ∞ D.a I.carrier := by unfold Coefficients.a; fun_prop
  have hb : ContDiffOn ℝ ∞ D.b I.carrier := by unfold Coefficients.b; fun_prop
  exact ((actualLifetimeRegularDensity_contDiffOn_start_of_smooth H R hNull hc hk ha hb ht
    ⟨y, hy⟩).contDiffAt (I.isOpen_carrier.mem_nhds hx)).of_le (by simp)

/-- Common-start mass, all positive-time consistency, and concentration
at the actual common starting point. Every eigenfunction/normalization,
Wronskian, polynomial smoothness and affine Lipschitz premise is discharged
for the IPS Vandermonde. No partial-collision assertion is made. -/
theorem canonicalCommonStart_entranceLaw
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {N : ℕ}
    (x : ℝ) (hx : x ∈ I.carrier) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let d := actualLifetimeRegularDensity H R hNull hc hk
    let W (y : interiorStrictChamber I.carrier (N + 1)) :=
      ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
    let Q (t : ℝ≥0) := actualFellerKMDoobKernel H R hNull hc hk t
      (fellerDoobEigenvalue (vandermondeEigenvalue D (N + 1)) t) W
    let ν := confluentDoobDeterminantMeasure
      (interiorChamberReferenceMeasure volume I.carrier) d (monomials (N + 1))
      (vandermondeEigenvalue D (N + 1)) x
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw Q ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  intro D R d W Q ν
  have hb := drift_lipschitz D
  have hdual := dualDrift_lipschitz D
  have hJet (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier) :
      ContDiffAt ℝ ((N + 1) - 1 : ℕ) (fun z => d t z y) x := by
    exact canonicalDensity_startJet hStanding i H hNull hc hk x hx _ ht y hy
  have hMeas : Measurable (fun y : interiorStrictChamber I.carrier (N + 1) =>
      evaluationDeterminant (monomials (N + 1)) y.val) := by
    simp only [evaluation_monomials]
    exact measurable_vandermonde_typed I (N + 1)
  have hEig := actualVandermonde_eigenfunction (n := N + 1) hStanding i H hNull hc hk
  have h := lifetimeConfluentDoob_entranceLaw_of_actual_eigenfunction H R hNull hc hk
    (fun u _ v _ => hb u v) (fun u _ v _ => hdual u v) hx
    (monomials (N + 1)) (vandermondeEigenvalue D (N + 1))
    (fun _ => by unfold monomials; fun_prop)
    (by rw [derivative_monomials]; exact (coalescenceFactorials_pos _).ne')
    hJet hMeas (monomials_positive I (N + 1))
  simp only [evaluation_monomials] at h
  exact h hEig

#print axioms derivative_monomials
#print axioms commonDensity_eq_ips
#print axioms strictDensity_eq_ips
#print axioms ipsStrictDensityKernel_eq_actual
#print axioms actualVandermondeDoob_map_eq_ips
#print axioms actualVandermondeDoob_map_eq_transition
#print axioms actualVandermonde_eigenfunction
#print axioms canonicalVandermondeDoob_semigroup
#print axioms canonicalDensity_startJet
#print axioms canonicalCommonStart_entranceLaw

end CanonicalCommonEntrance
