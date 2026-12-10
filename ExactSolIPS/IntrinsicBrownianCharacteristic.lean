module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The characteristic-function step of Lévy's characterization for a finite family
of intrinsic martingale coordinates. The input is tested against each event in the
earlier filtration, so the resulting independence uses that same filtration. -/

@[expose] public section

open scoped NNReal ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

noncomputable section

namespace ExactSolIPS

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ι → ℝ}

/-- The centered Gaussian product law with common variance `r`. -/
def centeredGaussianVector (ι : Type*) [Fintype ι] (r : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 r)

/-- The conditional characteristic function of a Gaussian vector increment,
expressed by integrating against an arbitrary earlier event. -/
def HasGaussianIncrementCharacteristic
    (X : ℝ≥0 → Ω → ι → ℝ) (F : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃U : Set Ω⦄, MeasurableSet[F s] U → ∀ ξ : ι → ℝ,
    (∫ ω in U, Complex.exp (Complex.ofReal (∑ i, ξ i * (X t ω i - X s ω i)) * Complex.I) ∂μ) =
      Complex.ofReal (μ U).toReal *
        Complex.exp (Complex.ofReal (-((↑(t - s) : ℝ) * ∑ i, (ξ i) ^ 2) / 2))

omit [Fintype ι] in
private theorem linearFunctional_single {L : StrongDual ℝ (ι → ℝ)} [DecidableEq ι]
    (i : ι) (r : ℝ) :
    L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i r) =
      L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1) * r := by
  let f := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  change f r = f 1 * r
  calc
    f r = f (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = f 1 * r := by rw [map_smul, smul_eq_mul, mul_comm]

private theorem charFunDual_centeredGaussianVector [DecidableEq ι]
    (r : ℝ≥0) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (centeredGaussianVector ι r) L =
      Complex.exp (Complex.ofReal (-((r : ℝ) *
        ∑ i, (L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)) ^ 2) / 2)) := by
  rw [centeredGaussianVector, charFunDual_pi]
  have hscalar (i : ι) :
      charFunDual (gaussianReal 0 r)
          (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) =
        charFun (gaussianReal 0 r)
          (L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr 1
    funext x
    rw [ContinuousLinearMap.comp_apply, linearFunctional_single, Complex.ofReal_mul]
  simp_rw [hscalar, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat]
  congr 1
  simp_rw [← neg_div]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]

variable [IsProbabilityMeasure μ]

/-- Restricted pushforward form of the Gaussian increment law. It retains the
earlier event and yields both the increment law and independence from the past. -/
theorem HasGaussianIncrementCharacteristic.map_restrict_increment
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) {U : Set Ω} (hU : MeasurableSet[F s] U) :
    (μ.restrict U).map (X t - X s) = μ U • centeredGaussianVector ι (t - s) := by
  classical
  let G := centeredGaussianVector ι (t - s)
  have : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsFiniteMeasure (μ U • G) := G.smul_finite (measure_ne_top μ U)
  change (μ.restrict U).map (X t - X s) = μ U • G
  have hY : Measurable (X t - X s) :=
    ((hAdapt t).mono (F.le t)).measurable.sub ((hAdapt s).mono (F.le s)).measurable
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, integral_map hY.aemeasurable (by fun_prop), charFunDual_apply,
    integral_smul_measure, ← charFunDual_apply, charFunDual_centeredGaussianVector]
  have hL (ω : Ω) : L ((X t - X s) ω) =
      ∑ i, L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1) * (X t ω i - X s ω i) := by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := (X t - X s) ω)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact linearFunctional_single (L := L) i ((X t - X s) ω i)
  simpa only [hL, Complex.real_smul]
    using h hst hU (fun i => L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1))

/-- An increment has the product of the centered scalar Gaussian laws. -/
theorem HasGaussianIncrementCharacteristic.hasLaw_increment
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (X t - X s) (centeredGaussianVector ι (t - s)) μ where
  aemeasurable :=
    (((hAdapt t).mono (F.le t)).measurable.sub ((hAdapt s).mono (F.le s)).measurable).aemeasurable
  map_eq := by simpa using h.map_restrict_increment hAdapt hst MeasurableSet.univ

/-- The entire vector increment is independent of the earlier filtration. -/
theorem HasGaussianIncrementCharacteristic.indep_increment
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (X t - X s) inferInstance) (F s) μ := by
  let Y := X t - X s
  have hY : Measurable Y :=
    ((hAdapt t).mono (F.le t)).measurable.sub ((hAdapt s).mono (F.le s)).measurable
  rw [indep_iff_forall_indepSet μ]
  intro V U hV hU
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  have hRestricted := congrArg (fun ν : Measure (ι → ℝ) => ν S)
    (h.map_restrict_increment hAdapt hst hU)
  have hFull := congrArg (fun ν : Measure (ι → ℝ) => ν S)
    (h.hasLaw_increment hAdapt hst).map_eq
  rw [Measure.map_apply hY hS] at hRestricted hFull
  rw [Measure.restrict_apply (hY hS), Measure.smul_apply, smul_eq_mul, ← hFull] at hRestricted
  exact (indepSet_iff_measure_inter_eq_mul (hY hS) (F.le s U hU) μ).mpr
    (hRestricted.trans (mul_comm _ _))

/-- An adapted process whose increments are independent of the filtration
at their left endpoints has independent increments in the finite-grid sense. -/
theorem hasIndepIncrements_of_indep_filtration
    (hAdapt : StronglyAdapted F X)
    (hInd : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (X t - X s) inferInstance) (F s) μ) :
    HasIndepIncrements X μ := by
  rw [hasIndepIncrements_iff_nat]
  intro τ hτ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  let Y (j : ℕ) := X (τ (j + 1)) - X (τ j)
  change ∀ S : Finset ℕ, ∀ {V : ℕ → Set (ι → ℝ)},
      (∀ j ∈ S, MeasurableSet (V j)) →
      μ (⋂ j ∈ S, Y j ⁻¹' V j) = ∏ j ∈ S, μ (Y j ⁻¹' V j)
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    intro V hV
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hlt a ha)
    have hVa : MeasurableSet (V a) := hV a (Finset.mem_insert_self a S)
    have hVS : ∀ i ∈ S, MeasurableSet (V i) :=
      fun i hi => hV i (Finset.mem_insert_of_mem hi)
    have hPast : MeasurableSet[F (τ a)] (⋂ j ∈ S, Y j ⁻¹' V j) := by
      apply MeasurableSet.biInter S.finite_toSet.countable
      intro j hj
      have hj₁ : τ (j + 1) ≤ τ a := hτ (hlt j hj)
      have hj₀ : τ j ≤ τ a := (hτ (Nat.le_succ j)).trans hj₁
      have hMeas : Measurable[F (τ a)] (Y j) :=
        ((hAdapt (τ (j + 1))).mono (F.mono hj₁)).measurable.sub
          ((hAdapt (τ j)).mono (F.mono hj₀)).measurable
      exact hMeas (hVS j hj)
    have hNow : MeasurableSet[MeasurableSpace.comap (Y a) inferInstance] (Y a ⁻¹' V a) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨V a, hVa, rfl⟩
    have hIndSet := (hInd (hτ (Nat.le_succ a))).indepSet_of_measurableSet hNow hPast
    have hMul := hIndSet.measure_inter_eq_mul
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hMul, ih hVS]

/-- Each scalar increment has the required centered Gaussian law. -/
theorem HasGaussianIncrementCharacteristic.hasLaw_increment_coord
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    HasLaw (fun ω => X t ω i - X s ω i) (gaussianReal 0 (t - s)) μ := by
  have hEval : MeasurePreserving (fun v : ι → ℝ => v i)
      (centeredGaussianVector ι (t - s)) (gaussianReal 0 (t - s)) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 (t - s)) i
  exact hEval.hasLaw.comp (h.hasLaw_increment hAdapt hst)

/-- The scalar increments over any one interval are mutually independent. -/
theorem HasGaussianIncrementCharacteristic.iIndepFun_increment
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun i ω => X t ω i - X s ω i) μ := by
  have hEach := h.hasLaw_increment_coord hAdapt hst
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hEach i).aemeasurable)]
  simp_rw [fun i => (hEach i).map_eq]
  exact (h.hasLaw_increment hAdapt hst).map_eq

/-- Images of the vector increment by measurable maps are independent of the
past, in particular the projections onto one or two coordinates. -/
theorem HasGaussianIncrementCharacteristic.indep_increment_map
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Type*} [MeasurableSpace E]
    {f : (ι → ℝ) → E} (hf : Measurable f) :
    Indep (MeasurableSpace.comap (f ∘ (X t - X s)) inferInstance) (F s) μ := by
  refine indep_of_indep_of_le_left (h.indep_increment hAdapt hst) ?_
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- The scalar increment is independent of the original earlier filtration. -/
theorem HasGaussianIncrementCharacteristic.indep_increment_coord
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    Indep (MeasurableSpace.comap (fun ω => X t ω i - X s ω i) inferInstance) (F s) μ :=
  h.indep_increment_map hAdapt hst (measurable_pi_apply i)

/-- A pair of coordinate increments is jointly independent of the earlier filtration. -/
theorem HasGaussianIncrementCharacteristic.indep_increment_pair
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    {s t : ℝ≥0} (hst : s ≤ t) (i j : ι) :
    Indep (MeasurableSpace.comap
      (fun ω => (X t ω i - X s ω i, X t ω j - X s ω j)) inferInstance) (F s) μ :=
  h.indep_increment_map hAdapt hst ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- Each coordinate is a real Brownian motion in the literal Mathlib sense. -/
theorem HasGaussianIncrementCharacteristic.isBrownianReal
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    (hZero : X 0 =ᵐ[μ] 0) (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (i : ι) :
    IsBrownianReal (fun t ω => X t ω i) μ := by
  have hIncr := hasIndepIncrements_of_indep_filtration hAdapt (fun {s t} hst =>
    h.indep_increment hAdapt (s := s) (t := t) hst)
  have hIncrScalar : HasIndepIncrements (fun t ω => X t ω i) μ :=
    hIncr.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
  refine ⟨hIncrScalar.isPreBrownianReal_of_hasLaw ?_,
    hCont.mono fun _ hc => (continuous_apply i).comp hc⟩
  intro t
  have hLaw := h.hasLaw_increment_coord hAdapt (zero_le : 0 ≤ t) i
  rw [tsub_zero] at hLaw
  refine hLaw.congr ?_
  filter_upwards [hZero] with ω hω
  change X 0 ω = 0 at hω
  simp [hω]

/-- The entire coordinate paths are mutually independent. -/
theorem HasGaussianIncrementCharacteristic.iIndepFun_paths
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    (hZero : X 0 =ᵐ[μ] 0) : iIndepFun (fun i ω t => X t ω i) μ := by
  classical
  have hZeroSubtract (t : ℝ≥0) (i : ι) :
      (fun ω => X t ω i - X 0 ω i) =ᵐ[μ] (fun ω => X t ω i) := by
    filter_upwards [hZero] with ω hω
    change X 0 ω = 0 at hω
    simp [hω]
  have hLaw (t : ℝ≥0) (i : ι) : HasLaw (fun ω => X t ω i) (gaussianReal 0 t) μ := by
    simpa only [tsub_zero] using
      (h.hasLaw_increment_coord hAdapt (zero_le : 0 ≤ t) i).congr (hZeroSubtract t i).symm
  have hIndependent (t : ℝ≥0) : iIndepFun (fun i ω => X t ω i) μ :=
    (h.iIndepFun_increment hAdapt (zero_le : 0 ≤ t)).congr (hZeroSubtract t)
  have hIncr := hasIndepIncrements_of_indep_filtration hAdapt (fun {s t} hst =>
    h.indep_increment hAdapt (s := s) (t := t) hst)
  have hVectorGaussian : IsGaussianProcess X μ :=
    hIncr.isGaussianProcess (fun t => (hIndependent t).hasGaussianLaw
      (fun i => (hLaw t i).hasGaussianLaw)) hZero
  have hCoordsGaussian : IsGaussianProcess
      (fun (p : (i : ι) × ℝ≥0) ω => X p.2 ω p.1) μ := by
    refine ((hVectorGaussian.comp_right (fun (p : (i : ι) × ℝ≥0) => p.2)).comp_left
      (fun p => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) p.1))
  refine hCoordsGaussian.iIndepFun_of_covariance_eq_zero
    (fun i t => (hLaw t i).aemeasurable) ?_
  have hOrdered (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
      cov[fun ω => X s ω i, fun ω => X t ω j; μ] = 0 := by
    have hi := (hLaw s i).hasGaussianLaw.memLp_two
    have hj := (hLaw s j).hasGaussianLaw.memLp_two
    have hd := (h.hasLaw_increment_coord hAdapt hst j).hasGaussianLaw.memLp_two
    have hPast : IndepFun (fun ω => X s ω i) (fun ω => X t ω j - X s ω j) μ := by
      rw [IndepFun_iff_Indep]
      have hProj := h.indep_increment_map hAdapt hst (measurable_pi_apply j)
      have hMeas : Measurable[F s] (fun ω => X s ω i) :=
        (measurable_pi_apply i).comp (hAdapt s).measurable
      exact (indep_of_indep_of_le_right hProj hMeas.comap_le).symm
    have hDecompose : (fun ω => X t ω j) =
        (fun ω => X s ω j) + (fun ω => X t ω j - X s ω j) := by
      ext ω
      simp
    rw [hDecompose, covariance_add_right hi hj hd,
      ((hIndependent s).indepFun hij).covariance_eq_zero hi hj,
      hPast.covariance_eq_zero hi hd, add_zero]
  intro i j hij s t
  rcases le_total s t with hst | hts
  · exact hOrdered i j hij s t hst
  · rw [covariance_comm]
    exact hOrdered j i hij.symm t s hts

/-- The complex exponential compensated at half the bracket rate. -/
def gaussianCompensatedExponential (Y : ℝ≥0 → Ω → ℝ) (rate : ℝ) : ℝ≥0 → Ω → ℂ :=
  fun t ω => Complex.exp
    (Complex.ofReal (Y t ω) * Complex.I + Complex.ofReal ((t : ℝ) * rate / 2))

omit [Fintype ι] in
/-- If the compensated complex exponential is a martingale, multiply by the
inverse of the earlier phase to obtain the characteristic function of the increment. -/
theorem setIntegral_characteristic_of_gaussianCompensatedExponential_martingale
    {Y : ℝ≥0 → Ω → ℝ} {rate : ℝ} (hAdapt : StronglyAdapted F Y)
    (hM : Martingale (gaussianCompensatedExponential Y rate) F μ)
    {s t : ℝ≥0} (hst : s ≤ t) {U : Set Ω} (hU : MeasurableSet[F s] U) :
    (∫ ω in U, Complex.exp (Complex.ofReal (Y t ω - Y s ω) * Complex.I) ∂μ) =
      Complex.ofReal (μ U).toReal * Complex.exp (Complex.ofReal (-((↑(t - s) : ℝ) * rate) / 2)) := by
  let Z := gaussianCompensatedExponential Y rate
  let q (ω : Ω) := Complex.exp
    (-(Complex.ofReal (Y s ω) * Complex.I) - Complex.ofReal ((t : ℝ) * rate / 2))
  have hq : StronglyMeasurable[F s] q := by
    apply Measurable.stronglyMeasurable
    have := (hAdapt s).measurable
    fun_prop
  have hqBound : ∀ ω, ‖q ω‖ ≤ Real.exp (-((t : ℝ) * rate / 2)) := by
    intro ω
    simp [q, Complex.norm_exp, Complex.mul_re]
  have hInt : Integrable (fun ω => q ω * Z t ω) μ :=
    (hM.integrable t).bdd_mul (hq.mono (F.le s)).aestronglyMeasurable (Filter.Eventually.of_forall hqBound)
  have hPull := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hq hInt (hM.integrable t)
  have hProd : μ[fun ω => q ω * Z t ω | F s] =ᵐ[μ] fun ω => q ω * Z s ω := by
    filter_upwards [hPull, hM.condExp_ae_eq hst] with ω hp hm
    change μ[Z t | F s] ω = Z s ω at hm
    simpa only [ContinuousLinearMap.mul_apply', hm] using hp
  have hCancelT (ω : Ω) : q ω * Z t ω =
      Complex.exp (Complex.ofReal (Y t ω - Y s ω) * Complex.I) := by
    dsimp [q, Z, gaussianCompensatedExponential]
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hCancelS (ω : Ω) : q ω * Z s ω =
      Complex.exp (Complex.ofReal (-((↑(t - s) : ℝ) * rate) / 2)) := by
    dsimp [q, Z, gaussianCompensatedExponential]
    rw [← Complex.exp_add, NNReal.coe_sub hst]
    congr 1
    push_cast
    ring
  calc
    _ = ∫ ω in U, q ω * Z t ω ∂μ := by simp_rw [hCancelT]
    _ = ∫ ω in U, μ[fun z => q z * Z t z | F s] ω ∂μ :=
      (setIntegral_condExp (F.le s) hInt hU).symm
    _ = ∫ ω in U, q ω * Z s ω ∂μ := by
      refine setIntegral_congr_ae (F.le s U hU) ?_
      filter_upwards [hProd] with ω hω _ using hω
    _ = _ := by simp_rw [hCancelS, setIntegral_const, Complex.real_smul, measureReal_def]

/-- The test-on-earlier-events characteristic identity follows once the
compensated exponential of every real linear combination is a martingale. -/
theorem hasGaussianIncrementCharacteristic_of_compensatedExponential
    (hAdapt : StronglyAdapted F X)
    (h : ∀ ξ : ι → ℝ, Martingale
      (gaussianCompensatedExponential (fun t ω => ∑ i, ξ i * X t ω i) (∑ i, (ξ i) ^ 2)) F μ) :
    HasGaussianIncrementCharacteristic X F μ := by
  intro s t hst U hU ξ
  have hY : StronglyAdapted F (fun t ω => ∑ i, ξ i * X t ω i) := by
    intro r
    apply Measurable.stronglyMeasurable
    have := (hAdapt r).measurable
    fun_prop
  simpa only [← Finset.sum_sub_distrib, mul_sub] using
    setIntegral_characteristic_of_gaussianCompensatedExponential_martingale
      hY (h ξ) hst hU

omit [Fintype ι] in
private theorem setIntegral_timeIntegral_swap_bounded
    (Y : ℝ → Ω → ℝ) (hY : ∀ r, Measurable (Y r))
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun r => Y r ω))
    (C : ℝ) (hBound : ∀ r ω, ‖Y r ω‖ ≤ C) (a b : ℝ) (U : Set Ω) :
    (∫ ω in U, (∫ r in Set.Ioc a b, Y r ω) ∂μ) =
      ∫ r in Set.Ioc a b, ∫ ω in U, Y r ω ∂μ := by
  classical
  obtain ⟨N, hBad, hN, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  let V (r : ℝ) (ω : Ω) : ℝ := Nᶜ.indicator (Y r) ω
  have hVCont (ω : Ω) : Continuous (fun r => V r ω) := by
    by_cases hω : ω ∈ N
    · simpa [V, hω, Set.indicator_of_notMem] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · have hGood : Continuous (fun r => Y r ω) := by
        by_contra hBadω
        exact hω (hBad hBadω)
      simpa [V, hω, Set.indicator_of_mem] using hGood
  have hV : Measurable (Function.uncurry V) :=
    measurable_uncurry_of_continuous_of_measurable hVCont (fun r => (hY r).indicator hN.compl)
  have hVBound (p : ℝ × Ω) : ‖V p.1 p.2‖ ≤ C := by
    by_cases hω : p.2 ∈ N
    · simpa [V, hω, Set.indicator_of_notMem] using (norm_nonneg (Y p.1 p.2)).trans (hBound p.1 p.2)
    · simpa [V, hω, Set.indicator_of_mem] using hBound p.1 p.2
  have hVeq : ∀ᵐ ω ∂μ.restrict U, ∀ r, V r ω = Y r ω :=
    (ae_restrict_of_ae (compl_mem_ae_iff.mpr hNull)).mono fun ω hω r =>
      Set.indicator_of_mem hω _
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hInt : Integrable (Function.uncurry (fun ω r => V r ω))
      ((μ.restrict U).prod (volume.restrict (Set.Ioc a b))) :=
    Integrable.of_bound (hV.comp measurable_swap).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hVBound p.swap)
  calc
    _ = ∫ ω in U, (∫ r in Set.Ioc a b, V r ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hVeq] with ω hω using by simp_rw [hω]
    _ = ∫ r in Set.Ioc a b, ∫ ω in U, V r ω ∂μ := integral_integral_swap hInt
    _ = _ := by
      simp_rw [show ∀ r, (∫ ω in U, V r ω ∂μ) = ∫ ω in U, Y r ω ∂μ from
        fun r => integral_congr_ae (hVeq.mono fun ω hω => hω r)]

private theorem exponential_mul_eq_of_linear_integral
    (y : ℝ → ℝ) (hy : Continuous y) (a b k : ℝ) (hab : a ≤ b)
    (hODE : ∀ v, a ≤ v → y v - y a = -k * ∫ r in a..v, y r) :
    Real.exp (k * b) * y b = Real.exp (k * a) * y a := by
  let z (v : ℝ) := y a - k * ∫ r in a..v, y r
  have hzEq (v : ℝ) (hv : a ≤ v) : z v = y v := by
    dsimp [z]
    linarith [hODE v hv]
  have hzDeriv (v : ℝ) : HasDerivAt z (-(k * y v)) v := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      (hy.intervalIntegrable a v) (hy.stronglyMeasurableAtFilter volume _) hy.continuousAt
    simpa [z, Pi.sub_def] using (hasDerivAt_const v (y a)).sub (hp.const_mul k)
  have hzCont : Continuous z := continuous_iff_continuousAt.mpr fun v => (hzDeriv v).continuousAt
  have hFactor : Continuous (fun v => Real.exp (k * v) * z v) := by fun_prop
  have hZeroDeriv (v : ℝ) (hv : v ∈ Set.Ioo a b) :
      HasDerivAt (fun v => Real.exp (k * v) * z v) 0 v := by
    have hDeriv := ((hasDerivAt_id' v).const_mul k).exp.mul (hzDeriv v)
    have hCancel : Real.exp (k * v) * (k * 1) * z v +
        Real.exp (k * v) * -(k * y v) = 0 := by
      rw [hzEq v hv.1.le]
      ring
    simpa only [Pi.mul_def, hCancel] using hDeriv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hFactor.continuousOn hZeroDeriv (intervalIntegrable_const (c := 0))
  rw [intervalIntegral.integral_zero, hzEq a le_rfl, hzEq b hab] at hFTC
  exact sub_eq_zero.mp hFTC.symm

omit [Fintype ι] in
private theorem martingale_exponential_mul_of_bounded_dynkin
    (Y : ℝ≥0 → Ω → ℝ) (hY : StronglyAdapted F Y)
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun r => Y r ω))
    (C k : ℝ) (hBound : ∀ r ω, ‖Y r ω‖ ≤ C)
    (hDynkin : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃U : Set Ω⦄, MeasurableSet[F s] U →
      (∫ ω in U, (Y t ω - Y s ω) ∂μ) =
        -k * ∫ ω in U, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), Y r.toNNReal ω) ∂μ) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (k * (t : ℝ)) * Y t ω) F μ := by
  let Z (t : ℝ≥0) (ω : Ω) := Real.exp (k * (t : ℝ)) * Y t ω
  have hZa : StronglyAdapted F Z := by
    intro r
    exact stronglyMeasurable_const.mul (hY r)
  have hYi (r : ℝ≥0) : Integrable (Y r) μ :=
    Integrable.of_bound ((hY r).mono (F.le r)).aestronglyMeasurable C
      (Filter.Eventually.of_forall (hBound r))
  refine ⟨hZa, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) ((hYi t).const_mul _)
    (fun U _ _ => ((hYi s).const_mul _).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm
  intro U hU _
  let y (v : ℝ) := ∫ ω in U, Y v.toNNReal ω ∂μ
  have hYc : ∀ᵐ ω ∂μ.restrict U, Continuous (fun r : ℝ => Y r.toNNReal ω) :=
    (ae_restrict_of_ae hCont).mono fun _ hω => hω.comp continuous_real_toNNReal
  have hy : Continuous y := continuous_of_dominated
    (fun v => (hYi v.toNNReal).restrict.aestronglyMeasurable)
    (fun v => Filter.Eventually.of_forall (hBound v.toNNReal)) (integrable_const C) hYc
  have hVolterra (v : ℝ) (hv : (s : ℝ) ≤ v) :
      y v - y (s : ℝ) = -k * ∫ r in (s : ℝ)..v, y r := by
    have hv0 : 0 ≤ v := s.coe_nonneg.trans hv
    have hcv : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv0
    have hsv : s ≤ v.toNNReal := NNReal.coe_le_coe.mp (hcv.symm ▸ hv)
    have hSwap := setIntegral_timeIntegral_swap_bounded (μ := μ)
      (fun r ω => Y r.toNNReal ω) (fun r => ((hY r.toNNReal).mono (F.le r.toNNReal)).measurable)
      (hCont.mono fun _ hω => hω.comp continuous_real_toNNReal) C
      (fun r => hBound r.toNNReal) (s : ℝ) v U
    dsimp [y]
    rw [Real.toNNReal_coe, ← integral_sub (hYi v.toNNReal).restrict (hYi s).restrict,
      hDynkin hsv hU, hcv, hSwap, intervalIntegral.integral_of_le hv]
  have hEq := exponential_mul_eq_of_linear_integral y hy (s : ℝ) (t : ℝ) k
    (by exact_mod_cast hst) hVolterra
  simpa [Z, y, integral_const_mul] using hEq.symm

omit [Fintype ι] in
/-- The Dynkin identities for sine and cosine imply the compensated complex
exponential martingale. The time integral and constant bracket rate are written
in the same form as the scalar intrinsic Dynkin identity. -/
theorem martingale_gaussianCompensatedExponential_of_trigonometricDynkin
    {Y : ℝ≥0 → Ω → ℝ} {rate : ℝ} (hY : StronglyAdapted F Y)
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun r => Y r ω))
    (hDynkin : ∀ f : ℝ → ℝ, (f = Real.cos ∨ f = Real.sin) →
      ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃U : Set Ω⦄, MeasurableSet[F s] U →
        (∫ ω in U, (f (Y t ω) - f (Y s ω)) ∂μ) =
          (1 / 2 : ℝ) * ∫ ω in U,
            (∫ r in Set.Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (Y r.toNNReal ω) * rate) ∂μ) :
    Martingale (gaussianCompensatedExponential Y rate) F μ := by
  have hODE (f : ℝ → ℝ) (hf : f = Real.cos ∨ f = Real.sin) (hfc : Continuous f)
      (hfb : ∀ x, ‖f x‖ ≤ 1) (hSecond : iteratedDeriv 2 f = fun x => -f x) :
      Martingale (fun (t : ℝ≥0) ω => Real.exp ((rate / 2) * (t : ℝ)) * f (Y t ω)) F μ := by
    refine martingale_exponential_mul_of_bounded_dynkin (fun t ω => f (Y t ω))
      (fun t => hfc.comp_stronglyMeasurable (hY t)) (hCont.mono fun _ hω => hfc.comp hω)
      1 (rate / 2) (fun t ω => hfb (Y t ω)) ?_
    intro s t hst U hU
    have hIdentity := hDynkin f hf hst hU
    simp_rw [hSecond, integral_mul_const, integral_neg] at hIdentity
    rw [hIdentity]
    ring
  have hCosSecond : iteratedDeriv 2 Real.cos = fun x => -Real.cos x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_cos']
    funext x
    simpa only [Pi.neg_def, Real.deriv_sin] using (deriv.neg (f := Real.sin) (x := x))
  have hSinSecond : iteratedDeriv 2 Real.sin = fun x => -Real.sin x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_sin,
      Real.deriv_cos']
  have hCos := hODE Real.cos (Or.inl rfl) Real.continuous_cos
    (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one x) hCosSecond
  have hSin := hODE Real.sin (Or.inr rfl) Real.continuous_sin
    (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x) hSinSecond
  have hMap (V : ℝ≥0 → Ω → ℝ) (hV : Martingale V F μ) (L : ℝ →L[ℝ] ℂ) :
      Martingale (fun t ω => L (V t ω)) F μ := by
    refine ⟨fun t => L.continuous.comp_stronglyMeasurable (hV.stronglyAdapted t), ?_⟩
    intro s t hst
    exact ((L.comp_condExp_comm (hV.integrable t)).symm).trans
      ((hV.condExp_ae_eq hst).mono fun _ hω => congrArg L hω)
  let Lsin := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
  have hSum := (hMap _ hCos Complex.ofRealCLM).add (hMap _ hSin Lsin)
  convert hSum using 1
  funext t ω
  simp only [gaussianCompensatedExponential, Complex.exp_add, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_exp, Pi.add_apply,
    Complex.ofRealCLM_apply, Lsin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.ofReal_mul]
  rw [show (t : ℝ) * rate / 2 = rate / 2 * (t : ℝ) by ring]
  ring

/-- The intrinsic Dynkin identities for all linear combinations give the
Gaussian increment characteristic identities for the original vector. -/
theorem hasGaussianIncrementCharacteristic_of_trigonometricDynkin
    (hAdapt : StronglyAdapted F X) (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hDynkin : ∀ (ξ : ι → ℝ) (f : ℝ → ℝ), (f = Real.cos ∨ f = Real.sin) →
      ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃U : Set Ω⦄, MeasurableSet[F s] U →
        (∫ ω in U, (f (∑ i, ξ i * X t ω i) - f (∑ i, ξ i * X s ω i)) ∂μ) =
          (1 / 2 : ℝ) * ∫ ω in U,
            (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
              iteratedDeriv 2 f (∑ i, ξ i * X r.toNNReal ω i) * (∑ i, (ξ i) ^ 2)) ∂μ) :
    HasGaussianIncrementCharacteristic X F μ := by
  apply hasGaussianIncrementCharacteristic_of_compensatedExponential hAdapt
  intro ξ
  have hY : StronglyAdapted F (fun t ω => ∑ i, ξ i * X t ω i) := by
    intro t
    apply Measurable.stronglyMeasurable
    have := (hAdapt t).measurable
    fun_prop
  have hYc : ∀ᵐ ω ∂μ, Continuous (fun t => ∑ i, ξ i * X t ω i) :=
    hCont.mono (fun _ hc => continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hc))
  exact martingale_gaussianCompensatedExponential_of_trigonometricDynkin hY hYc
    (fun f hf {_ _} hst {_} hU => hDynkin ξ f hf hst hU)

end ExactSolIPS
