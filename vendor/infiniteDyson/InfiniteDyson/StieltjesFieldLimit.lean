module

public import InfiniteDyson.StieltjesAnalyticLimit
public import InfiniteDyson.FiniteStieltjesProcess
public import InfiniteDyson.ProgressiveVersions
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Simultaneous analytic versions in Proposition 8.24 of Assiotis–Li,
arXiv:2609.26386v1. Adaptation is obtained by causal time integration
and pointwise measurable limits on the original filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

def finiteStieltjesField (I : Finset ℤ) (X : Particles Ω) (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  finiteStieltjes I (fun i => X i t ω) z

/-- Pointwise version of the causal time integral, defined even on exceptional
paths. On continuous paths it is the actual integral at every time. -/
def adaptedComplexTimePrimitive (K : Time → Ω → ℂ) (t : Time) (ω : Ω) : ℂ :=
  ⟨adaptedTimePrimitive (fun s ω => (K s ω).re) t ω,
    adaptedTimePrimitive (fun s ω => (K s ω).im) t ω⟩

omit [IsProbabilityMeasure P] in
theorem stronglyAdapted_adaptedComplexTimePrimitive
    {K : Time → Ω → ℂ} (hK : StronglyAdapted F K) :
    StronglyAdapted F (adaptedComplexTimePrimitive K) := by
  have hRe := adaptedTimePrimitive_stronglyAdapted F _
    (fun t => Complex.continuous_re.comp_stronglyMeasurable (hK t))
  have hIm := adaptedTimePrimitive_stronglyAdapted F _
    (fun t => Complex.continuous_im.comp_stronglyMeasurable (hK t))
  intro t
  have ht := (Complex.continuous_ofReal.comp_stronglyMeasurable (hRe t)).add
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (hIm t)).const_mul Complex.I)
  convert ht using 1
  funext ω
  apply Complex.ext <;> simp [adaptedComplexTimePrimitive, Complex.mul_re, Complex.mul_im]

omit m in
theorem adaptedComplexTimePrimitive_eq_integral
    (K : Time → Ω → ℂ) (ω : Ω) (hK : Continuous (fun s => K s ω)) (t : Time) :
    adaptedComplexTimePrimitive K t ω =
      ∫ r in (0 : ℝ)..(t : ℝ), K r.toNNReal ω := by
  have hKi : IntervalIntegrable (fun r : ℝ => K r.toNNReal ω) volume 0 (t : ℝ) :=
    (hK.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (f := fun r : ℝ => K r.toNNReal ω) hKi
  have him := Complex.imCLM.intervalIntegral_comp_comm
    (f := fun r : ℝ => K r.toNNReal ω) hKi
  simp only [Complex.reCLM_apply] at hre
  simp only [Complex.imCLM_apply] at him
  apply Complex.ext
  · simpa only [adaptedComplexTimePrimitive, ← intervalIntegral.integral_of_le t.coe_nonneg, hre] using
      adaptedTimePrimitive_eq_integral (fun s ω => (K s ω).re) ω (Complex.continuous_re.comp hK) t
  · simpa only [adaptedComplexTimePrimitive, ← intervalIntegral.integral_of_le t.coe_nonneg, him] using
      adaptedTimePrimitive_eq_integral (fun s ω => (K s ω).im) ω (Complex.continuous_im.comp hK) t

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.stronglyAdapted_finiteStieltjesField
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    StronglyAdapted F (fun t ω => finiteStieltjesField I X t ω z) := by
  intro t
  change StronglyMeasurable[F t] (fun ω => ∑ i ∈ I, resolvent (X i t ω) z)
  exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    ((contDiff_resolvent_particle hz).continuous.comp_stronglyMeasurable (hX.stronglyAdapted hi t))

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.stronglyAdapted_burgersDrift_finiteStieltjesField
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    StronglyAdapted F (fun t ω => burgersDrift β (finiteStieltjesField I X t ω) z) := by
  intro t
  have hs (k : ℕ) : StronglyMeasurable[F t]
      (fun ω => ∑ i ∈ I, resolvent (X i t ω) z ^ k) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      ((contDiff_resolvent_particle hz).continuous.pow k).comp_stronglyMeasurable (hX.stronglyAdapted hi t)
  have he (ω : Ω) : burgersDrift β (finiteStieltjesField I X t ω) z =
      (β : ℂ) / 4 * (2 * finiteStieltjesField I X t ω z * (∑ i ∈ I, resolvent (X i t ω) z ^ 2)) +
        (2 - (β : ℂ)) / 4 * (2 * ∑ i ∈ I, resolvent (X i t ω) z ^ 3) := by
    have hn (i : ℤ) (_ : i ∈ I) := real_sub_ne_zero_of_mem_upperHalfPlane (X i t ω) hz
    change burgersDrift β (finiteStieltjes I (fun i => X i t ω)) z = _
    simp only [finiteStieltjesField, burgersDrift, deriv_sq_finiteStieltjes I _ hn,
      deriv_deriv_finiteStieltjes I _ hn]
  simp_rw [he]
  exact ((((hX.stronglyAdapted_finiteStieltjesField hz t).const_mul (2 : ℂ)).mul (hs 2)).const_mul
    ((β : ℂ) / 4)).add (((hs 3).const_mul (2 : ℂ)).const_mul ((2 - (β : ℂ)) / 4))

/-- A simultaneous spectral field for the finite noise. The causal integral
agrees with the ordinary time integral on the common continuous-path event. -/
def finiteBurgersNoise (β : ℝ) (I : Finset ℤ) (X : Particles Ω)
    (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  finiteStieltjesField I X t ω z - finiteStieltjesField I X 0 ω z -
    adaptedComplexTimePrimitive (fun s ω => burgersDrift β (finiteStieltjesField I X s ω) z) t ω

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.stronglyAdapted_finiteBurgersNoise
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    StronglyAdapted F (fun t ω => finiteBurgersNoise β I X t ω z) := by
  have h := hX.stronglyAdapted_finiteStieltjesField hz
  exact fun t => ((h t).sub ((h 0).mono (F.mono bot_le))).sub
    (stronglyAdapted_adaptedComplexTimePrimitive (hX.stronglyAdapted_burgersDrift_finiteStieltjesField hz) t)

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.ae_finiteBurgersNoise_eq_residual
    (hX : FiniteDysonSolution P F B β I x X) :
    ∀ᵐ ω ∂P, ∀ t : Time, ∀ z ∈ upperHalfPlane,
      finiteBurgersNoise β I X t ω z =
        burgersResidual β (fun s => finiteStieltjesField I X s ω) t z := by
  filter_upwards [hX.2] with ω hω t z hz
  have hD (k : ℕ) := continuousOn_iterated_spectralDerivative_finiteStieltjes I
    (fun (s : Time) i => X i s ω) hω.1 k
  have hC : ContinuousOn (fun p : Time × ℂ =>
      burgersDrift β (finiteStieltjesField I X p.1 ω) p.2) (univ ×ˢ upperHalfPlane) := by
    apply ((((hD 0).const_mul ((β : ℂ) / 2)).mul (hD 1)).add
      ((hD 2).const_mul ((2 - (β : ℂ)) / 4))).congr
    intro p hp
    exact burgersDrift_eq_of_differentiableAt β
      ((differentiableOn_finiteStieltjes I (fun i => X i p.1 ω)).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds hp.2))
  have hc := continuous_timeSlice_of_continuousOn
    (f := fun s => burgersDrift β (finiteStieltjesField I X s ω)) hC hz
  unfold finiteBurgersNoise burgersResidual stieltjesTimePrimitive
  rw [adaptedComplexTimePrimitive_eq_integral
    (fun s ω => burgersDrift β (finiteStieltjesField I X s ω) z) ω hc t]

theorem FiniteDysonSolution.ae_finiteBurgersNoise_eq_ito (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ t, finiteBurgersNoise β I X t ω z = hX.finiteStieltjesIto hB hz t ω := by
  filter_upwards [hX.ae_finiteBurgersNoise_eq_residual, hX.ae_finite_stieltjes_ito hB hz]
    with ω h₁ h₂ t
  rw [h₁ t z hz, burgersResidual, stieltjesTimePrimitive]
  change finiteStieltjes I (fun i => X i t ω) z - finiteStieltjes I (fun i => X i 0 ω) z -
    (∫ r in (0 : ℝ)..(t : ℝ), burgersDrift β (finiteStieltjes I (fun i => X i r.toNNReal ω)) z) = _
  rw [(h₂.2.2 t).2]
  abel

theorem FiniteDysonSolution.finiteBurgersNoise_martingale (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Martingale (fun t ω => finiteBurgersNoise β I X t ω z) F P :=
  (hX.finiteStieltjesIto_martingale hB hz).congr (hX.stronglyAdapted_finiteBurgersNoise hz)
    (fun t => (hX.ae_finiteBurgersNoise_eq_ito hB hz).mono fun _ h => (h t).symm)

/-- The finite noise version, progressive at every fixed spectral argument. -/
def finiteProgressiveBurgersNoise (β : ℝ) (I : Finset ℤ) (X : Particles Ω)
    (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  progressiveVersion (fun s ω => finiteBurgersNoise β I X s ω z) t ω

omit [IsProbabilityMeasure P] in
theorem FiniteDysonSolution.ae_finiteProgressiveBurgersNoise_eq_residual
    (hX : FiniteDysonSolution P F B β I x X) :
    ∀ᵐ ω ∂P, ∀ t : Time, ∀ z ∈ upperHalfPlane,
      finiteProgressiveBurgersNoise β I X t ω z =
        burgersResidual β (fun s => finiteStieltjesField I X s ω) t z := by
  filter_upwards [hX.ae_finiteBurgersNoise_eq_residual, hX.2] with ω he hω t z hz
  let f := fun s => finiteStieltjesField I X s ω
  have hD (k : ℕ) := continuousOn_iterated_spectralDerivative_finiteStieltjes I
    (fun (s : Time) i => X i s ω) hω.1 k
  have hR := holomorphicField_burgersResidual β (f := f)
    (fun s => differentiableOn_finiteStieltjes I (fun i => X i s ω)) (fun k _ => hD k)
  have hTc : Continuous (fun s => burgersResidual β f s z) :=
    continuous_timeSlice_of_continuousOn (f := burgersResidual β f) hR.1 hz
  unfold finiteProgressiveBurgersNoise progressiveVersion
  simp_rw [he _ z hz]
  exact ((hTc.tendsto t).comp (leftTimeGrid_tendsto t)).limUnder_eq

theorem FiniteDysonSolution.finiteProgressiveBurgersNoise_martingale
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Martingale (fun t ω => finiteProgressiveBurgersNoise β I X t ω z) F P := by
  have ha := progressiveVersion_isStronglyProgressive F _
    (hX.stronglyAdapted_finiteBurgersNoise hz)
  refine (hX.finiteBurgersNoise_martingale hB hz).congr ha.stronglyAdapted fun t => ?_
  filter_upwards [hX.ae_finiteBurgersNoise_eq_residual,
    hX.ae_finiteProgressiveBurgersNoise_eq_residual] with ω h₁ h₂
  exact (h₁ t z hz).trans (h₂ t z hz).symm

/-- Version of the limiting martingale candidate defined by the finite path
residuals. Measurable pointwise limits provide its values on all sample paths. -/
def progressiveBurgersNoiseLimit (β : ℝ) (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω)
    (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  limUnder atTop (fun N => finiteProgressiveBurgersNoise β (I N) (XN N) t ω z)

omit [IsProbabilityMeasure P] in
theorem isStronglyProgressive_progressiveBurgersNoiseLimit
    {I : ℕ → Finset ℤ} {x : ℕ → ℤ → ℝ} {XN : ℕ → Particles Ω}
    (hXN : ∀ N, FiniteDysonSolution P F B β (I N) (x N) (XN N))
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    IsStronglyProgressive F (fun t ω => progressiveBurgersNoiseLimit β I XN t ω z) := by
  have hprog (N : ℕ) : IsStronglyProgressive F
      (fun t ω => finiteProgressiveBurgersNoise β (I N) (XN N) t ω z) :=
    progressiveVersion_isStronglyProgressive F _ ((hXN N).stronglyAdapted_finiteBurgersNoise hz)
  intro T
  let : MeasurableSpace Ω := F T
  exact StronglyMeasurable.limUnder fun N => hprog N T

omit [IsProbabilityMeasure P] in
/-- The common probability-one event of Proposition 8.24 in the upper
half-plane. The stochastic martingale passage uses the separate stopping and
moment estimates of Lemma 8.23. -/
theorem ae_progressiveBurgersNoiseLimit_of_coupledLimit
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ) :
    ∀ᵐ ω ∂P,
      HolomorphicField (fun t => shiftedStieltjes X γ t ω) ∧
      HolomorphicField (fun t => progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN t ω) ∧
      TendstoLocallyUniformlyOn
        (fun N (p : Time × ℂ) => finiteProgressiveBurgersNoise β (a N).labels (XN N) p.1 ω p.2)
        (fun p => progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN p.1 ω p.2)
        atTop (univ ×ˢ upperHalfPlane) ∧
      ∀ z ∈ upperHalfPlane,
        progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN 0 ω z = 0 ∧
        ∀ t : Time,
          IntervalIntegrable (fun s : ℝ =>
            burgersDrift β (shiftedStieltjes X γ s.toNNReal ω) z) volume 0 (t : ℝ) ∧
          shiftedStieltjes X γ t ω z = shiftedStieltjes X γ 0 ω z +
            progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN t ω z +
            ∫ s in (0 : ℝ)..(t : ℝ), burgersDrift β (shiftedStieltjes X γ s.toNNReal ω) z := by
  have hc := ae_all_iff.mpr fun N => (hXN N).2
  have he := ae_all_iff.mpr fun N => (hXN N).ae_finiteProgressiveBurgersNoise_eq_residual
  filter_upwards [hlim, hc, he] with ω hω hC hE
  let I := fun N => (a N).labels
  let q := fun (N : ℕ) (t : Time) i => XN N i t ω
  let f := fun t => shiftedStieltjes X γ t ω
  have hq (N i) (hi : i ∈ I N) : Continuous (fun t => q N t i) := (hC N).1 i hi
  obtain ⟨hf, hR, hRlim⟩ := holomorphicField_and_residual_limit_of_finiteStieltjes
    I q β hq (f := f) hω.2.2
  have hprog := hRlim.congr fun N p hp => (hE N p.1 p.2 hp.2).symm
  have hieq (t : Time) {z : ℂ} (hz : z ∈ upperHalfPlane) :
      progressiveBurgersNoiseLimit β I XN t ω z = burgersResidual β f t z :=
    (hprog.tendsto_at (show (t,z) ∈ (univ : Set Time) ×ˢ upperHalfPlane from ⟨mem_univ t, hz⟩)).limUnder_eq
  have hMap : EqOn (fun p : Time × ℂ => progressiveBurgersNoiseLimit β I XN p.1 ω p.2)
      (fun p => burgersResidual β f p.1 p.2) (univ ×ˢ upperHalfPlane) :=
    fun p hp => hieq p.1 hp.2
  have hHol : HolomorphicField (fun t => progressiveBurgersNoiseLimit β I XN t ω) :=
    ⟨hR.1.congr hMap, fun t => (hR.2 t).congr fun _ hz => hieq t hz⟩
  refine ⟨hf, hHol, hprog.congr_right fun p hp => (hMap hp).symm, fun z hz => ?_⟩
  rw [hieq 0 hz, burgersResidual_zero]
  refine ⟨rfl, fun t => ?_⟩
  have hD := (tendstoLocallyUniformlyOn_burgersDrift_finiteStieltjes I q β hq
    (f := f) hω.2.2).2.2
  have hd := continuous_timeSlice_of_continuousOn (f := fun t => burgersDrift β (f t)) hD hz
  refine ⟨(hd.comp continuous_real_toNNReal).intervalIntegrable _ _, ?_⟩
  rw [hieq t hz, burgersResidual, stieltjesTimePrimitive]
  change f t z = f 0 z + (f t z - f 0 z -
    (∫ s in (0 : ℝ)..(t : ℝ), burgersDrift β (f s.toNNReal) z)) + _
  abel

end
end InfiniteDyson
