module

public import InfiniteDyson.DysonCutoffGluing
public import InfiniteDyson.FiniteItoProducts
public import InfiniteDyson.ContinuousOptionalStopping
public import InfiniteDyson.ContinuousThresholdStop
public import MatrixBougerol.RelativeNullAugmentation

/-! Radial and exit probability estimates for finite Dyson localization.
The relative filtration is used only for intermediate stochastic arguments;
the gluing theorem returns the original filtration. The final exit-exhaustion
reduction keeps any required stopped Dynkin estimate explicit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousFiniteDriverItoProduct

namespace InfiniteDyson

noncomputable section

/-- Adjoining only ambient-measurable null sets preserves the exact
Brownian-family hypotheses, without completing the ambient measure. -/
theorem BrownianFamily.on_relativeFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time m} {B : Particles Ω}
    (hB : BrownianFamily P F B) : BrownianFamily P (relativeFiltration P F) B := by
  refine ⟨fun i => ⟨(hB.1 i).1,
    (stronglyAdapted_mono P F (B i) (hB.stronglyAdapted i)).adapted⟩, hB.2.1, ?_⟩
  intro s t hst
  exact indep_relativeCompletion_left P (hB.2.2 s t hst)

/-- An actual cutoff family may be used in the relative filtration while
its paths, equations and `StrongFor` property remain exactly the same. -/
theorem DysonCutoffFamily.on_relativeFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ}
    {β : ℝ} {x : ℤ → ℝ} {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : DysonCutoffFamily P F B I β x δ Z) :
    DysonCutoffFamily P (relativeFiltration P F) B I β x δ Z :=
  ⟨hZ.strong, fun n i => stronglyAdapted_mono P F (Z n i) (hZ.adapted n i),
    hZ.padded, hZ.continuous, hZ.equation⟩

/-- The literal clipped reciprocal has nonnegative radial contribution
bounded by one, including at the diagonal. -/
theorem jacobiGapRegularization_radial_bounds (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    0 ≤ r * jacobiGapRegularization δ r ∧ r * jacobiGapRegularization δ r ≤ 1 := by
  have hd : 0 < max (δ ^ 2) (r ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_left _ _)
  have he : r * jacobiGapRegularization δ r = r ^ 2 / max (δ ^ 2) (r ^ 2) := by
    rw [jacobiGapRegularization]
    ring
  rw [he]
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr (le_max_right _ _)⟩

/-- Exact radial pair symmetrization for the globally clipped Dyson drift.
No ordering or noncollision hypothesis is required. -/
theorem dysonCutoffDrift_radial_pair {ι : Type*} [Fintype ι]
    (β δ : ℝ) (z : ι → ℝ) :
    (∑ i, 2 * z i * dysonCutoffDrift β δ z i) =
      β / 2 * ∑ i, ∑ j, (z i - z j) * jacobiGapRegularization δ (z i - z j) := by
  let q := fun i j => z i * jacobiGapRegularization δ (z i - z j)
  have hrev (i j : ι) : jacobiGapRegularization δ (z j - z i) =
      -jacobiGapRegularization δ (z i - z j) := by
    simpa only [neg_sub] using jacobiGapRegularization_neg δ (z i - z j)
  have hp (i j : ι) : q i j + q j i =
      (z i - z j) * jacobiGapRegularization δ (z i - z j) := by
    dsimp [q]
    rw [hrev]
    ring
  have hs : (∑ i, ∑ j, q i j) + (∑ i, ∑ j, q j i) =
      ∑ i, ∑ j, (z i - z j) * jacobiGapRegularization δ (z i - z j) := by
    simp_rw [← hp, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, q j i) = ∑ i, ∑ j, q i j := Finset.sum_comm
  rw [hswap] at hs
  calc
    _ = β * ∑ i, ∑ j, q i j := by
      simp only [dysonCutoffDrift, Finset.mul_sum, q]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← hs]; ring

/-- The cutoff square-radius generator is nonnegative and bounded above
uniformly in the cutoff. This replaces the exact noncolliding identity by
a global inequality valid for every regularized configuration. -/
theorem dysonCutoffDrift_radius_generator_bounds {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ) (z : ι → ℝ) :
    0 ≤ (Fintype.card ι : ℝ) + ∑ i, 2 * z i * dysonCutoffDrift β δ z i ∧
    (Fintype.card ι : ℝ) + ∑ i, 2 * z i * dysonCutoffDrift β δ z i ≤
      (Fintype.card ι : ℝ) + β / 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  classical
  rw [dysonCutoffDrift_radial_pair]
  have hsum0 : 0 ≤ ∑ i, ∑ j, (z i - z j) * jacobiGapRegularization δ (z i - z j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (jacobiGapRegularization_radial_bounds δ hδ _).1
  have hsum : (∑ i, ∑ j, (z i - z j) * jacobiGapRegularization δ (z i - z j)) ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    calc
      _ ≤ ∑ i, ∑ j, if i = j then (0 : ℝ) else 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          simp
        · simpa only [hij, ↓reduceIte] using (jacobiGapRegularization_radial_bounds δ hδ (z i - z j)).2
      _ = _ := by
        have hf (i j : ι) : (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
          split_ifs <;> norm_num
        simp_rw [hf, Finset.sum_sub_distrib]
        simp
        ring
  constructor
  · exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hsum0)
  · nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ β / 2)]

/-- The Euclidean square radius of a finite configuration. -/
def dysonRadius {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ := ∑ i, z i ^ 2

/-- The literal square-radius generator for the identity-diffusion cutoff equation. -/
def dysonCutoffRadiusGenerator {ι : Type*} [Fintype ι]
    (β δ : ℝ) (z : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) + ∑ i, 2 * z i * dysonCutoffDrift β δ z i

/-- The actual finite-driver product rule produces a true continuous
martingale for the cutoff square-radius residual. The horizon L² premise
is supplied by the already-constructed cutoff solution's Picard moment cap. -/
theorem exists_dysonCutoff_radius_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ (i : I) T, MemLp (horizonIntegrand (fun t ω => X t ω i) T) 2 (volume.prod P))
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) :
    ∃ M : Time → Ω → ℝ,
      Martingale M F P ∧ (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      (M 0 =ᵐ[P] 0) ∧
      (∀ᵐ ω ∂P, ∀ T, dysonRadius (X T ω) - dysonRadius (X 0 ω) =
        (∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffRadiusGenerator β δ (X r.toNNReal ω)) + M T ω) := by
  classical
  let Xi := fun (i : I) t ω => X t ω i
  let a := fun (i : I) t ω => dysonCutoffDrift β δ (X t ω) i
  let K := fun (i j : I) (_t : Time) (_ω : Ω) => if i = j then (1 : ℝ) else 0
  have hXi (i : I) : StronglyAdapted F (Xi i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hXic (i : I) : ∀ᵐ ω ∂P, Continuous (fun t => Xi i t ω) :=
    hXc.mono fun _ hc => (continuous_apply i).comp hc
  have hKa (i j : I) : StronglyAdapted F (K i j) := fun _ => stronglyMeasurable_const
  have hKc (i j : I) : ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i j : I) : ∀ᵐ ω ∂P, ∀ t, ‖K i j t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => by dsimp [K]; split_ifs <;> norm_num
  have hac (i : I) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => a i r.toNNReal ω) volume s t := by
    filter_upwards [hXc] with ω hc
    intro s t
    exact (((dysonCutoffDrift_coordinate_lipschitz β δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKI (i j : I) := continuousLocalIto_of_constant (hB.1 j).1 F
    (hB.stronglyAdapted j) (hB.increment_indep_past j) (K i j) (hKa i j) (hKc i j)
    (if i = j then 1 else 0) (fun _ _ => rfl)
  have hXI (i : I) (T : Time) : (fun ω => Xi i T ω - Xi i 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω =>
        ∑ j : I, continuousLocalIto (hB.1 j).1 F (hB.stronglyAdapted j)
          (hB.increment_indep_past j) (K i j) (hKa i j) (hKc i j) T ω := by
    filter_upwards [hXe, ae_all_iff.mpr (hKI i)] with ω he hk
    simp_rw [hk]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change X T ω i - X 0 ω i - _ = _
    rw [← intervalIntegral.integral_of_le T.coe_nonneg, he T i, he 0 i]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    dsimp only [a]
    ring
  let J := fun (i j : I) => weightedLocalIto (hB.1 j).1 F (hB.stronglyAdapted j)
    (hB.increment_indep_past j) (Xi i) (K i j) (hXi i) (hKa i j) (hXic i) (hKc i j)
  have hJm (i j : I) : Martingale (J i j) F P :=
    weightedLocalIto_martingale_of_bounded (hB.1 j).1 F (hB.stronglyAdapted j)
      (hB.increment_indep_past j) (Xi i) (K i j) (hXi i) (hKa i j) (hXic i) (hKc i j)
      1 (hKb i j) (hXH i)
  have hJc (i j : I) : ∀ᵐ ω ∂P, Continuous (fun t => J i j t ω) :=
    (continuousLocalIto_spec (hB.1 j).1 F (hB.stronglyAdapted j)
      (hB.increment_indep_past j) _ _ _).2.1
  have hJ0 (i j : I) : J i j 0 =ᵐ[P] 0 := continuousLocalIto_zero_time
    (hB.1 j).1 F (hB.stronglyAdapted j) (hB.increment_indep_past j) _ _ _
  have hprod (i : I) := continuous_finite_driver_product_ito
    (fun j : I => B j) (fun j => (hB.1 j).1) F
    (fun j => hB.stronglyAdapted j) (fun j => hB.increment_indep_past j)
    (fun j k hjk s t _ => hB.increments_indep (fun he => hjk (Subtype.ext he)) s t)
    (fun j k _ s t hst => hB.pair_increment_indep_past j k s t hst)
    (Xi i) (Xi i) (a i) (a i) (hXi i) (hXi i) (hXic i) (hXic i) (hac i) (hac i)
    (K i) (K i) (hKa i) (hKa i) (hKc i) (hKc i) (hXI i) (hXI i)
  let W := fun t ω => ∑ i : I, ∑ j : I, J i j t ω
  have hWm : Martingale W F P := martingale_finset_sum F _ Finset.univ
    (fun i _ => martingale_finset_sum F _ Finset.univ (fun j _ => hJm i j))
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hJc i)] with ω hc
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j
  have hW0 : W 0 =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hJ0 i)] with ω hzero
    simp only [W, hzero, Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨fun t ω => W t ω + W t ω, hWm.add hWm,
    hWc.mono (fun _ hc => hc.add hc), ?_, ?_⟩
  · filter_upwards [hW0] with ω hzero
    simp only [hzero, Pi.zero_apply, zero_add]
  · filter_upwards [ae_all_iff.mpr hprod, hXc] with ω hp hc
    intro T
    have he := congrArg (fun f : I → ℝ => ∑ i, f i) (funext fun i => hp i T)
    have hgen : (∑ i : I, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        Xi i r.toNNReal ω * a i r.toNNReal ω + Xi i r.toNNReal ω * a i r.toNNReal ω +
          ∑ j : I, K i j r.toNNReal ω * K i j r.toNNReal ω) =
        ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffRadiusGenerator β δ (X r.toNNReal ω) := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
      rw [← integral_finsetSum]
      · congr 1
        ext r
        simp only [K, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, dysonCutoffRadiusGenerator, Fintype.card_coe, Xi, a,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        simp only [two_mul, add_mul, Finset.sum_add_distrib]
        ring
      · intro i _
        have hcont : Continuous (fun r : ℝ =>
            Xi i r.toNNReal ω * a i r.toNNReal ω + Xi i r.toNNReal ω * a i r.toNNReal ω +
              ∑ j : I, K i j r.toNNReal ω * K i j r.toNNReal ω) := by
          have hxc := ((continuous_apply i).comp hc).comp continuous_real_toNNReal
          have hac := ((dysonCutoffDrift_coordinate_lipschitz β δ hδ i).continuous.comp hc).comp
            continuous_real_toNNReal
          exact ((hxc.mul hac).add (hxc.mul hac)).add
            (continuous_finsetSum _ fun j _ => by dsimp only [K]; exact continuous_const)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
          (hcont.intervalIntegrable 0 T)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
    change (∑ i : I, Xi i T ω * Xi i T ω) - (∑ i : I, Xi i 0 ω * Xi i 0 ω) =
      _ + W T ω + W T ω at he
    rw [hgen] at he
    simpa only [dysonRadius, pow_two, Xi, add_assoc] using he

/-- The vector horizon cap produced by the actual Picard construction
supplies every scalar horizon L² input used in the radial product formula. -/
theorem horizonIntegrand_eval_memLp_of_vector_moments
    {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time m)
    (X : Time → Ω → ι → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) :
    ∀ i T, MemLp (horizonIntegrand (fun t ω => X t ω i) T) 2 (volume.prod P) := by
  intro i
  apply horizonIntegrand_memLp_of_uniform_second_moment F _
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (continuous_apply i).comp hc) (fun t => (hX2 t).eval i)
  intro T
  obtain ⟨C, hC, hb⟩ := hcap T
  refine ⟨Real.toNNReal C, fun t ht => ?_⟩
  rw [Real.coe_toNNReal C hC]
  apply le_trans ?_ (hb t ht)
  apply integral_mono ((hX2 t).eval i).integrable_sq (hX2 t).norm.integrable_sq
  intro ω
  simpa only [Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg (X t ω i)) (norm_le_pi_norm (X t ω) i) 2

/-- A true martingale starting at zero has zero mean at every deterministic time. -/
theorem martingale_integral_eq_zero_of_initial
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Time → Ω → ℝ}
    (hM : Martingale M F P) (hzero : M 0 =ᵐ[P] 0) (T : Time) :
    (∫ ω, M T ω ∂P) = 0 := by
  have he := hM.setIntegral_eq (show (0 : Time) ≤ T from bot_le) (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at he
  exact he.symm.trans ((integral_congr_ae hzero).trans (integral_zero Ω ℝ))

/-- Actual bounded optional sampling turns the radial martingale identity
into the uniform-in-cutoff stopped radius estimate. The stopping time is
arbitrary and genuine; no stopped Dynkin formula is assumed. -/
theorem dysonCutoff_stopped_radius_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXp : IsStronglyProgressive F X)
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ)
    (T : Time) (hτT : ∀ ω, τ ω ≤ (T : WithTop Time)) :
    Integrable (fun ω => dysonRadius (X (τ ω).untopA ω)) P ∧
      (∫ ω, dysonRadius (X (τ ω).untopA ω) ∂P) ≤
        (∫ ω, dysonRadius (X 0 ω) ∂P) +
          ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  let C := (I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)
  have hgen (z : I → ℝ) : 0 ≤ dysonCutoffRadiusGenerator β δ z ∧
      dysonCutoffRadiusGenerator β δ z ≤ C := by
    simpa only [dysonCutoffRadiusGenerator, Fintype.card_coe] using
      dysonCutoffDrift_radius_generator_bounds β δ hβ hδ z
  have hC : 0 ≤ C := (hgen 0).1.trans (hgen 0).2
  obtain ⟨M, hM, hMc, hM0, he⟩ := exists_dysonCutoff_radius_martingale hB I β δ hδ X hXa hXc
    (horizonIntegrand_eval_memLp_of_vector_moments F X hXa hXc hX2 hcap) x hXe
  obtain ⟨hMi, hMs⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hMc τ hτ T hτT
  have hMmean : (∫ ω, stoppedValue M τ ω ∂P) = 0 := by
    have hm := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.trans (martingale_integral_eq_zero_of_initial hM hM0 (T + 1))
  have hR0 : Integrable (fun ω => dysonRadius (X 0 ω)) P :=
    integrable_finsetSum _ fun i _ => ((hX2 0).eval i).integrable_sq
  have hbound : ∀ᵐ ω ∂P, dysonRadius (X (τ ω).untopA ω) ≤
      dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω := by
    filter_upwards [he] with ω heω
    let t := (τ ω).untopA
    have ht : t ≤ T := WithTop.untopA_le (hτT ω)
    have hd : (∫ r in (0 : ℝ)..(t : ℝ), dysonCutoffRadiusGenerator β δ (X r.toNNReal ω)) ≤
        C * (T : ℝ) := by
      calc
        _ ≤ ‖∫ r in (0 : ℝ)..(t : ℝ), dysonCutoffRadiusGenerator β δ (X r.toNNReal ω)‖ := le_abs_self _
        _ ≤ C * |(t : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun r _ => by rw [Real.norm_of_nonneg (hgen _).1]; exact (hgen _).2)
        _ ≤ C * (T : ℝ) := by
          rw [sub_zero, abs_of_nonneg t.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hC
    have hh := heω t
    change dysonRadius (X t ω) ≤ dysonRadius (X 0 ω) + C * (T : ℝ) + M t ω
    linarith
  have hdom : Integrable (fun ω => dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω) P :=
    (hR0.add (integrable_const _)).add hMi
  have hRm : AEStronglyMeasurable (fun ω => dysonRadius (X (τ ω).untopA ω)) P := by
    have hs := (stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ => ((continuous_apply i).comp_stronglyMeasurable hs).pow 2).aestronglyMeasurable
  have hRi : Integrable (fun ω => dysonRadius (X (τ ω).untopA ω)) P := by
    apply hdom.mono' hRm
    filter_upwards [hbound] with ω hb
    rw [Real.norm_of_nonneg (show 0 ≤ dysonRadius (X (τ ω).untopA ω) from
      Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact hb
  refine ⟨hRi, ?_⟩
  have hi := integral_mono_ae hRi hdom hbound
  have hsum : (∫ ω, dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω ∂P) =
      (∫ ω, dysonRadius (X 0 ω) ∂P) + C * (T : ℝ) := by
    calc
      _ = (∫ ω, dysonRadius (X 0 ω) + C * (T : ℝ) ∂P) +
          ∫ ω, stoppedValue M τ ω ∂P := by
        convert! integral_add (hR0.add (integrable_const (C * (T : ℝ)))) hMi using 1
      _ = _ := by
        rw [hMmean, add_zero]
        convert! integral_add hR0 (integrable_const (C * (T : ℝ))) using 1; simp
  exact hi.trans_eq hsum

/-- The original cutoff process has an everywhere-continuous version in
the relative filtration, and every bounded relative stopping time obeys the
actual stopped radial expectation estimate. No progressive-measurability
premise is added to the supplied original process. -/
theorem exists_dysonCutoff_relative_stopped_radius
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) :
    ∃ V : Time → Ω → I → ℝ,
      StronglyAdapted (relativeFiltration P F) V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = X t ω) ∧
      ∀ (τ : Ω → WithTop Time), IsStoppingTime (relativeFiltration P F) τ →
        ∀ T : Time, (∀ ω, τ ω ≤ (T : WithTop Time)) →
          Integrable (fun ω => dysonRadius (V (τ ω).untopA ω)) P ∧
          (∫ ω, dysonRadius (V (τ ω).untopA ω) ∂P) ≤ dysonRadius x +
            ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  obtain ⟨V, hVa, hVc, hVX⟩ := exists_everywhere_continuous_relative_version hXa hXc
  have hV2 (t : Time) : MemLp (V t) 2 P :=
    (hX2 t).ae_eq (hVX.mono fun _ hv => (hv t).symm)
  have hVcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖V t ω‖ ^ 2 ∂P) ≤ C := by
    intro T
    obtain ⟨C, hC, hb⟩ := hcap T
    refine ⟨C, hC, fun t ht => ?_⟩
    calc
      _ = ∫ ω, ‖X t ω‖ ^ 2 ∂P := integral_congr_ae
        (hVX.mono fun _ hv => congrArg (fun z => ‖z‖ ^ 2) (hv t))
      _ ≤ C := hb t ht
  have hVe : ∀ᵐ ω ∂P, ∀ T i, V T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (V r.toNNReal ω) i := by
    filter_upwards [hXe, hVX] with ω he hv
    intro T i
    simp_rw [hv]
    exact he T i
  have hV0 : (fun ω => V 0 ω) =ᵐ[P] (fun _ => x) := by
    filter_upwards [hVe, ae_all_iff.mpr (fun i : I =>
      (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  refine ⟨V, hVa, hVc, hVX, ?_⟩
  intro τ hτ T hτT
  obtain ⟨hi, hb⟩ := dysonCutoff_stopped_radius_bound hB.on_relativeFiltration I β δ hβ hδ
    V hVa (Eventually.of_forall hVc) (hVa.isStronglyProgressive_of_continuous hVc)
    hV2 hVcap x hVe τ hτ T hτT
  refine ⟨hi, ?_⟩
  have hinit : (∫ ω, dysonRadius (V 0 ω) ∂P) = dysonRadius x := by
    calc
      _ = ∫ _ : Ω, dysonRadius x ∂P := integral_congr_ae
        (hV0.mono fun _ hz => congrArg dysonRadius hz)
      _ = _ := by simp
  rwa [hinit] at hb

/-- At any finite upper threshold time, a continuous monitor has reached
the threshold, whether or not it started above the threshold. -/
theorem upperThresholdTime_value_ge {Ω : Type*} (Y : Time → Ω → ℝ)
    (R : ℝ) (ω : Ω) (hc : Continuous (fun t => Y t ω)) (t : Time)
    (ht : upperThresholdTime Y R ω = (t : WithTop Time)) : R ≤ Y t ω := by
  obtain ⟨s, hst, hs⟩ := (upperThresholdTime_le_iff hc).mp ht.le
  have hts : t ≤ s := WithTop.coe_le_coe.mp (ht ▸
    (upperThresholdTime_le_iff hc).mpr ⟨s, le_rfl, hs⟩)
  exact (le_antisymm hst hts) ▸ hs

/-- The stopped radial estimate gives a genuine maximal radius probability
bound for an everywhere-continuous cutoff solution. No collision estimate or
assumed maximal inequality enters this result. -/
theorem dysonCutoff_radius_hit_probability_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (r : ℝ) (hr : 0 ≤ r) (T : Time) :
    r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ≤
      (∫ ω, dysonRadius (X 0 ω) ∂P) +
        ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  let Y := fun t ω => dysonRadius (X t ω)
  have hYa : StronglyAdapted F Y := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      ((continuous_apply i).comp_stronglyMeasurable (hXa t)).pow 2
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hXc ω)).pow 2
  let τ := upperThresholdTime Y r
  have hτ : IsStoppingTime F τ := upperThresholdTime_isStoppingTime hYa.adapted hYc r
  let ρ := fun ω => min (T : WithTop Time) (τ ω)
  have hρ : IsStoppingTime F ρ := (isStoppingTime_const F T).min hτ
  have hρT : ∀ ω, ρ ω ≤ (T : WithTop Time) := fun _ => min_le_left _ _
  obtain ⟨hi, hb⟩ := dysonCutoff_stopped_radius_bound hB I β δ hβ hδ X hXa
    (Eventually.of_forall hXc) (hXa.isStronglyProgressive_of_continuous hXc)
    hX2 hcap x hXe ρ hρ T hρT
  have hsub : {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ⊆
      {ω | r ≤ dysonRadius (X (ρ ω).untopA ω)} := by
    intro ω hhit
    have ht : τ ω ≤ (T : WithTop Time) := (upperThresholdTime_le_iff (hYc ω)).mpr hhit
    have hn : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
    have heq : τ ω = (((τ ω).untopA : Time) : WithTop Time) := by
      rw [WithTop.untopA_eq_untop hn]
      exact (WithTop.coe_untop _ _).symm
    change r ≤ Y (ρ ω).untopA ω
    rw [show ρ ω = τ ω from min_eq_right ht]
    exact upperThresholdTime_value_ge Y r ω (hYc ω) _ heq
  calc
    _ ≤ r * P.real {ω | r ≤ dysonRadius (X (ρ ω).untopA ω)} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) hr
    _ ≤ ∫ ω, dysonRadius (X (ρ ω).untopA ω) ∂P :=
      mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _) hi r
    _ ≤ _ := hb

/-- Vanishing finite-horizon exit probabilities imply almost-sure exit
exhaustion. Integer horizons suffice, so a single probability-one event works
for every real nonnegative horizon. Measurability of the exit map is not
needed as a separate premise for this outer-measure argument. -/
theorem ae_exit_exhaustion_of_probability_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (τ : ℕ → Ω → WithTop Time)
    (hprob : ∀ k : ℕ, Tendsto (fun n => P.real {ω | τ n ω ≤ ((k : Time) : WithTop Time)})
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ n, (T : WithTop Time) < τ n ω := by
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∃ n, (((k : Time) : WithTop Time)) < τ n ω := by
    have hbound (n : ℕ) : P.real {ω | ∀ n, τ n ω ≤ ((k : Time) : WithTop Time)} ≤
        P.real {ω | τ n ω ≤ ((k : Time) : WithTop Time)} :=
      measureReal_mono (fun ω hω => hω n)
    have hzero : P.real {ω | ∀ n, τ n ω ≤ ((k : Time) : WithTop Time)} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (hprob k) hbound) (measureReal_nonneg)
    apply ae_iff.mpr
    simpa only [not_exists, not_lt] using ((measureReal_eq_zero_iff (by finiteness)).mp hzero)
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  intro T
  obtain ⟨k, hkT⟩ := exists_nat_ge T
  obtain ⟨n, hn⟩ := hω k
  exact ⟨n, lt_of_le_of_lt (by exact_mod_cast hkT) hn⟩

/-- A vanishing-exit-probability estimate is sufficient for the actual
original-filtration strong finite Dyson solution constructed by gluing. -/
theorem DysonCutoffFamily.finiteDysonSolution_of_exit_probability
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : DysonCutoffFamily P F B I β x δ Z)
    (hB : BrownianFamily P F B) (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (R : ℕ → ℝ)
    (hprob : ∀ k : ℕ, Tendsto (fun n => P.real {ω | dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => Z n i t ω) ≤ ((k : Time) : WithTop Time)}) atTop (𝓝 0)) :
    StrongFor P B (dysonCutoffGlue Z) ∧
      FiniteDysonSolution P F B β I x (dysonCutoffGlue Z) :=
  hZ.finiteDysonSolution_of_exit_exhaustion hB hδ hδmono hx R
    (ae_exit_exhaustion_of_probability_tendsto_zero _ hprob)

/-- A named stopped-Dynkin expectation bound for a nonnegative continuous
monitor implies its genuine maximal hitting bound. This generic reduction
can also be applied to a localized logarithmic collision barrier. -/
theorem continuous_nonneg_hit_probability_of_stopped_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time m) (Y : Time → Ω → ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hY0 : ∀ t ω, 0 ≤ Y t ω)
    (T : Time) (A : ℝ)
    (hstop : ∀ (τ : Ω → WithTop Time), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop Time)) →
      Integrable (fun ω => Y (τ ω).untopA ω) P ∧ (∫ ω, Y (τ ω).untopA ω ∂P) ≤ A)
    (r : ℝ) (hr : 0 ≤ r) :
    r * P.real {ω | ∃ s ≤ T, r ≤ Y s ω} ≤ A := by
  let τ := upperThresholdTime Y r
  have hτ : IsStoppingTime F τ := upperThresholdTime_isStoppingTime hYa.adapted hYc r
  let ρ := fun ω => min (T : WithTop Time) (τ ω)
  obtain ⟨hi, hb⟩ := hstop ρ ((isStoppingTime_const F T).min hτ) (fun _ => min_le_left _ _)
  have hsub : {ω | ∃ s ≤ T, r ≤ Y s ω} ⊆ {ω | r ≤ Y (ρ ω).untopA ω} := by
    intro ω hhit
    have ht : τ ω ≤ (T : WithTop Time) := (upperThresholdTime_le_iff (hYc ω)).mpr hhit
    have hn : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
    have heq : τ ω = (((τ ω).untopA : Time) : WithTop Time) := by
      rw [WithTop.untopA_eq_untop hn]
      exact (WithTop.coe_untop _ _).symm
    change r ≤ Y (ρ ω).untopA ω
    rw [show ρ ω = τ ω from min_eq_right ht]
    exact upperThresholdTime_value_ge Y r ω (hYc ω) _ heq
  calc
    _ ≤ r * P.real {ω | r ≤ Y (ρ ω).untopA ω} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) hr
    _ ≤ ∫ ω, Y (ρ ω).untopA ω ∂P := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => hY0 _ ω) hi r
    _ ≤ A := hb

/-- A genuine maximal radial probability estimate is available on an
actual relative-filtration continuous version of any supplied cutoff solution
with the moment data already produced by global Picard. -/
theorem exists_dysonCutoff_relative_radius_hit_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) :
    ∃ V : Time → Ω → I → ℝ,
      StronglyAdapted (relativeFiltration P F) V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = X t ω) ∧
      ∀ (r : ℝ), 0 ≤ r → ∀ T : Time,
        r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} ≤ dysonRadius x +
          ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  obtain ⟨V, hVa, hVc, hVX, hstop⟩ := exists_dysonCutoff_relative_stopped_radius hB I β δ hβ hδ
    X hXa hXc hX2 hcap x hXe
  refine ⟨V, hVa, hVc, hVX, ?_⟩
  intro r hr T
  apply continuous_nonneg_hit_probability_of_stopped_bound (relativeFiltration P F)
    (fun t ω => dysonRadius (V t ω))
    (fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      ((continuous_apply i).comp_stronglyMeasurable (hVa t)).pow 2)
    (fun ω => continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hVc ω)).pow 2)
    (fun t ω => Finset.sum_nonneg fun i _ => sq_nonneg _) T _ ?_ r hr
  exact fun τ hτ hτT => hstop τ hτ T hτT

/-- A barrier whose stopped value is nonnegative and has the supplied
Dynkin expectation cap controls every event on which it exceeds a threshold.
The event implication may hold only almost surely. -/
theorem stopped_barrier_event_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Ω → ℝ) (hWi : Integrable W P) (hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω)
    (A r : ℝ) (hr : 0 ≤ r) (hWA : (∫ ω, W ω ∂P) ≤ A)
    (E : Set Ω) (hE : ∀ᵐ ω ∂P, ω ∈ E → r ≤ W ω) : r * P.real E ≤ A := by
  have hm : P.real E ≤ P.real {ω | r ≤ W ω} := ENNReal.toReal_mono (by finiteness)
    (measure_mono_ae hE)
  exact (mul_le_mul_of_nonneg_left hm hr).trans
    ((mul_meas_ge_le_integral_of_nonneg hW0 hWi r).trans hWA)

/-- Diverging barrier thresholds and a uniform stopped expectation cap
force the controlled event probabilities to vanish. This supplies the final
probability limit once a stopped radial or logarithmic Dynkin bound is known. -/
theorem probability_tendsto_zero_of_scaled_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hrtop : Tendsto r atTop atTop) (A : ℝ)
    (hb : ∀ n, r n * P.real (E n) ≤ A) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (le_div_iff₀ (hr n)).mpr (by simpa only [mul_comm] using hb n))
  exact Tendsto.div_atTop tendsto_const_nhds hrtop

/-- The genuine maximal radial bound applies directly to the supplied
original-filtration cutoff paths. The relative-filtration continuous version
is eliminated using its simultaneous all-time almost-sure equality. -/
theorem dysonCutoff_radius_hit_probability_bound_of_ae_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (r : ℝ) (hr : 0 ≤ r) (T : Time) :
    r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ≤ dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  obtain ⟨V, _hVa, _hVc, hVX, hb⟩ := exists_dysonCutoff_relative_radius_hit_bound hB I β δ hβ hδ
    X hXa hXc hX2 hcap x hXe
  have he : {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} =ᵐ[P]
      {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} := by
    filter_upwards [hVX] with ω hv
    simp only [hv]
  have hm : P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} =
      P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} :=
    congrArg ENNReal.toReal (measure_congr he)
  rw [hm]
  exact hb r hr T

end
end InfiniteDyson
