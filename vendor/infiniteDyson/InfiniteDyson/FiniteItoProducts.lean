module

public import InfiniteDyson.FiniteDysonInputs
public import MatrixBougerol.ContinuousFiniteDriverItoProduct
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.L2FiniteDriverPicardStep

/-! True compensated-product martingales for the finite-driver calculus
behind Assiotis–Li, Lemma 8.22. The moment assumptions below are explicit
horizon L² assumptions; the product and bounded-multiplier steps are proved. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.L2FiniteDriverPicardStep

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The horizon indicator commutes with products because it is idempotent. -/
theorem horizonIntegrand_mul (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    horizonIntegrand (fun t ω => X t ω * H t ω) T =
      fun z => horizonIntegrand X T z * horizonIntegrand H T z := by
  funext z
  by_cases hz : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, hz]

/-- Multiplication by a bounded continuous adapted coefficient preserves
horizon L² membership. This closes the weighted-integrand obligation in Lemma 8.22. -/
theorem horizonIntegrand_mul_memLp_of_bounded
    (F : Filtration ℝ≥0 mΩ) (X H : ℝ≥0 → Ω → ℝ)
    (hHa : StronglyAdapted F H) (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ))
    (hX : MemLp (horizonIntegrand X T) 2 (volume.prod P)) :
    MemLp (horizonIntegrand (fun t ω => X t ω * H t ω) T) 2 (volume.prod P) := by
  have hH := horizonIntegrand_memLp_two F H hHa hHc C T hHb
  have hm : AEStronglyMeasurable (horizonIntegrand (fun t ω => X t ω * H t ω) T)
      (volume.prod P) := by
    rw [horizonIntegrand_mul]
    exact hX.aestronglyMeasurable.mul hH.aestronglyMeasurable
  apply (hX.const_mul (C : ℝ)).of_le hm
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hHb] with z hz
  by_cases hw : z ∈ itoTimeWindow T
  · simp only [horizonIntegrand, indicator_of_mem hw, norm_mul,
      Real.norm_of_nonneg C.coe_nonneg]
    calc
      ‖X z.1.toNNReal z.2‖ * ‖H z.1.toNNReal z.2‖ ≤
          ‖X z.1.toNNReal z.2‖ * C :=
        mul_le_mul_of_nonneg_left (hz z.1.toNNReal) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · simp only [horizonIntegrand, indicator_of_notMem hw, mul_zero, norm_zero, le_refl]

/-- The weighted canonical local integral is a true martingale when the
state has finite horizon L² energy and the multiplier is bounded. -/
theorem weightedLocalIto_martingale_of_bounded
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (X H : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted F X) (hHa : StronglyAdapted F H)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (C : ℝ≥0)
    (hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ))
    (hX : ∀ T, MemLp (horizonIntegrand X T) 2 (volume.prod P)) :
    Martingale (weightedLocalIto hB F hBa hind X H hXa hHa hXc hHc) F P := by
  apply continuousLocalIto_martingale_of_memLp
  intro T
  exact horizonIntegrand_mul_memLp_of_bounded F X H hHa hHc C T hHb (hX T)

/-- A finite sum of real martingales is a true real martingale. -/
theorem martingale_finset_sum {ι : Type*} (F : Filtration ℝ≥0 mΩ)
    (J : ι → ℝ≥0 → Ω → ℝ) (I : Finset ι)
    (hJ : ∀ j ∈ I, Martingale (J j) F P) :
    Martingale (fun t ω => ∑ j ∈ I, J j t ω) F P := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using martingale_const F P (0 : ℝ)
  | @insert j I hj ih =>
      have h := (hJ j (Finset.mem_insert_self j I)).add
        (ih (fun k hk => hJ k (Finset.mem_insert_of_mem hk)))
      convert! h using 1
      ext t ω
      simp only [Finset.sum_insert hj, Pi.add_apply]

/-- Fubini converts uniform finite-prefix second moments into the actual
joint time–probability L² horizon class. No horizon membership is assumed. -/
theorem horizonIntegrand_memLp_of_uniform_second_moment
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, X s ω ^ 2 ∂P) ≤ (A : ℝ)) :
    ∀ T, MemLp (horizonIntegrand X T) 2 (volume.prod P) := by
  intro T
  obtain ⟨A, hA⟩ := hcap T
  exact (horizon_memLp_and_energy F X hXa hXc hX2 T A hA).1

/-- The projected bounded scalar stochastic integral has the second-moment
cap needed to discharge the finite-prefix moment premise in Lemma 8.22. -/
theorem continuousLocalIto_energy_le_of_bounded
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    (∫ ω, continuousLocalIto hB F hBa hind K hKa hKc T ω ^ 2 ∂P) ≤
      (C : ℝ) ^ 2 * T := by
  have hK2 := boundedAdapted_memLp_two F K hKa C hKb
  have hcap (s : ℝ≥0) : (∫ ω, K s ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 := by
    calc
      _ ≤ ∫ _ : Ω, (C : ℝ) ^ 2 ∂P := by
        apply integral_mono_ae (hK2 s).integrable_sq (integrable_const _)
        filter_upwards [hKb] with ω hω
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (hω s) 2
      _ = _ := by simp
  have henergy := (horizon_memLp_and_energy F K hKa hKc hK2 T (C ^ 2)
    (fun s _ => by simpa only [NNReal.coe_pow] using hcap s)).2
  rw [continuousLocalIto_energy_of_memLp hB F hBa hind K hKa hKc T
    (horizonIntegrand_memLp_two F K hKa hKc C T hKb)]
  simpa only [NNReal.coe_pow] using henergy

/-- The actual weighted stochastic integrals give a continuous true real
martingale version of the compensated product in Lemma 8.22. Horizon L² of
`X` and `Y` is a named moment premise, rather than an unproved integrability claim. -/
theorem exists_compensated_product_martingale_of_horizon_memLp
    {ι : Type*} [Fintype ι]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted F (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (F s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (F s) P)
    (X Y : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted F X) (hYa : StronglyAdapted F Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted F (K j)) (hHa : ∀ j, StronglyAdapted F (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (C D : ι → ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hHb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖H j t ω‖ ≤ (D j : ℝ))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB j) F (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (hYI : ∀ S, (fun ω => Y S ω - Y 0 ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB j) F (hBa j) (hind j) (H j) (hHa j) (hHc j) S ω)
    (hX : ∀ T, MemLp (horizonIntegrand X T) 2 (volume.prod P))
    (hY : ∀ T, MemLp (horizonIntegrand Y T) 2 (volume.prod P)) :
    ∃ V : ℝ≥0 → Ω → ℝ, Martingale V F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω)) ∧
      ∀ᵐ ω ∂P, ∀ T,
        V T ω = X T ω * Y T ω - X 0 ω * Y 0 ω -
          ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω * H j r.toNNReal ω := by
  classical
  let U := fun j => weightedLocalIto (hB j) F (hBa j) (hind j)
    X (H j) hXa (hHa j) hXc (hHc j)
  let W := fun j => weightedLocalIto (hB j) F (hBa j) (hind j)
    Y (K j) hYa (hKa j) hYc (hKc j)
  let V := fun t ω => (∑ j, U j t ω) + ∑ j, W j t ω
  have hUm (j) : Martingale (U j) F P :=
    weightedLocalIto_martingale_of_bounded (hB j) F (hBa j) (hind j)
      X (H j) hXa (hHa j) hXc (hHc j) (D j) (hHb j) hX
  have hWm (j) : Martingale (W j) F P :=
    weightedLocalIto_martingale_of_bounded (hB j) F (hBa j) (hind j)
      Y (K j) hYa (hKa j) hYc (hKc j) (C j) (hKb j) hY
  have hVm : Martingale V F P :=
    (martingale_finset_sum F U Finset.univ (fun j _ => hUm j)).add
      (martingale_finset_sum F W Finset.univ (fun j _ => hWm j))
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    have hUc j := weightedLocalIto_continuous (hB j) F (hBa j) (hind j)
      X (H j) hXa (hHa j) hXc (hHc j)
    have hWc j := weightedLocalIto_continuous (hB j) F (hBa j) (hind j)
      Y (K j) hYa (hKa j) hYc (hKc j)
    filter_upwards [ae_all_iff.mpr hUc, ae_all_iff.mpr hWc] with ω hu hw
    exact (continuous_finsetSum _ (fun j _ => hu j)).add
      (continuous_finsetSum _ (fun j _ => hw j))
  refine ⟨V, hVm, hVc, ?_⟩
  have hz : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume s t :=
    Eventually.of_forall fun _ _ _ => intervalIntegrable_const
  have hp := continuous_finite_driver_product_ito B hB F hBa hind hcross hjoint
    X Y (fun _ _ => 0) (fun _ _ => 0) hXa hYa hXc hYc hz hz
    K H hKa hHa hKc hHc
    (fun S => by simpa only [integral_zero, sub_zero] using hXI S)
    (fun S => by simpa only [integral_zero, sub_zero] using hYI S)
  simp only [mul_zero, zero_add] at hp
  filter_upwards [hp] with ω hω
  intro T
  dsimp only [V, U, W]
  linarith only [hω T]

/-- The compensated-product theorem with explicit deterministic-time second
moments and uniform finite-prefix bounds. Fubini supplies both joint horizon
L² classes internally, and bounded multipliers give the weighted classes. -/
theorem exists_compensated_product_martingale_of_uniform_second_moments
    {ι : Type*} [Fintype ι]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted F (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (F s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (F s) P)
    (X Y : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted F X) (hYa : StronglyAdapted F Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted F (K j)) (hHa : ∀ j, StronglyAdapted F (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (C D : ι → ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hHb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖H j t ω‖ ≤ (D j : ℝ))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB j) F (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (hYI : ∀ S, (fun ω => Y S ω - Y 0 ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB j) F (hBa j) (hind j) (H j) (hHa j) (hHc j) S ω)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, X s ω ^ 2 ∂P) ≤ (A : ℝ))
    (hYcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, Y s ω ^ 2 ∂P) ≤ (A : ℝ)) :
    ∃ V : ℝ≥0 → Ω → ℝ, Martingale V F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω)) ∧
      ∀ᵐ ω ∂P, ∀ T,
        V T ω = X T ω * Y T ω - X 0 ω * Y 0 ω -
          ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j, K j r.toNNReal ω * H j r.toNNReal ω := by
  exact exists_compensated_product_martingale_of_horizon_memLp
    B hB F hBa hind hcross hjoint X Y hXa hYa hXc hYc K H hKa hHa hKc hHc
    C D hKb hHb hXI hYI
    (horizonIntegrand_memLp_of_uniform_second_moment F X hXa hXc hX2 hXcap)
    (horizonIntegrand_memLp_of_uniform_second_moment F Y hYa hYc hY2 hYcap)

end
end InfiniteDyson
