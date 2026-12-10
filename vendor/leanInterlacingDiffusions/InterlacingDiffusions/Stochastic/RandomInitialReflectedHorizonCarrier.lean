module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedHorizonEquation

/-! The finite-horizon reflected carrier yields an SDER whose integrand
is read from the observed path, independently of the covering chart. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Fintype κ] [LT κ] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ)} {T : ℝ≥0}
  (H : ReflectedCouplingHorizon P hB ℱ hBa hind a b w Z T)

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "X" => (fun t ω i => (Z t ω).1 i)
local notation "L" => H.lowerPush
local notation "U" => H.upperPush

/-- Literal scalar integrand read from the finite observed X path. -/
def observedNoise (I : Set ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  interiorCoefficient I σ (X (min t T) ω i)

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
theorem observedNoise_adapted (hZ : StronglyAdapted ℱ Z) (i : ι) :
    StronglyAdapted ℱ (observedNoise (Z := Z) (T := T) (a := a) I i) := by
  intro t
  have hσ : ContinuousOn σ I := (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  have hX := (hZ (min t T)).mono (ℱ.mono (min_le_left _ _))
  exact ((measurable_interiorCoefficient R.isOpen.measurableSet hσ).comp
    (((measurable_pi_apply i).comp measurable_fst).comp hX.measurable)).stronglyMeasurable

include R in
theorem observedNoise_continuous (i : ι)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω i) (Iic T))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω i ∈ I) :
    ∀ᵐ ω ∂P, Continuous (fun t => observedNoise (Z := Z) (T := T) (a := a) I i t ω) := by
  have hσ : ContinuousOn σ I := (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  filter_upwards [hXc,hXI] with ω hc hI
  exact ((continuousOn_interiorCoefficient hσ).comp hc hI).comp_continuous
    (continuous_id.min continuous_const) (fun _ => min_le_right _ _)

variable (hZ : StronglyAdapted ℱ Z)

local notation "K" => observedNoise (Z := Z) (T := T) (a := a) I

/-- After a chart has covered the observation horizon, the original
equation holds with the single X-observed diffusion coefficient. -/
theorem observed_equation (i : ι)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω i) (Iic T))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω i ∈ I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, K i t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient I b (X r.toNNReal ω i)) -
      (L t ω i - U t ω i) =
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i)
          (observedNoise_adapted (Z := Z) (T := T) R hZ i)
          (observedNoise_continuous (Z := Z) (T := T) R i hXc hXI) t ω := by
  have hK : ∀ᵐ ω ∂P, ∀ t ≤ T, K i t ω = σ (X t ω i) :=
    hXI.mono fun ω h t ht => by
      simpa only [observedNoise,min_eq_left ht] using interiorCoefficient_eq_of_mem σ (h t ht)
  have hNoise (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ min T (H.cutoff j ω),
      (H.equation j i).noise t ω = K i t ω := by
    filter_upwards [H.physical_equation i,hK] with ω he hk t ht
    exact (he j t (ht.trans (min_le_right _ _))).1.trans (hk t (ht.trans (min_le_left _ _))).symm
  have hIto (j : ℕ) := continuousLocalIto_congr_on_prefix
    (hB := hB i) (hBa := hBa i) (hind := hind i) (H.equation j i).noise (K i)
    (H.equation j i).noise_adapted (observedNoise_adapted (Z := Z) (T := T) R hZ i)
    (H.equation j i).noise_continuous (observedNoise_continuous (Z := Z) (T := T) R i hXc hXI)
    (fun ω => min T (H.cutoff j ω)) (hNoise j)
  filter_upwards [ae_all_iff.mpr hIto,H.physical_equation i,H.covers,hK,hXI]
    with ω hi he hCover hk hI t ht
  obtain ⟨j,hj,_⟩ := hCover
  have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient I b (X r.toNNReal ω i)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact interiorCoefficient_eq_of_mem b
      (hI r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
  exact ⟨hk t ht,by
    rw [hd]
    exact (he j t (hj t ht)).2.trans (hi j t (le_min ht (hj t ht)))⟩

end InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon
