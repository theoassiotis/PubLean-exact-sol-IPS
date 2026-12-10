import ScalarIntrinsicLawConsumer
import CanonicalLocalMartingaleConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical

/-! The actual nonarriving scalar construction satisfies the receiving
intrinsic SDE. This is a Brownian-to-intrinsic bridge; its converse is explicit. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
open scoped NNReal ENNReal Topology BigOperators Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {x : ℝ} {E : ScalarInteriorExhaustion I.carrier x}
  (S : ScalarInteriorFamily μ B hB F hBa hind C.a C.b E)
  (hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤)

/-- Actual scalar diffusion coefficient along the nonarriving path. -/
def scalarFamilyNoise (t : ℝ≥0) (ω : Ω) : ℝ := Real.sqrt (2*C.a (S.path t ω))

theorem scalarFamilyNoise_adapted : StronglyAdapted F (scalarFamilyNoise S) := by
  intro t
  exact (Real.continuous_sqrt.comp (continuous_const.mul (show Continuous C.a by
    unfold Coefficients.a
    fun_prop))).comp_stronglyMeasurable (S.path_adapted t)

include hInfinite in
theorem scalarFamilyNoise_continuous :
    ∀ᵐ ω ∂μ, Continuous (fun t => scalarFamilyNoise S t ω) := by
  filter_upwards [(nonarrivingFamilyProcess S hInfinite).continuous] with ω hc
  exact Real.continuous_sqrt.comp (continuous_const.mul ((show Continuous C.a by
    unfold Coefficients.a
    fun_prop).comp ((continuous_apply 0).comp hc)))

/-- The actual canonical Brownian integral furnishing the scalar martingale. -/
def scalarFamilyMartingalePart : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto hB F hBa hind (scalarFamilyNoise S)
    (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite)

set_option maxHeartbeats 1200000 in
                                                                     
                                                               
theorem scalarFamily_global_canonical_equation :
    ∀ᵐ ω ∂μ, ∀ t, S.path t ω = x + scalarFamilyMartingalePart S hInfinite t ω +
      ∫ r in (0:ℝ)..(t:ℝ), C.b (S.path r.toNNReal ω) := by
  have hCan (n : ℕ) := (S.prefix_data n).canonical_integral (S.noise_cap n) (S.noise_bound n)
  have hLoc (n : ℕ) := continuousLocalIto_prefix_locality hB F hBa hind
    (S.prefix_data n).noise (scalarFamilyNoise S)
    (S.prefix_data n).noise_adapted (scalarFamilyNoise_adapted S)
    (S.prefix_data n).noise_continuous (scalarFamilyNoise_continuous S hInfinite)
  filter_upwards [hInfinite,S.original_equation_prefix,S.path_prefix,
    ae_all_iff.mpr hCan,ae_all_iff.mpr hLoc,
    ae_all_iff.mpr (fun n => (S.prefix_data n).noise_prefix)] with ω hInf hEq hp hCan hLoc hNoise t
  obtain ⟨n,hn⟩ := (S.clock_lt_lifetime_coverage ω t).mp (hInf ▸ WithTop.coe_lt_top t)
  have hN : ∀ s ≤ t, (S.prefix_data n).noise s ω = scalarFamilyNoise S s ω := by
    intro s hs
    rw [hNoise n s (hs.trans hn.le),← hp n s (hs.trans hn.le)]
    rfl
  have he := hEq n t hn.le
  rw [hCan n t,hLoc n t hN t le_rfl] at he
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  change S.path t ω = x + continuousLocalIto hB F hBa hind (scalarFamilyNoise S)
    (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite) t ω + _
  linarith only [he]

set_option maxHeartbeats 1200000 in
/-- A genuine nonarriving scalar Brownian solution meets the intrinsic dynamics, including its variance `2a` product-bracket martingale. -/

theorem isScalarDiffusion_of_nonarrivingFamily
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hpos : ∀ z ∈ I.carrier, 0 ≤ C.a z) :
    IsScalarDiffusion I C x (nonarrivingFamilyProcess S hInfinite) := by
  classical
  have hIn : ∀ᵐ ω ∂μ, ∀ t, S.path t ω ∈ I.carrier := by
    filter_upwards [hInfinite,S.path_mem_before_lifetime] with ω hInf h t
    exact h t (hInf ▸ WithTop.coe_lt_top t)
  refine ⟨⟨fun _ => scalarFamilyMartingalePart S hInfinite,?_,?_,?_⟩,?_⟩
  · intro i
    exact ⟨(continuousLocalIto_spec hB F hBa hind (scalarFamilyNoise S)
      (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite)).1,
      isLocalMartingale_continuousLocalIto hB F hBa hind hNull (scalarFamilyNoise S)
        (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite)⟩
  · filter_upwards [Eventually.of_forall S.path_initial,scalarFamily_global_canonical_equation S hInfinite,
      (nonarrivingFamilyProcess S hInfinite).continuous,
      continuousLocalIto_zero_time hB F hBa hind (scalarFamilyNoise S)
        (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite),
      (continuousLocalIto_spec hB F hBa hind (scalarFamilyNoise S)
        (scalarFamilyNoise_adapted S) (scalarFamilyNoise_continuous S hInfinite)).2.1] with ω h0 hEq hc hZero hCont i
    refine ⟨hZero,hCont,fun t => ⟨?_,?_⟩⟩
    · have hb : Continuous C.b := by unfold Coefficients.b; fun_prop
      exact (hb.comp (((continuous_apply 0).comp hc).comp continuous_real_toNNReal)).intervalIntegrable 0 t
    · change S.path t ω = S.path 0 ω + scalarFamilyMartingalePart S hInfinite t ω + _ + 0
      rw [h0,add_zero]
      exact hEq t
  · intro i j
    have hProd := isLocalMartingale_canonical_product_compensation (fun _ : Unit => B)
      (fun _ => hB) F (fun _ => hBa) (fun _ => hind)
      (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
      (fun i j hij => False.elim (hij (Subsingleton.elim i j))) hNull
      (fun _ => scalarFamilyNoise S) (fun _ => scalarFamilyNoise S)
      (fun _ => scalarFamilyNoise_adapted S) (fun _ => scalarFamilyNoise_adapted S)
      (fun _ => scalarFamilyNoise_continuous S hInfinite) (fun _ => scalarFamilyNoise_continuous S hInfinite)
    simp only [Fintype.sum_unique] at hProd
    apply hProd.congr_indistinguishable hNull
    filter_upwards [hIn] with ω hInt t
    rw [Fin.eq_zero i,Fin.eq_zero j]
    simp only [ite_true]
    congr 1
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    change Real.sqrt (2*C.a (S.path r.toNNReal ω)) * Real.sqrt (2*C.a (S.path r.toNNReal ω)) = 2*C.a (S.path r.toNNReal ω)
    simpa only [← sq] using Real.sq_sqrt (mul_nonneg (by norm_num) (hpos _ (hInt _)))
  · filter_upwards [Eventually.of_forall S.path_initial,hIn] with ω h0 hInt
    exact ⟨h0,hInt⟩

#print axioms scalarFamily_global_canonical_equation
#print axioms isScalarDiffusion_of_nonarrivingFamily

end ExactSolIPS
