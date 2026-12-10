import RepulsiveCoordinateItoConsumer
import RepulsiveLampertiPathConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesIto

/-! The original Brownian equation (25) and its unit-noise Lamperti
coordinate equation, through the canonical stochastic integral. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open scoped NNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- The Brownian coefficient in (25). -/
def repulsiveNoise {N : ℕ} (C : Coefficients) (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  Real.sqrt (2*C.a (z i))

private theorem repulsiveNoise_continuous {N : ℕ} (C : Coefficients) (i : Fin N) :
    Continuous (repulsiveNoise C i) := by
  unfold repulsiveNoise Coefficients.a
  fun_prop

private theorem lampertiInverse_repulsiveDrift {N : ℕ} {I : Set ℝ} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I) {c : ℝ} (hc : c ∈ I)
    (i : Fin N) (x : Fin N → ℝ) (hi : x i ∈ I) :
    let φ := scalarLampertiPrimitive C.a c
    let g := scalarLampertiInverse C.a I c
    repulsiveDrift C i x = deriv g (φ (x i)) * lampertiRepulsiveDrift C c i x +
      (1/2 : ℝ) * iteratedDeriv 2 g (φ (x i)) := by
  intro φ g
  let R' : ScalarDiffusionRegularOn C.a (fun _ => repulsiveDrift C i x) I :=
    ⟨R.isOpen,R.ordConnected,R.diffusion,R.positive,continuousOn_const⟩
  have h := R'.lampertiInverse_generator_image hc hi
  rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  simpa only [φ,g,lampertiRepulsiveDrift,scalarDiffusionGenerator,mul_comm] using h.symm

/-- Local integrability of the physical drift, even from a tied start,
passes to the transformed drift on the same path. -/
theorem intervalIntegrable_lampertiRepulsiveDrift_of_physical {N : ℕ} {I : Set ℝ} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I) {c : ℝ} (hc : c ∈ I) (i : Fin N)
    {X : ℝ≥0 → Fin N → ℝ} (hX : Continuous X) (hInside : ∀ t, X t i ∈ I)
    {s t : ℝ} (h : IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal)) volume s t) :
    IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (X r.toNNReal)) volume s t := by
  let φ := scalarLampertiPrimitive C.a c
  let y (r : ℝ) := X r.toNNReal i
  have hy : Continuous y := (continuous_apply i).comp (hX.comp continuous_real_toNNReal)
  have hm : ∀ r, y r ∈ I := fun r => hInside r.toNNReal
  have hφ := R.lampertiPrimitive_contDiffOn hc
  have h₁ : Continuous (fun r => deriv φ (y r)) :=
    (hφ.continuousOn_deriv_of_isOpen R.isOpen (by norm_num)).comp_continuous hy hm
  have h₂ : Continuous (fun r => deriv (deriv φ) (y r)) :=
    ((hφ.deriv_of_isOpen R.isOpen (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
      R.isOpen le_rfl).comp_continuous hy hm
  exact (((R.diffusion.continuousOn.comp_continuous hy hm).mul h₂).intervalIntegrable s t).add
    (h.continuousOn_mul h₁.continuousOn)

/-- The inverse Lamperti map also preserves local drift integrability. -/
theorem intervalIntegrable_repulsiveDrift_of_lamperti {N : ℕ} {I : Set ℝ} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I) {c : ℝ} (hc : c ∈ I) (i : Fin N)
    {X : ℝ≥0 → Fin N → ℝ} (hX : Continuous X) (hInside : ∀ t, X t i ∈ I)
    {s t : ℝ} (h : IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (X r.toNNReal)) volume s t) :
    IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal)) volume s t := by
  let φ := scalarLampertiPrimitive C.a c
  let g := scalarLampertiInverse C.a I c
  let y (r : ℝ) := φ (X r.toNNReal i)
  have hy : Continuous y := (R.lampertiPrimitive_contDiffOn hc).continuousOn.comp_continuous
    ((continuous_apply i).comp (hX.comp continuous_real_toNNReal)) (fun r => hInside r.toNNReal)
  have hm : ∀ r, y r ∈ φ '' I := fun r => mem_image_of_mem _ (hInside r.toNNReal)
  have hOpen := R.lampertiImage_isOpen hc
  have hg := R.lampertiInverse_contDiffOn hc
  have h₁ : Continuous (fun r => deriv g (y r)) :=
    (hg.continuousOn_deriv_of_isOpen hOpen (by norm_num)).comp_continuous hy hm
  have h₂ : Continuous (fun r => iteratedDeriv 2 g (y r)) := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact ((hg.deriv_of_isOpen hOpen (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
      hOpen le_rfl).comp_continuous hy hm
  have he : (fun r : ℝ => repulsiveDrift C i (X r.toNNReal)) =
      fun r => deriv g (y r) * lampertiRepulsiveDrift C c i (X r.toNNReal) +
        (1/2 : ℝ) * iteratedDeriv 2 g (y r) :=
    funext fun r => lampertiInverse_repulsiveDrift R hc i (X r.toNNReal) (hInside r.toNNReal)
  rw [he]
  exact (h.continuousOn_mul h₁.continuousOn).add ((continuous_const.mul h₂).intervalIntegrable _ _)

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (F : Filtration ℝ≥0 mΩ) (hWa : StronglyAdapted F W)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω-W s ω) inferInstance) (F s) μ)
    {N : ℕ} {I : Set ℝ} {C : Coefficients} (R : ScalarDiffusionRegularOn C.a C.b I)
    {c : ℝ} (hc : c ∈ I) (i : Fin N) {X : ℝ≥0 → Ω → Fin N → ℝ}
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (X · ω))
    (hIn : ∀ᵐ ω ∂μ, ∀ t, X t ω i ∈ I)

local notation "σ" => fun t ω => repulsiveNoise C i (X t ω)
local notation "b" => fun t ω => repulsiveDrift C i (X t ω)
local notation "β" => fun t ω => lampertiRepulsiveDrift C c i (X t ω)
local notation "φ" => scalarLampertiPrimitive C.a c
local notation "unitNoise" => (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))

private theorem unitNoise_adapted : StronglyAdapted F (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) :=
  fun _ => stronglyMeasurable_const
omit [IsProbabilityMeasure μ] in
private theorem unitNoise_continuous : ∀ᵐ _ω ∂μ, Continuous (fun _ : ℝ≥0 => (1 : ℝ)) :=
  Eventually.of_forall fun _ => continuous_const

include hXa in
theorem repulsiveNoise_stronglyAdapted : StronglyAdapted F σ :=
  fun t => (repulsiveNoise_continuous C i).comp_stronglyMeasurable (hXa t)

include hXc in
omit [IsProbabilityMeasure μ] in
theorem repulsiveNoise_continuous_ae : ∀ᵐ ω ∂μ, Continuous (fun t => repulsiveNoise C i (X t ω)) :=
  hXc.mono fun _ h => (repulsiveNoise_continuous C i).comp h

include R hc hXa hXc hIn in
/-- Apply the Lamperti test to an arbitrary supplied Brownian realization
of (25), using the same Brownian driver. -/
theorem lampertiRepulsiveEquation_of_canonicalSDE
    (hβ : ∀ᵐ ω ∂μ, ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal ω)) volume s t)
    (hEq : ∀ t, (fun ω => X t ω i-X 0 ω i - ∫ r in Ioc (0 : ℝ) (t : ℝ), repulsiveDrift C i (X r.toNNReal ω)) =ᵐ[μ]
      continuousLocalIto hW F hWa hind σ (repulsiveNoise_stronglyAdapted F i hXa) (repulsiveNoise_continuous_ae i hXc) t) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ (X t ω i)-φ (X 0 ω i) = W t ω-W 0 ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (X r.toNNReal ω) := by
  let Y (t : ℝ≥0) (ω : Ω) := X t ω i
  have hYa : StronglyAdapted F Y := fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω) := hXc.mono fun _ h => (continuous_apply i).comp h
  have hK : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, unitNoise t ω = deriv φ (Y t ω) * repulsiveNoise C i (X t ω) := by
    filter_upwards [hIn] with ω hw t
    exact (R.lampertiPrimitive_normalizes_noise hc (hw t)).symm
  have hDrift : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, lampertiRepulsiveDrift C c i (X t ω) =
      deriv φ (Y t ω) * repulsiveDrift C i (X t ω) +
        (1/2 : ℝ)*iteratedDeriv 2 φ (Y t ω) * (repulsiveNoise C i (X t ω))^2 := by
    filter_upwards [hIn] with ω hw t
    rw [repulsiveNoise,Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ (hw t)).le)]
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    unfold lampertiRepulsiveDrift
    change C.a (Y t ω)*deriv (deriv φ) (Y t ω) + _ = _
    ring
  have h := canonical_ito_C2On_of_interior hW F hWa hind hYa hYc hβ
    (repulsiveNoise_stronglyAdapted F i hXa) (repulsiveNoise_continuous_ae i hXc) hEq R.isOpen
    R.ordConnected hc φ (R.lampertiPrimitive_contDiffOn hc) hIn
    (unitNoise_adapted F) unitNoise_continuous hK hDrift
  let J := continuousLocalIto hW F hWa hind unitNoise (unitNoise_adapted F) unitNoise_continuous
  have hJc := (continuousLocalIto_spec hW F hWa hind unitNoise
    (unitNoise_adapted F) unitNoise_continuous).2.1
  have hJ := continuous_process_indistinguishable J (fun t ω => W t ω-W 0 ω) hJc
    (hW.cont.mono fun _ h => h.sub continuous_const)
    (fun t => continuousLocalIto_one_eq_increment hW hWa hind t)
  filter_upwards [h,hJ] with ω hω hJω t
  have h := hω t
  change φ (X t ω i)-φ (X 0 ω i) = J t ω + _ at h
  rwa [hJω t] at h

include R hc hXa hXc hIn in
/-- Recover the original Brownian equation (25) from the weak or strong
unit-noise solution. Local Lebesgue drift integrability includes time zero. -/
theorem canonicalSDE_of_lampertiRepulsiveEquation
    (hβ : ∀ᵐ ω ∂μ, ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (X r.toNNReal ω)) volume s t)
    (hEq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ (X t ω i)-φ (X 0 ω i) = W t ω-W 0 ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (X r.toNNReal ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, X t ω i-X 0 ω i =
      continuousLocalIto hW F hWa hind σ (repulsiveNoise_stronglyAdapted F i hXa) (repulsiveNoise_continuous_ae i hXc) t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), repulsiveDrift C i (X r.toNNReal ω) := by
  have hφC := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  obtain ⟨ψ,hψ,he⟩ := (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).exists_measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hφC).measurable (fun _ => ⟨0⟩)
  have hψe (z : ℝ) (hz : z ∈ I) : ψ z = φ z := congrFun he (⟨z,hz⟩ : I)
  let Y (t : ℝ≥0) (ω : Ω) := ψ (X t ω i)
  let g := scalarLampertiInverse C.a I c
  let J := φ '' I
  have hYa : StronglyAdapted F Y := fun t =>
    (hψ.comp ((continuous_apply i).comp_stronglyMeasurable (hXa t)).measurable).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω) := by
    filter_upwards [hIn,hXc] with ω hu hC
    have hr := hφC.comp_continuous ((continuous_apply i).comp hC) hu
    exact hr.congr (fun t => (hψe _ (hu t)).symm)
  have hYin : ∀ᵐ ω ∂μ, ∀ t, Y t ω ∈ J := hIn.mono fun ω hh t =>
    ⟨X t ω i,hh t,(hψe _ (hh t)).symm⟩
  have hWo (t : ℝ≥0) : (fun ω => Y t ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ),
      lampertiRepulsiveDrift C c i (X r.toNNReal ω)) =ᵐ[μ]
      continuousLocalIto hW F hWa hind unitNoise (unitNoise_adapted F) unitNoise_continuous t := by
    filter_upwards [hEq,hIn,continuousLocalIto_one_eq_increment hW hWa hind t] with ω hPath hInside hWω
    dsimp only [Y]
    rw [hψe _ (hInside t),hψe _ (hInside 0),hWω]
    linarith only [hPath t]
  have hJ : OrdConnected J := isPreconnected_iff_ordConnected.mp (R.ordConnected.convex.isPreconnected.image φ hφC)
  have hL : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, repulsiveNoise C i (X t ω) = deriv g (Y t ω) * unitNoise t ω := by
    filter_upwards [hIn] with ω hh t
    dsimp only [Y]
    rw [hψe _ (hh t),mul_one]
    exact (R.hasDerivAt_lampertiInverse_image hc (hh t)).deriv.symm
  have hD : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, repulsiveDrift C i (X t ω) =
      deriv g (Y t ω) * lampertiRepulsiveDrift C c i (X t ω) +
        (1/2 : ℝ)*iteratedDeriv 2 g (Y t ω) * (unitNoise t ω)^2 := by
    filter_upwards [hIn] with ω hh t
    dsimp only [Y]
    rw [hψe _ (hh t),one_pow,mul_one]
    exact lampertiInverse_repulsiveDrift R hc i (X t ω) (hh t)
  have h := canonical_ito_C2On_of_interior hW F hWa hind hYa hYc hβ
    (unitNoise_adapted F) unitNoise_continuous hWo (R.lampertiImage_isOpen hc) hJ
    (mem_image_of_mem _ hc) g (R.lampertiInverse_contDiffOn hc) hYin
    (repulsiveNoise_stronglyAdapted F i hXa) (repulsiveNoise_continuous_ae i hXc) hL hD
  filter_upwards [h,hIn] with ω hω hInside t
  have heq (v : ℝ≥0) : g (Y v ω) = X v ω i := by
    dsimp only [Y]
    rw [hψe _ (hInside v)]
    exact R.lampertiInverse_lamperti hc (hInside v)
  simpa only [heq] using hω t

end Brownian

#print axioms lampertiRepulsiveEquation_of_canonicalSDE
#print axioms canonicalSDE_of_lampertiRepulsiveEquation
#print axioms intervalIntegrable_lampertiRepulsiveDrift_of_physical
#print axioms intervalIntegrable_repulsiveDrift_of_lamperti

end ExactSolIPS
