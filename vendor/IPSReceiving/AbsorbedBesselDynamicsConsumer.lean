import AbsorbedBesselPositionConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStopping
import MatrixBougerol.DeterministicExponentialIto

/-! Glue the actual compact Brownian solutions through absorption at zero. -/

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
  {δ x : ℝ} {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
  (S : ScalarInteriorFamily μ B hB F hBa hind (bessel δ).a (bessel δ).b E)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)

include hNull in
private theorem besselAbsorbedPosition_spec_of_null :
    ∀ᵐ ω ∂μ, Continuous (fun t => besselAbsorbedPosition S t ω) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
        besselAbsorbedPosition S t ω = S.path t ω ∧ 0 < besselAbsorbedPosition S t ω) ∧
      (∀ t : ℝ≥0, S.lifetime ω ≤ (t : WithTop ℝ≥0) → besselAbsorbedPosition S t ω = 0) :=
  besselAbsorbedPosition_spec_ae S (fun A _ hA => hNull A hA)

/-- Continuous diffusion coefficient with its absorbing boundary value. -/
def besselAbsorbedNoise (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (2 * (bessel δ).a (besselAbsorbedPosition S t ω))

private theorem besselAbsorbedNoise_adapted : StronglyAdapted F (besselAbsorbedNoise S) := by
  intro t
  exact (Real.continuous_sqrt.comp (continuous_const.mul (show Continuous (bessel δ).a by
    unfold Coefficients.a
    fun_prop))).comp_stronglyMeasurable (besselAbsorbedPosition_stronglyAdapted S t)

include hNull in
private theorem besselAbsorbedNoise_continuous :
    ∀ᵐ ω ∂μ, Continuous (fun t => besselAbsorbedNoise S t ω) := by
  filter_upwards [besselAbsorbedPosition_spec_of_null S hNull] with ω hω
  exact Real.continuous_sqrt.comp (continuous_const.mul ((show Continuous (bessel δ).a by
    unfold Coefficients.a
    fun_prop).comp hω.1))

/-- Canonical Itô integral of the diffusion coefficient of the absorbed path. -/
def besselAbsorbedMartingale : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto hB F hBa hind (besselAbsorbedNoise S)
    (besselAbsorbedNoise_adapted S) (besselAbsorbedNoise_continuous S hNull)

set_option maxHeartbeats 1200000 in
theorem besselAbsorbed_equation_before_lifetime :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      besselAbsorbedPosition S t ω = x + besselAbsorbedMartingale S hNull t ω + δ * (t : ℝ) := by
  have hCan (n : ℕ) := (S.prefix_data n).canonical_integral (S.noise_cap n) (S.noise_bound n)
  have hLoc (n : ℕ) := continuousLocalIto_prefix_locality hB F hBa hind
    (S.prefix_data n).noise (besselAbsorbedNoise S)
    (S.prefix_data n).noise_adapted (besselAbsorbedNoise_adapted S)
    (S.prefix_data n).noise_continuous (besselAbsorbedNoise_continuous S hNull)
  filter_upwards [besselAbsorbedPosition_spec_of_null S hNull, S.original_equation_prefix,
    S.path_prefix, ae_all_iff.mpr hCan, ae_all_iff.mpr hLoc,
    ae_all_iff.mpr (fun n => (S.prefix_data n).noise_prefix)] with ω hSpec hEq hp hCan hLoc hNoise t ht
  obtain ⟨n, hn⟩ := (S.clock_lt_lifetime_coverage ω t).mp ht
  have hN : ∀ s ≤ t, (S.prefix_data n).noise s ω = besselAbsorbedNoise S s ω := by
    intro s hs
    rw [hNoise n s (hs.trans hn.le), ← hp n s (hs.trans hn.le),
      besselAbsorbedNoise, (hSpec.2.1 s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)).1]
  have he := hEq n t hn.le
  rw [hCan n t, hLoc n t hN t le_rfl] at he
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), (bessel δ).b (S.path r.toNNReal ω)) =
      δ * (t : ℝ) := by
    simp [Coefficients.b, bessel, mul_comm]
  rw [hDrift] at he
  rw [(hSpec.2.1 t ht).1, besselAbsorbedMartingale]
  linarith only [he]

/-- Capping the interior lifetime gives genuine finite stopping times. -/
private def besselCappedLifetime (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (S.lifetime ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0

private theorem besselCappedLifetime_coe (n : ℕ) (ω : Ω) :
    (besselCappedLifetime S n ω : WithTop ℝ≥0) = min (S.lifetime ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
  have hne : min (S.lifetime ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  change ((WithTop.untopD 0 (min (S.lifetime ω) ((n : ℝ≥0) : WithTop ℝ≥0)) : ℝ≥0) : WithTop ℝ≥0) = _
  rw [← hr, WithTop.untopD_coe]

private theorem besselCappedLifetime_stopping (n : ℕ) :
    IsStoppingTime F (fun ω => (besselCappedLifetime S n ω : WithTop ℝ≥0)) := by
  simpa only [besselCappedLifetime_coe] using
    S.lifetime_isStoppingTime.min (isStoppingTime_const F (n : ℝ≥0))

set_option maxHeartbeats 1500000 in
/-- The Brownian integral has no increments after the genuine endpoint:
restart at a capped lifetime and apply locality with the zero integrand. -/
theorem besselAbsorbedMartingale_freeze :
    ∀ᵐ ω ∂μ, ∀ L : ℝ≥0, S.lifetime ω = (L : WithTop ℝ≥0) →
      ∀ t : ℝ≥0, L ≤ t →
        besselAbsorbedMartingale S hNull t ω = besselAbsorbedMartingale S hNull L ω := by
  let K := besselAbsorbedNoise S
  let hKa := besselAbsorbedNoise_adapted S
  let hKc := besselAbsorbedNoise_continuous S hNull
  have hAt (n : ℕ) := continuousLocalIto_stoppingShift hB hBa hind hNull K hKa hKc
    (besselCappedLifetime_stopping S n)
  have hAfter (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∀ s ≤ t, K (besselCappedLifetime S n ω + s) ω = 0) →
      stoppedShiftLocalIto hB hBa hind hNull K hKa hKc
        (besselCappedLifetime_stopping S n) t ω = 0 := by
    let r := besselCappedLifetime S n
    let hr := besselCappedLifetime_stopping S n
    let hBr := brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr
    let Fr := stoppedShiftFiltration F r hr
    let hBra := brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr
    let hindr := fun s t hst =>
      brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr (s := s) (t := t) hst
    let Z : ℝ≥0 → Ω → ℝ := fun _ _ => 0
    have hZa : StronglyAdapted Fr Z := fun _ => stronglyMeasurable_const
    have hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω) :=
      Eventually.of_forall fun _ => continuous_const
    have hLoc := continuousLocalIto_prefix_locality hBr Fr hBra hindr
      (stoppedShiftIntegrand K r) Z
      (stoppedShiftIntegrand_adapted K hKa hKc hNull hr) hZa
      (stoppedShiftIntegrand_continuous K hKc r) hZc
    have hZero := MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      hBr Fr hBra hindr Z hZa hZc (fun _ _ => rfl)
    filter_upwards [hLoc, hZero] with ω hLoc hZero t ht
    exact (hLoc t ht t le_rfl).trans (hZero t)
  filter_upwards [ae_all_iff.mpr hAt, ae_all_iff.mpr hAfter,
    besselAbsorbedPosition_spec_of_null S hNull] with ω hAt hAfter hPos L hL t ht
  obtain ⟨n, hn⟩ := exists_nat_ge L
  have hCap : besselCappedLifetime S n ω = L := by
    apply WithTop.coe_injective
    rw [besselCappedLifetime_coe, hL, min_eq_left (WithTop.coe_le_coe.mpr hn)]
  have hNoise (s : ℝ≥0) (_ : s ≤ t - L) : K (besselCappedLifetime S n ω + s) ω = 0 := by
    rw [hCap]
    have hp := hPos.2.2 (L+s) (by rw [hL]; exact WithTop.coe_le_coe.mpr le_self_add)
    simp [K, besselAbsorbedNoise, hp, Coefficients.a, bessel]
  have he := (hAt n (t-L)).trans (hAfter n (t-L) hNoise)
  rw [hCap, add_tsub_cancel_of_le ht] at he
  exact sub_eq_zero.mp he

private def besselAbsorbedDrift (ω : Ω) (u : ℝ) : ℝ :=
  if 0 < besselAbsorbedPosition S u.toNNReal ω then δ else 0

private theorem besselAbsorbedDrift_intervalIntegrable (ω : Ω)
    (hCont : Continuous fun t => besselAbsorbedPosition S t ω) (u v : ℝ) :
    IntervalIntegrable (besselAbsorbedDrift S ω) volume u v := by
  have hMeas : Measurable (besselAbsorbedDrift S ω) :=
    Measurable.ite (measurableSet_lt measurable_const
      (hCont.comp continuous_real_toNNReal).measurable) measurable_const measurable_const
  apply (intervalIntegrable_const (c := δ)).mono_fun hMeas.aestronglyMeasurable
  exact Eventually.of_forall fun r => by
    change ‖if 0 < besselAbsorbedPosition S r.toNNReal ω then δ else 0‖ ≤ ‖δ‖
    by_cases hr : 0 < besselAbsorbedPosition S r.toNNReal ω <;> simp [hr]

set_option maxHeartbeats 1500000 in
/-- The stopped Brownian equation uses the original drift until zero and
zero thereafter, on one event simultaneously for all times. -/
theorem besselAbsorbed_equation :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      besselAbsorbedPosition S t ω = x + besselAbsorbedMartingale S hNull t ω +
        ∫ r in (0 : ℝ)..(t : ℝ), besselAbsorbedDrift S ω r := by
  have hMc := (continuousLocalIto_spec hB F hBa hind (besselAbsorbedNoise S)
    (besselAbsorbedNoise_adapted S) (besselAbsorbedNoise_continuous S hNull)).2.1
  filter_upwards [besselAbsorbedPosition_spec_of_null S hNull,
    besselAbsorbed_equation_before_lifetime S hNull, besselAbsorbedMartingale_freeze S hNull,
    hMc] with ω hPos hBefore hFreeze hCont
  let g := besselAbsorbedDrift S ω
  let D := fun t : ℝ≥0 => ∫ r in (0 : ℝ)..(t : ℝ), g r
  have hInt := besselAbsorbedDrift_intervalIntegrable S ω hPos.1
  have hD : Continuous D :=
    (intervalIntegral.continuous_primitive hInt 0).comp NNReal.continuous_coe
  have hPre (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < S.lifetime ω) :
      besselAbsorbedPosition S t ω = x + besselAbsorbedMartingale S hNull t ω + D t := by
    rw [hBefore t ht]
    congr 1
    change δ * (t : ℝ) = ∫ r in (0 : ℝ)..(t : ℝ), g r
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have he : (∫ r in Ioc (0 : ℝ) (t : ℝ), g r) =
        ∫ _ in Ioc (0 : ℝ) (t : ℝ), δ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      exact ite_eq_left (hPos.2.1 r.toNNReal ((WithTop.coe_le_coe.mpr hrt).trans_lt ht)).2
    rw [he]
    simp [mul_comm]
  intro t
  change besselAbsorbedPosition S t ω = x + besselAbsorbedMartingale S hNull t ω + D t
  by_cases ht : (t : WithTop ℝ≥0) < S.lifetime ω
  · exact hPre t ht
  have hAtMost : S.lifetime ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
  obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hAtMost)
  have hLt : L ≤ t := WithTop.coe_le_coe.mp (hL.trans_le hAtMost)
  have hLpos : 0 < L := WithTop.coe_lt_coe.mp (by
    simpa only [← hL, WithTop.coe_zero] using S.lifetime_pos ω)
  let A := {s : ℝ≥0 | besselAbsorbedPosition S s ω =
    x + besselAbsorbedMartingale S hNull s ω + D s}
  have hA : IsClosed A := isClosed_eq hPos.1
    ((continuous_const.add (show Continuous (fun s => besselAbsorbedMartingale S hNull s ω) from hCont)).add hD)
  have hSub : Iio L ⊆ A := fun s hs => hPre s (hL ▸ WithTop.coe_lt_coe.mpr hs)
  have hAt : L ∈ A := by
    apply closure_minimal hSub hA
    rw [closure_Iio' ⟨(0 : ℝ≥0), hLpos⟩]
    exact mem_Iic.mpr (le_refl L)
  have hTail : D t = D L := by
    have hZero : (∫ r in (L : ℝ)..(t : ℝ), g r) = 0 := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hLt)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hrL : L ≤ r.toNNReal := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.1.le
      have hAbs := hPos.2.2 r.toNNReal (hL.symm.trans_le (WithTop.coe_le_coe.mpr hrL))
      simp [g, besselAbsorbedDrift, hAbs]
    have hSum := intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 L) (hInt L t)
    rwa [hZero, add_zero, eq_comm] at hSum
  rw [hPos.2.2 t hAtMost, hFreeze L hL.symm t hLt, hTail]
  change besselAbsorbedPosition S L ω = _ at hAt
  rwa [hPos.2.2 L hL.symm.le] at hAt

/-- The actual continuous absorbed BESQ coordinate on the given Brownian basis. -/
def besselAbsorbedProcess : Process Ω 1 where
  law := μ
  probabilityLaw := inferInstance
  filtration := F
  path := fun t ω _ => besselAbsorbedPosition S t ω
  adapted := by
    intro t
    apply Measurable.stronglyMeasurable
    apply @Measurable.of_eval Ω (Fin 1) (fun _ => ℝ) (F t) (fun _ => inferInstance)
    intro i
    exact (besselAbsorbedPosition_stronglyAdapted S t).measurable
  continuous := by
    filter_upwards [besselAbsorbedPosition_spec_of_null S hNull] with ω hPos
    exact continuous_pi fun _ => hPos.1

set_option maxHeartbeats 1500000 in
/-- The exact intrinsic stopped drift and variance rate of the absorbed BESQ
process, through the first zero and at all later times. -/
theorem besselAbsorbedProcess_hasDynamics :
    HasDynamics (besselAbsorbedProcess S hNull) (bessel δ).a
      (fun i y => if 0 < y i then δ else 0) (fun _ _ _ => 0) := by
  classical
  let K := besselAbsorbedNoise S
  let hKa := besselAbsorbedNoise_adapted S
  let hKc := besselAbsorbedNoise_continuous S hNull
  have hSpec := continuousLocalIto_spec hB F hBa hind K hKa hKc
  refine ⟨fun _ => besselAbsorbedMartingale S hNull, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hSpec.1, isLocalMartingale_continuousLocalIto hB F hBa hind hNull K hKa hKc⟩
  · filter_upwards [besselAbsorbed_equation S hNull,
      besselAbsorbedPosition_spec_of_null S hNull,
      continuousLocalIto_zero_time hB F hBa hind K hKa hKc, hSpec.2.1] with ω hEq hPos hZero hM i
    refine ⟨hZero, hM, fun t => ⟨besselAbsorbedDrift_intervalIntegrable S ω hPos.1 0 t, ?_⟩⟩
    change besselAbsorbedPosition S t ω =
      besselAbsorbedPosition S 0 ω + besselAbsorbedMartingale S hNull t ω +
        (∫ r in (0 : ℝ)..(t : ℝ), besselAbsorbedDrift S ω r) + 0
    rw [besselAbsorbedPosition_zero, add_zero]
    exact hEq t
  · intro i j
    have hProd := isLocalMartingale_canonical_product_compensation (fun _ : Unit => B)
      (fun _ => hB) F (fun _ => hBa) (fun _ => hind)
      (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
      (fun i j hij => False.elim (hij (Subsingleton.elim i j))) hNull
      (fun _ => K) (fun _ => K) (fun _ => hKa) (fun _ => hKa) (fun _ => hKc) (fun _ => hKc)
    simp only [Fintype.sum_unique] at hProd
    apply hProd.congr_indistinguishable hNull
    filter_upwards [besselAbsorbedPosition_spec_of_null S hNull] with ω hPos t
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [ite_true]
    congr 1
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    let z := besselAbsorbedPosition S r.toNNReal ω
    have hz : 0 ≤ z := by
      by_cases ht : (r.toNNReal : WithTop ℝ≥0) < S.lifetime ω
      · exact (hPos.2.1 _ ht).2.le
      · exact le_of_eq (hPos.2.2 _ (le_of_not_gt ht)).symm
    change Real.sqrt (2*(bessel δ).a z) * Real.sqrt (2*(bessel δ).a z) = 2*(bessel δ).a z
    have ha : 0 ≤ (bessel δ).a z := by simp [Coefficients.a, bessel, hz]
    simpa only [← sq] using Real.sq_sqrt (mul_nonneg (by norm_num) ha)

#print axioms besselAbsorbed_equation_before_lifetime
#print axioms besselAbsorbedMartingale_freeze
#print axioms besselAbsorbed_equation
#print axioms besselAbsorbedProcess_hasDynamics

end ExactSolIPS
