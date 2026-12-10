import VandermondeZeroDynamicsPrimitiveConsumer
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

private theorem martingale_setIntegral_weighted_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) {s t : ℝ≥0} (hst : s ≤ t)
    {W : Ω → ℝ} (hW : StronglyMeasurable[F s] W) (B : ℝ)
    (hB : ∀ ω, ‖W ω‖ ≤ B) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, W ω * M t ω ∂μ) = ∫ ω in A, W ω * M s ω ∂μ := by
  have hBound : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ B := Eventually.of_forall hB
  have hI := (hM.integrable t).bdd_mul (hW.mono (F.le s)).aestronglyMeasurable hBound
  have hPull := condExp_stronglyMeasurable_mul_of_bound (F.le s) hW (hM.integrable t) B hBound
  have hEq : condExp (F s) μ (fun ω => W ω * M t ω) =ᵐ[μ] fun ω => W ω * M s ω :=
    hPull.trans ((hM.condExp_ae_eq hst).mono fun ω h => congrArg (W ω * ·) h)
  rw [← setIntegral_condExp (F.le s) hI hA]
  exact integral_congr_ae (ae_restrict_of_ae hEq)

theorem vandermonde_intervalIntegrable_of_measurable_of_bound
    {g : ℝ → ℝ} (hg : Measurable g) {s t : ℝ} (hst : s ≤ t) {B : ℝ}
    (hB : ∀ r ∈ Ioc s t, ‖g r‖ ≤ B) : IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    ((integrable_const B).mono' hg.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hB))

private theorem vandermondeTimePrimitive_sub
    {Ω : Type*} {g : ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : IntervalIntegrable (fun r : ℝ => g r.toNNReal ω) volume 0 (s : ℝ))
    (ht : IntervalIntegrable (fun r : ℝ => g r.toNNReal ω) volume (s : ℝ) (t : ℝ)) :
    vandermondeTimePrimitive g t ω - vandermondeTimePrimitive g s ω =
      ∫ r in Ioc (s : ℝ) (t : ℝ), g r.toNNReal ω := by
  rw [← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hs ht).symm

private theorem integrable_vandermondeTimePrimitive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : ℝ≥0 → Ω → ℝ}
    (hgp : IsStronglyProgressive F g) (B : ℝ) (hB : ∀ t ω, ‖g t ω‖ ≤ B) (t : ℝ≥0) :
    Integrable (vandermondeTimePrimitive g t) μ := by
  apply (integrable_const (B * (t : ℝ))).mono'
    (((vandermondeTimePrimitive_adapted hgp t).mono (F.le t)).aestronglyMeasurable)
  exact Eventually.of_forall fun ω => by
    simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg t.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun r => g r.toNNReal ω) (fun r _ => hB r.toNNReal ω))

private theorem vandermondeTimePrimitive_weighted_mean_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M β : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hβp : IsStronglyProgressive F β) (hβm : Measurable (uncurry β))
    {D B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ t ω, ‖M t ω‖ ≤ D) (hβB : ∀ t ω, ‖β t ω‖ ≤ B)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, (vandermondeTimePrimitive β t ω - vandermondeTimePrimitive β s ω) * M t ω ∂μ) =
      ∫ ω in A,
        (vandermondeTimePrimitive (fun r ξ => β r ξ * M r ξ) t ω -
         vandermondeTimePrimitive (fun r ξ => β r ξ * M r ξ) s ω) ∂μ := by
  let ν := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  let μA := μ.restrict A
  let βr (r : ℝ) (ω : Ω) := β r.toNNReal ω
  let Mr (r : ℝ) (ω : Ω) := M r.toNNReal ω
  let L (r : ℝ) (ω : Ω) := βr r ω * M t ω
  let R (r : ℝ) (ω : Ω) := βr r ω * Mr r ω
  have hMm : Measurable (uncurry M) := measurable_uncurry_of_continuous_of_measurable hMc
    (fun u => ((hM.stronglyMeasurable u).mono (F.le u)).measurable)
  let p (z : ℝ × Ω) := (z.1.toNNReal,z.2)
  have hp : Measurable p := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hβr : Measurable (uncurry βr) := hβm.comp hp
  have hMr : Measurable (uncurry Mr) := hMm.comp hp
  have hLm : Measurable (uncurry L) := hβr.mul
    (((hM.stronglyMeasurable t).mono (F.le t)).measurable.comp measurable_snd)
  have hRm : Measurable (uncurry R) := hβr.mul hMr
  have hLB (r : ℝ) (ω : Ω) : ‖L r ω‖ ≤ B*D := by
    change ‖βr r ω * M t ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hβB _ _) (hMB _ _) (norm_nonneg _) hB
  have hRB (r : ℝ) (ω : Ω) : ‖R r ω‖ ≤ B*D := by
    change ‖βr r ω * Mr r ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hβB _ _) (hMB _ _) (norm_nonneg _) hB
  have hLI : Integrable (uncurry L) (ν.prod μA) :=
    (integrable_const (B*D)).mono' hLm.aestronglyMeasurable (Eventually.of_forall fun z => hLB z.1 z.2)
  have hRI : Integrable (uncurry R) (ν.prod μA) :=
    (integrable_const (B*D)).mono' hRm.aestronglyMeasurable (Eventually.of_forall fun z => hRB z.1 z.2)
  have hβI (ω : Ω) {u v : ℝ} (huv : u ≤ v) : IntervalIntegrable (fun r => βr r ω) volume u v :=
    vandermonde_intervalIntegrable_of_measurable_of_bound
      (hβr.comp (measurable_id.prodMk measurable_const)) huv (fun r _ => hβB r.toNNReal ω)
  have hRI' (ω : Ω) {u v : ℝ} (huv : u ≤ v) : IntervalIntegrable (fun r => R r ω) volume u v :=
    vandermonde_intervalIntegrable_of_measurable_of_bound
      (hRm.comp (measurable_id.prodMk measurable_const)) huv (fun r _ => hRB r ω)
  calc
    _ = ∫ ω, ∫ r, L r ω ∂ν ∂μA := by
      congr with ω
      rw [vandermondeTimePrimitive_sub hst (hβI ω s.coe_nonneg) (hβI ω (NNReal.coe_le_coe.mpr hst))]
      exact (integral_mul_const _ _).symm
    _ = ∫ r, ∫ ω, L r ω ∂μA ∂ν := (integral_integral_swap hLI).symm
    _ = ∫ r, ∫ ω, R r ω ∂μA ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' : ↑r.toNNReal = r := Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)
      have hsr : s ≤ r.toNNReal := NNReal.coe_le_coe.mp (by rw [hr']; exact hr.1.le)
      have hrt : r.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [hr']; exact hr.2)
      exact martingale_setIntegral_weighted_eq hM hrt (hβp.stronglyAdapted _) B
        (hβB _) (F.mono hsr _ hA)
    _ = ∫ ω, ∫ r, R r ω ∂ν ∂μA := integral_integral_swap hRI
    _ = _ := by
      congr with ω
      exact (vandermondeTimePrimitive_sub (g := fun r ξ => β r ξ * M r ξ) hst (hRI' ω s.coe_nonneg)
        (hRI' ω (NNReal.coe_le_coe.mpr hst))).symm

/-- Product compensation for a bounded continuous martingale and an adapted
Lebesgue time primitive. The proof uses the earlier-event characterization
of martingales and Fubini for the bounded weighted time integral. -/
theorem martingale_mul_finiteVariation_sub_integral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M β : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hβp : IsStronglyProgressive F β) (hβm : Measurable (uncurry β))
    {D B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ t ω, ‖M t ω‖ ≤ D) (hβB : ∀ t ω, ‖β t ω‖ ≤ B)
    {a : Ω → ℝ} (ha : StronglyMeasurable[F 0] a) {E : ℝ} (haB : ∀ ω, ‖a ω‖ ≤ E) :
    Martingale (fun t ω => (a ω + vandermondeTimePrimitive β t ω) * M t ω -
      vandermondeTimePrimitive (fun r ξ => β r ξ * M r ξ) t ω) F μ := by
  let H (t : ℝ≥0) (ω : Ω) := a ω + vandermondeTimePrimitive β t ω
  let J := vandermondeTimePrimitive (fun r ξ => β r ξ * M r ξ)
  let Z (t : ℝ≥0) (ω : Ω) := H t ω * M t ω - J t ω
  have hHa : StronglyAdapted F H := fun t =>
    (ha.mono (F.mono bot_le)).add (vandermondeTimePrimitive_adapted hβp t)
  have hHB (t : ℝ≥0) (ω : Ω) : ‖H t ω‖ ≤ E + B * (t : ℝ) := by
    apply (norm_add_le _ _).trans (add_le_add (haB ω) ?_)
    simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg t.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun r => β r.toNNReal ω) (fun r _ => hβB r.toNNReal ω))
  have hJpr := hβp.mul (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc)
  have hJa : StronglyAdapted F J := vandermondeTimePrimitive_adapted hJpr
  have hZa : StronglyAdapted F Z := fun t => ((hHa t).mul (hM.stronglyMeasurable t)).sub (hJa t)
  have hHI {s t : ℝ≥0} : Integrable (fun ω => H s ω * M t ω) μ :=
    (hM.integrable t).bdd_mul ((hHa s).mono (F.le s)).aestronglyMeasurable
      (Eventually.of_forall (hHB s))
  have hJI (t : ℝ≥0) : Integrable (J t) μ :=
    integrable_vandermondeTimePrimitive hJpr (B*D) (fun r ω => by
      rw [norm_mul]
      exact mul_le_mul (hβB _ _) (hMB _ _) (norm_nonneg _) hB) t
  have hZI (t : ℝ≥0) : Integrable (Z t) μ := hHI.sub (hJI t)
  refine ⟨hZa,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hZI t)
    (fun _ _ _ => (hZI s).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm⟩
  intro A hA _
  have hTm := vandermondeTimePrimitive_weighted_mean_eq hM hMc hβp hβm hB hMB hβB hst hA
  have hWm := martingale_setIntegral_weighted_eq hM hst (hHa s) _ (hHB s) hA
  have hTermI : Integrable (fun ω => (vandermondeTimePrimitive β t ω - vandermondeTimePrimitive β s ω) * M t ω) μ := by
    have h := (hHI (s := t) (t := t)).sub (hHI (s := s) (t := t))
    apply h.congr
    exact Eventually.of_forall fun ω => by
      change H t ω * M t ω - H s ω * M t ω = _
      dsimp only [H]
      ring
  have hSplit : (∫ ω in A, H t ω * M t ω ∂μ) =
      (∫ ω in A, H s ω * M t ω ∂μ) +
        ∫ ω in A, (vandermondeTimePrimitive β t ω - vandermondeTimePrimitive β s ω) * M t ω ∂μ := by
    rw [← integral_add hHI.integrableOn hTermI.integrableOn]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by dsimp only [H]; ring
  change (∫ ω in A, H s ω * M s ω - J s ω ∂μ) = ∫ ω in A, H t ω * M t ω - J t ω ∂μ
  rw [integral_sub hHI.integrableOn (hJI s).integrableOn,
    integral_sub hHI.integrableOn (hJI t).integrableOn,hSplit,hWm,hTm]
  change _ = _ + (∫ ω in A, J t ω - J s ω ∂μ) - _
  rw [integral_sub (hJI t).integrableOn (hJI s).integrableOn]
  ring

#print axioms martingale_mul_finiteVariation_sub_integral

end ExactSolIPS
