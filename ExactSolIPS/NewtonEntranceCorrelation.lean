module

public import ExactSolIPS.EntranceFeller
public import ExactSolIPS.NewtonCorrelation
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem measurable_gridFactorialObservable {N M k : ℕ}
    {f : (Fin k → Fin M × ℝ) → ℂ} (hf : Measurable f) :
    Measurable (gridFactorialObservable (N := N) f) := by
  unfold gridFactorialObservable
  apply Finset.measurable_sum
  intro a _
  apply hf.comp
  exact Measurable.of_eval fun i => measurable_const.prodMk
    ((measurable_pi_apply (a i).2).comp (measurable_pi_apply (a i).1))

theorem norm_gridFactorialObservable_le {N M k : ℕ}
    {f : (Fin k → Fin M × ℝ) → ℂ} (B : ℝ) (hf : ∀ u, ‖f u‖ ≤ B)
    (y : Fin M → Fin N → ℝ) :
    ‖gridFactorialObservable f y‖ ≤ (Fintype.card (Fin k ↪ Fin M × Fin N) : ℝ) * B := by
  unfold gridFactorialObservable
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => hf _).trans_eq (by simp))

/-- Every weakly ordered interior row lies in the closure of the strict
chamber. Use the elementary simultaneous perturbation of its coordinates. -/
theorem mem_closure_strictChamber {I : Interval} {N : ℕ}
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    x ∈ closure {a | strictChamber I a} := by
  let split (ε : ℝ) (i : Fin N) := x i + ε * (i.val : ℝ)
  have hs : Continuous split := continuous_pi (fun _ =>
    continuous_const.add (continuous_id.mul_const _))
  have h0 : split 0 = x := by ext i; simp [split]
  have hT : Tendsto split (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [← h0]
    exact (hs.tendsto 0).mono_left nhdsWithin_le_nhds
  have hOpen : IsOpen {a : Fin N → ℝ | ∀ i, a i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => I.isOpen_carrier.preimage (continuous_apply i))
  apply mem_closure_of_tendsto hT
  filter_upwards [hT (hOpen.mem_nhds hx.1), self_mem_nhdsWithin] with ε hε hpos
  refine ⟨hε, ?_⟩
  intro i j hij
  exact add_lt_add_of_le_of_lt (hx.2 hij.le)
    (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hpos)

/-- Finite observation-grid expectations converge for all bounded complex
Borel tests as a strictly ordered start approaches any weak start. -/
theorem NoncollidingSemigroup.tendsto_entranceObservationLaw_integral
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (hτ₁ : 0 < τ 1)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (G : (Fin M → Fin N → ℝ) → ℂ) (hG : Measurable G)
    (B : ℝ) (hB : ∀ y, ‖G y‖ ≤ B) :
    Tendsto (fun a => ∫ y, G y ∂Q.entranceObservationLaw τ a M)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, G y ∂Q.entranceObservationLaw τ x M)) := by
  let e := chainHistoryArrayEquiv N M
  let F := G ∘ e
  have hF : Measurable F := hG.comp e.measurable
  have hRe := Q.tendsto_entranceHistoryLaw_integral τ hτ₁ x hx M _
    (Complex.continuous_re.measurable.comp hF) B
    (fun y => (Complex.abs_re_le_norm (F y)).trans (hB _))
  have hIm := Q.tendsto_entranceHistoryLaw_integral τ hτ₁ x hx M _
    (Complex.continuous_im.measurable.comp hF) B
    (fun y => (Complex.abs_im_le_norm (F y)).trans (hB _))
  have hFInt (a : Fin N → ℝ) (ha : Direction.up.chamber I a) :
      Integrable F (Q.entranceHistoryLaw τ a M) := by
    let := Q.isProbabilityMeasure_entranceHistoryLaw τ a ha M
    exact Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ (fun y => hB _))
  have hEq (a : Fin N → ℝ) :
      (∫ y, G y ∂Q.entranceObservationLaw τ a M) = ∫ y, F y ∂Q.entranceHistoryLaw τ a M :=
    integral_map e.measurable.aemeasurable hG.aestronglyMeasurable
  simp only [hEq]
  have hR : Tendsto (fun a => (∫ y, F y ∂Q.entranceHistoryLaw τ a M).re)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, F y ∂Q.entranceHistoryLaw τ x M).re) := by
    change Tendsto (fun a => RCLike.re (∫ y, F y ∂Q.entranceHistoryLaw τ a M))
      _ (𝓝 (RCLike.re (∫ y, F y ∂Q.entranceHistoryLaw τ x M)))
    rw [← integral_re (hFInt x hx)]
    apply hRe.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact integral_re (hFInt a ⟨ha.1,ha.2.monotone⟩)
  have hI : Tendsto (fun a => (∫ y, F y ∂Q.entranceHistoryLaw τ a M).im)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, F y ∂Q.entranceHistoryLaw τ x M).im) := by
    change Tendsto (fun a => RCLike.im (∫ y, F y ∂Q.entranceHistoryLaw τ a M))
      _ (𝓝 (RCLike.im (∫ y, F y ∂Q.entranceHistoryLaw τ x M)))
    rw [← integral_im (hFInt x hx)]
    apply hIm.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact integral_im (hFInt a ⟨ha.1,ha.2.monotone⟩)
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hR.prodMk_nhds hI)

/-- The factorial measure statement at the level of a finite observation
law. Its right-hand side uses the exact ordered distinct-slot test of (26). -/
def HasGridCorrelations {N M : ℕ} (I : Interval)
    (μ : Measure (Fin M → Fin N → ℝ)) (K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → Fin M × ℝ) → ℂ), CorrelationTest I f →
    let F := fun u => f u * (Matrix.of fun i j => K (u i) (u j)).det
    let ν := Measure.pi fun _ : Fin k => spaceMeasure I M
    Integrable F ν ∧ (∫ u, F u ∂ν) = ∫ y, gridFactorialObservable f y ∂μ

theorem HasDeterminantalCorrelations.of_gridLaw
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {N M : ℕ}
    {P : Process Ω N} (times : Fin M → ℝ≥0)
    (K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ)
    {μ : Measure (Fin M → Fin N → ℝ)}
    (hμ : Measure.map (fun ω => fun i : Fin M => P.path (times i) ω) P.law = μ)
    (h : HasGridCorrelations I μ K) :
    HasDeterminantalCorrelations I P times K := by
  intro k hk f hf
  obtain ⟨hi, he⟩ := h k hk f hf
  obtain ⟨B, hB⟩ := hf.2.1
  let obs (ω : Ω) := fun i => P.path (times i) ω
  have ho : Measurable obs :=
    Measurable.of_eval fun i => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl)
  have hg := measurable_gridFactorialObservable (N := N) hf.1
  have hObs : (fun ω => gridFactorialObservable f (obs ω)) = factorialObservable P times f :=
    funext (gridFactorialObservable_eq_factorialObservable P times f)
  refine ⟨hi, ?_, ?_⟩
  · rw [← hObs]
    exact integrable_observationGrid P times hg (norm_gridFactorialObservable_le B hB)
  · change (∫ u, f u * (Matrix.of fun i j => K (u i) (u j)).det
      ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) = _
    rw [he, ← hμ]
    rw [integral_map ho.aemeasurable hg.aestronglyMeasurable, ← hObs]

theorem IsNoncolliding.hasDeterminantalCorrelations_of_entranceGrid
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (hx : Direction.up.chamber I x) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ)
    (h : HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) x M) K) :
    HasDeterminantalCorrelations I P times K :=
  HasDeterminantalCorrelations.of_gridLaw times K
    (hP.finiteObservationArray_entranceLaw hx times ht hpos) h

private theorem norm_complexDet_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ ((n.factorial : ℕ) : ℝ) * B^n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, norm_prod]
      have hsign : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (A (σ i) i)) (fun i _ => hB (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

private theorem locallyFinite_spaceMeasure (I : Interval) (M : ℕ) :
    IsLocallyFiniteMeasure (spaceMeasure I M) := by
  unfold spaceMeasure
  infer_instance

private theorem measurable_correlationIntegrand {M k : ℕ}
    {f : (Fin k → Fin M × ℝ) → ℂ} (hf : Measurable f)
    {K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun u => f u * (Matrix.of fun i j => K (u i) (u j)).det) := by
  apply hf.mul
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro i _
  have hpair : Measurable (fun u : Fin k → Fin M × ℝ => (u (σ i), u i)) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  exact hK.comp hpair

/-- The source's passage to a weak start. The probabilistic side converges
by the actual entrance law. Local kernel bounds on physical compact sets
justify bringing the strict-start determinant limit under the test integral. -/
theorem NoncollidingSemigroup.hasGridCorrelations_of_strict_limit
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (hτ₁ : 0 < τ 1)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (K : (Fin N → ℝ) → (Fin M × ℝ) → (Fin M × ℝ) → ℂ)
    (L : (Fin M × ℝ) → (Fin M × ℝ) → ℂ)
    (hK : ∀ᶠ a in 𝓝[{a | strictChamber I a}] x, Measurable (Function.uncurry (K a)))
    (hL : Measurable (Function.uncurry L))
    (hStrict : ∀ᶠ a in 𝓝[{a | strictChamber I a}] x,
      HasGridCorrelations I (Q.entranceObservationLaw τ a M) (K a))
    (hLim : ∀ u v : Fin M × ℝ, u.2 ∈ I.carrier → v.2 ∈ I.carrier →
      Tendsto (fun a => K a u v) (𝓝[{a | strictChamber I a}] x) (𝓝 (L u v)))
    (hBound : ∀ (S : Set (Fin M × ℝ)), IsCompact S → (∀ u ∈ S, u.2 ∈ I.carrier) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝[{a | strictChamber I a}] x,
        ∀ u ∈ S, ∀ v ∈ S, ‖K a u v‖ ≤ B) :
    HasGridCorrelations I (Q.entranceObservationLaw τ x M) L := by
  intro k hk f hf
  let l := 𝓝[{a | strictChamber I a}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  let ν := Measure.pi fun _ : Fin k => spaceMeasure I M
  let J (G : (Fin M × ℝ) → (Fin M × ℝ) → ℂ) (u : Fin k → Fin M × ℝ) :=
    f u * (Matrix.of fun i j => G (u i) (u j)).det
  obtain ⟨Bf, hBf⟩ := hf.2.1
  obtain ⟨U, hU, hI, hzero⟩ := hf.2.2
  let S := ⋃ i : Fin k, (fun u : Fin k → Fin M × ℝ => u i) '' U
  have hS : IsCompact S :=
    isCompact_iUnion (fun i => hU.image (continuous_apply i))
  have hSI : ∀ u ∈ S, u.2 ∈ I.carrier := by
    intro u hu
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp hu
    exact hI a ha i
  have hUS (u : Fin k → Fin M × ℝ) (hu : u ∈ U) (i : Fin k) : u i ∈ S :=
    mem_iUnion.mpr ⟨i, mem_image_of_mem _ hu⟩
  obtain ⟨B, hB0, hB⟩ := hBound S hS hSI
  let b := U.indicator (fun _ => Bf * (k.factorial : ℝ) * B^k)
  let : IsLocallyFiniteMeasure (spaceMeasure I M) := locallyFinite_spaceMeasure I M
  have hb : Integrable b ν :=
    (integrable_indicator_iff hU.measurableSet).2
      (integrableOn_const (hU.measure_lt_top (μ := ν)).ne)
  have hD : ∀ᶠ a in l, ∀ u, ‖J (K a) u‖ ≤ b u := by
    filter_upwards [hB] with a ha u
    by_cases hu : u ∈ U
    · change ‖f u * (Matrix.of fun i j => K a (u i) (u j)).det‖ ≤
        U.indicator (fun _ => Bf * (k.factorial : ℝ) * B^k) u
      rw [indicator_of_mem hu, norm_mul, mul_assoc]
      exact mul_le_mul (hBf u) (norm_complexDet_le _ B (fun i j => ha _ (hUS u hu i) _ (hUS u hu j)))
        (norm_nonneg _) ((norm_nonneg (f u)).trans (hBf u))
    · simp [J, b, hzero u hu, indicator_of_notMem hu]
  have hT (u : Fin k → Fin M × ℝ) : Tendsto (fun a => J (K a) u) l (𝓝 (J L u)) := by
    by_cases hu : u ∈ U
    · apply tendsto_const_nhds.mul
      apply ((continuous_id.matrix_det (A := fun A : Matrix (Fin k) (Fin k) ℂ => A)).tendsto _).comp
      exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hLim _ _ (hI u hu i) (hI u hu j)
    · simp [J, hzero u hu]
  have hLm : AEStronglyMeasurable (J L) ν := (measurable_correlationIntegrand hf.1 hL).aestronglyMeasurable
  have hLi : Integrable (J L) ν := hb.mono' hLm (ae_of_all _ fun u =>
    le_of_tendsto (hT u).norm (hD.mono fun a ha => ha u))
  have hInt : Tendsto (fun a => ∫ u, J (K a) u ∂ν) l (𝓝 (∫ u, J L u ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence b
      (hK.mono fun _ ha => (measurable_correlationIntegrand hf.1 ha).aestronglyMeasurable)
      (hD.mono fun _ ha => ae_of_all _ ha) hb (ae_of_all _ hT)
  have hObs := Q.tendsto_entranceObservationLaw_integral τ hτ₁ x hx (gridFactorialObservable f)
    (measurable_gridFactorialObservable hf.1) _ (norm_gridFactorialObservable_le Bf hBf)
  have heq : (fun a => ∫ u, J (K a) u ∂ν) =ᶠ[l]
      fun a => ∫ y, gridFactorialObservable f y ∂Q.entranceObservationLaw τ a M :=
    hStrict.mono fun _ ha => (ha k hk f hf).2
  exact ⟨hLi, tendsto_nhds_unique hInt (hObs.congr' heq.symm)⟩

end
end ExactSolIPS
