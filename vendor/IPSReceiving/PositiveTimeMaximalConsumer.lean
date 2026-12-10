import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Continuity
import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit

/-! Doob bounds on arbitrary chronological samples, then countable samples.
These estimates supply the missing uniform exit control for zero-time
attachment of positive-time continuous martingales. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ι : Type*} [LinearOrder ι] {F : Filtration ι mΩ} {Z : ι → Ω → ℝ}

/-- A monotone finite sample inherits Doob's maximal inequality, with the
unrestricted final expectation as bound. Repetitions in the sample are allowed. -/
theorem Submartingale.finite_sample_maximal (hZ : Submartingale Z F μ)
    (hNonneg : ∀ t ω, 0 ≤ Z t ω) {n : ℕ} (τ : Fin (n+1) → ι) (hτ : Monotone τ)
    (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ j, (ε : ℝ) ≤ Z (τ j) ω} ≤
      ENNReal.ofReal (∫ ω, Z (τ (Fin.last n)) ω ∂μ) := by
  let c (k : ℕ) : Fin (n+1) := ⟨min k n,by omega⟩
  have hc : Monotone c := fun a b hab => min_le_min hab le_rfl
  let G : Filtration ℕ mΩ :=
    { seq := fun k => F (τ (c k))
      mono' := fun a b hab => F.mono (hτ (hc hab))
      le' := fun k => F.le _ }
  have hSample : Submartingale (fun k => Z (τ (c k))) G μ :=
    ⟨fun k => hZ.stronglyAdapted _,fun a b hab => hZ.ae_le_condExp (hτ (hc hab)),
      fun k => hZ.integrable _⟩
  have hMax := maximal_ineq hSample (fun k ω => hNonneg _ ω) (ε := ε) n
  have hEvent : {ω | (ε : ℝ) ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun k => Z (τ (c k)) ω)} = {ω | ∃ j, (ε : ℝ) ≤ Z (τ j) ω} := by
    ext ω
    simp only [mem_ofPred_eq,Finset.le_sup'_iff,Finset.mem_range]
    constructor
    · rintro ⟨k,hk,hε⟩
      exact ⟨c k,hε⟩
    · rintro ⟨j,hj⟩
      refine ⟨j.val,j.isLt,?_⟩
      have h : c j.val = j := Fin.ext (min_eq_left (by omega))
      simpa only [h] using hj
  rw [hEvent] at hMax
  have hcn : c n = Fin.last n := Fin.ext (min_self _)
  rw [hcn] at hMax
  exact hMax.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral (hZ.integrable _) (Eventually.of_forall (hNonneg _))))

/-- Doob's bound for every finite observation set below one terminal time.
The set is sorted internally; no ordering assumption is imposed on its input. -/
theorem Submartingale.finset_maximal (hZ : Submartingale Z F μ)
    (hNonneg : ∀ t ω, 0 ≤ Z t ω) (S : Finset ι) (b : ι) (hSb : ∀ t ∈ S, t ≤ b)
    (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ Z t ω} ≤
      ENNReal.ofReal (∫ ω, Z b ω ∂μ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.notMem_empty,exists_false,false_and,ofPred_false,measure_empty,mul_zero]
    exact bot_le
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  let τ := S.orderEmbOfFin hn
  have hEvent : {ω | ∃ j, (ε : ℝ) ≤ Z (τ j) ω} = {ω | ∃ t ∈ S, (ε : ℝ) ≤ Z t ω} := by
    ext ω
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨τ j,S.orderEmbOfFin_mem hn j,hj⟩
    · rintro ⟨t,ht,hε⟩
      obtain ⟨j,hj⟩ := (S.range_orderEmbOfFin hn).symm ▸ (show t ∈ (S : Set ι) from ht)
      exact ⟨j,hj ▸ hε⟩
  have hFinite := Submartingale.finite_sample_maximal hZ hNonneg τ τ.monotone ε
  rw [hEvent] at hFinite
  have hExpect : (∫ ω, Z (τ (Fin.last n)) ω ∂μ) ≤ ∫ ω, Z b ω ∂μ := by
    simpa only [setIntegral_univ] using
      hZ.setIntegral_le (hSb _ (S.orderEmbOfFin_mem hn _)) (MeasurableSet.univ : MeasurableSet[F (τ (Fin.last n))] univ)
  exact hFinite.trans (ENNReal.ofReal_le_ofReal hExpect)

/-- The countable observation maximum is bounded by the same terminal
expectation. Arbitrary enumerations, including dense time samples, are allowed. -/
theorem Submartingale.countable_maximal (hZ : Submartingale Z F μ)
    (hNonneg : ∀ t ω, 0 ≤ Z t ω) (q : ℕ → ι) (b : ι) (hqb : ∀ n, q n ≤ b)
    (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ n, (ε : ℝ) ≤ Z (q n) ω} ≤
      ENNReal.ofReal (∫ ω, Z b ω ∂μ) := by
  classical
  let A (n : ℕ) : Set Ω := {ω | ∃ j < n, (ε : ℝ) ≤ Z (q j) ω}
  have hA : Monotone A := by
    intro m n hmn ω hω
    obtain ⟨j,hj,hε⟩ := hω
    exact ⟨j,hj.trans_le hmn,hε⟩
  have hUnion : {ω | ∃ n, (ε : ℝ) ≤ Z (q n) ω} = ⋃ n, A n := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,A]
    exact ⟨fun ⟨n,hn⟩ => ⟨n+1,n,Nat.lt_succ_self _,hn⟩,fun ⟨_,n,_,hn⟩ => ⟨n,hn⟩⟩
  rw [hUnion,hA.directed_le.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro n
  have h := Submartingale.finset_maximal hZ hNonneg ((Finset.range n).image q) b
    (fun t ht => by obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht; exact hqb j) ε
  simpa only [Finset.mem_image,Finset.mem_range,exists_exists_and_eq_and,A] using h


omit [IsFiniteMeasure μ] in
/-- The absolute value of a real martingale is a submartingale. This is
Mathlib's checked lattice supremum result applied to M and −M. -/
theorem Martingale.abs_submartingale (hZ : Martingale Z F μ) :
    Submartingale (fun t ω => |Z t ω|) F μ := by
  convert hZ.submartingale.sup hZ.neg.submartingale using 1
  funext t ω
  exact abs_eq_max_neg

section ContinuousPositiveTime

open InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {G : Filtration PositiveTime mΩ} {Y : PositiveTime → Ω → ℝ}

/-- Continuity on positive times upgrades arbitrary countable samples to the
full interval before a fixed positive terminal time. The strict exit event
avoids any assumption that a supremum is attained near the missing endpoint. -/
theorem Submartingale.positiveTime_maximal (hY : Submartingale Y G μ)
    (hNonneg : ∀ t ω, 0 ≤ Y t ω)
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (b : PositiveTime) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ t ≤ b, (ε : ℝ) < Y t ω} ≤
      ENNReal.ofReal (∫ ω, Y b ω ∂μ) := by
  let : Nonempty (Iic b) := ⟨⟨b,mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (Iic b)
  have hSub : {ω | ∃ t ≤ b, (ε : ℝ) < Y t ω} ≤ᵐ[μ]
      {ω | ∃ n, (ε : ℝ) ≤ Y (q n).val ω} := by
    filter_upwards [hCont] with ω hc
    rintro ⟨t,ht,hε⟩
    have hOpen : IsOpen {r : Iic b | (ε : ℝ) < Y r.val ω} :=
      isOpen_Ioi.preimage (hc.comp continuous_subtype_val)
    obtain ⟨n,hn⟩ := hq.exists_mem_open hOpen ⟨⟨t,mem_Iic.mpr ht⟩,hε⟩
    exact ⟨n,hn.le⟩
  exact (mul_le_mul' (le_refl (ε : ℝ≥0∞)) (measure_mono_ae hSub)).trans
    (Submartingale.countable_maximal hY hNonneg (fun n => (q n).val) b
      (fun n => (q n).property) ε)

/-- A nonnegative continuous positive-time submartingale converges almost
surely to zero at the missing initial endpoint whenever its expectations
tend to zero there. No summability, continuity at zero, or stopping premise
is included among the hypotheses. -/
theorem Submartingale.ae_tendsto_zeroGerm_of_expectation (hY : Submartingale Y G μ)
    (hNonneg : ∀ t ω, 0 ≤ Y t ω)
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (hLimit : Tendsto (fun b : PositiveTime => ∫ ω, Y b ω ∂μ) zeroGerm (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => Y t ω) zeroGerm (𝓝 0) := by
  let a (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have haPos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haLim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (n : ℕ) : PositiveTime := ⟨a n,haPos n⟩
  have hbLim : Tendsto b atTop zeroGerm := tendsto_comap_iff.mpr haLim
  have hELim : Tendsto (fun n => ENNReal.ofReal (∫ ω, Y (b n) ω ∂μ)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLimit.comp hbLim)
  let E (ε : ℝ≥0) (n : ℕ) : Set Ω := {ω | ∃ t ≤ b n, (ε : ℝ) < Y t ω}
  have hNull (ε : ℝ≥0) (hε : 0 < ε) : μ (⋂ n, E ε n) = 0 := by
    have hZero : (ε : ℝ≥0∞) * μ (⋂ n, E ε n) = 0 := by
      apply le_antisymm ?_ bot_le
      apply ge_of_tendsto' hELim
      intro n
      exact (mul_le_mul' (le_refl (ε : ℝ≥0∞)) (measure_mono (iInter_subset (E ε) n))).trans
        (Submartingale.positiveTime_maximal hY hNonneg hCont (b n) ε)
    exact (mul_eq_zero.mp hZero).resolve_left (by exact_mod_cast hε.ne')
  have hGood (j : ℕ) : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, E (a j) n := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using! hNull (a j) (haPos j)
  filter_upwards [ae_all_iff.mpr hGood] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
  obtain ⟨j,hj⟩ := ((tendsto_order.mp haLim).2 _ hε').exists
  have hj' : (a j : ℝ) < ε := by
    simpa only [Real.coe_toNNReal ε hε.le] using NNReal.coe_lt_coe.mpr hj
  have hN : ∃ n, ω ∉ E (a j) n := by
    by_contra! h
    exact hω j (mem_iInter.mpr h)
  obtain ⟨n,hn⟩ := hN
  change {t : PositiveTime | dist (Y t ω) 0 < ε} ∈ zeroGerm
  refine ⟨Iic (a n),Iic_mem_nhds (haPos n),?_⟩
  intro t ht
  change dist (Y t ω) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hNonneg t ω)]
  exact (not_lt.mp (fun h => hn ⟨t,ht,h⟩)).trans_lt hj'


/-- L¹ concentration at the missing endpoint gives the almost-sure endpoint
limit of a continuous positive-time real martingale. -/
theorem Martingale.ae_tendsto_zeroGerm_of_integral_abs_sub
    (hY : Martingale Y G μ) (c : ℝ)
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (hLimit : Tendsto (fun b : PositiveTime => ∫ ω, |Y b ω-c| ∂μ) zeroGerm (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => Y t ω) zeroGerm (𝓝 c) := by
  have hD : Martingale (fun t ω => Y t ω-c) G μ := by
    simpa only [Pi.sub_apply] using! hY.sub (martingale_const G μ c)
  have hAbs := Martingale.abs_submartingale hD
  have hContAbs : ∀ᵐ ω ∂μ, Continuous (fun t => |Y t ω-c|) :=
    hCont.mono fun ω hω => (hω.sub continuous_const).abs
  have hAE := Submartingale.ae_tendsto_zeroGerm_of_expectation hAbs
    (fun _ _ => abs_nonneg _) hContAbs hLimit
  filter_upwards [hAE] with ω hω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using hω

end ContinuousPositiveTime

#print axioms Martingale.abs_submartingale
#print axioms Martingale.ae_tendsto_zeroGerm_of_integral_abs_sub
#print axioms Submartingale.finite_sample_maximal
#print axioms Submartingale.finset_maximal
#print axioms Submartingale.countable_maximal
#print axioms Submartingale.positiveTime_maximal
#print axioms Submartingale.ae_tendsto_zeroGerm_of_expectation

end ExactSolIPS
