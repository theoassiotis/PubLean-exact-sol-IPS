module

public import InfiniteDyson.ProgressiveVersions
public import InfiniteDyson.RegularStieltjesCovariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual progressive, everywhere regular versions on the original filtration.
The repair is a Borel function of the instantaneous row, with a fixed regular
row used outside the Borel regularity locus. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson
noncomputable section

theorem regularGaps_iff_nat_controls {κ ρ p : ℝ} {l : ℤ → ℝ} :
    RegularGaps κ ρ p l ↔
      (∀ i, 0 < l i) ∧ ∃ n : ℕ, GapControls κ ρ p l n n := by
  constructor
  · rintro ⟨hp, D, M, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max D M)
    refine ⟨hp, n, fun m hm => ?_⟩
    exact ⟨(h m hm).1.trans ((le_max_left D M).trans hn.le),
      (h m hm).2.trans ((le_max_right D M).trans hn.le)⟩
  · rintro ⟨hp, n, h⟩
    exact ⟨hp, n, n, h⟩

theorem measurable_gapAverage (r : ℝ) (hr : 0 ≤ r) (m : ℤ) :
    Measurable (fun l : ℤ → ℝ => gapAverage l r m) := by
  classical
  unfold gapAverage
  exact (Finset.measurable_sum _ (fun i _ =>
    (Real.continuous_rpow_const hr).measurable.comp (measurable_pi_apply i))).div_const _

/-- Countably many natural bounds suffice in the regularity predicate. -/
theorem measurableSet_regularGaps (κ ρ p : ℝ) (hp : 0 ≤ p) :
    MeasurableSet {l : ℤ → ℝ | RegularGaps κ ρ p l} := by
  simp only [regularGaps_iff_nat_controls, ofPred_and, ofPred_forall, ofPred_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · apply MeasurableSet.iUnion
    intro n
    unfold GapControls
    simp only [ofPred_forall, ofPred_and]
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iInter
    intro _
    exact (measurableSet_le
      ((continuous_abs.measurable.comp ((measurable_gapAverage 1 (by norm_num) m).sub_const ρ)).const_mul _)
      measurable_const).inter
        (measurableSet_le (measurable_gapAverage p hp m) measurable_const)

theorem measurable_realGaps : Measurable (realGaps : (ℤ → ℝ) → ℤ → ℝ) :=
  Measurable.of_eval fun i => (measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)

theorem measurableSet_regularRows (κ ρ p : ℝ) (hp : 0 ≤ p) :
    MeasurableSet {x : ℤ → ℝ | RegularGaps κ ρ p (realGaps x)} :=
  (measurableSet_regularGaps κ ρ p hp).preimage measurable_realGaps

/-- Borel instantaneous repair, retaining every already regular row. -/
def regularRowRepair (κ ρ p : ℝ) (x₀ x : ℤ → ℝ) : ℤ → ℝ := by
  classical
  exact if RegularGaps κ ρ p (realGaps x) then x else x₀

theorem measurable_regularRowRepair (κ ρ p : ℝ) (hp : 0 ≤ p) (x₀ : ℤ → ℝ) :
    Measurable (regularRowRepair κ ρ p x₀) :=
  Measurable.ite (measurableSet_regularRows κ ρ p hp) measurable_id measurable_const

theorem regularRowRepair_regular {κ ρ p : ℝ} {x₀ : ℤ → ℝ}
    (h₀ : RegularGaps κ ρ p (realGaps x₀)) (x : ℤ → ℝ) :
    RegularGaps κ ρ p (realGaps (regularRowRepair κ ρ p x₀ x)) := by
  unfold regularRowRepair
  split_ifs with h
  · exact h
  · exact h₀

variable {Ω : Type*} [m : MeasurableSpace Ω]

def regularParticleVersion (κ ρ p : ℝ) (x₀ : ℤ → ℝ) (X : Particles Ω) : Particles Ω :=
  fun i t ω => regularRowRepair κ ρ p x₀ (fun j => progressiveVersion (X j) t ω) i

theorem regularParticleVersion_isStronglyProgressive
    (F : Filtration Time m) {κ ρ p : ℝ} (hp : 0 ≤ p) (x₀ : ℤ → ℝ)
    (X : Particles Ω) (hX : ∀ i, Adapted F (X i)) (i : ℤ) :
    IsStronglyProgressive F (regularParticleVersion κ ρ p x₀ X i) := by
  intro T
  let : MeasurableSpace Ω := F T
  have hrow : Measurable (fun q : Iic T × Ω => fun j => progressiveVersion (X j) q.1 q.2) :=
    Measurable.of_eval fun j =>
      (progressiveVersion_isStronglyProgressive F (X j) (hX j).stronglyAdapted T).measurable
  exact ((measurable_pi_apply i).comp
    ((measurable_regularRowRepair κ ρ p hp x₀).comp hrow)).stronglyMeasurable

omit m in
theorem regularParticleVersion_regular {κ ρ p : ℝ} {x₀ : ℤ → ℝ}
    (h₀ : RegularGaps κ ρ p (realGaps x₀)) (X : Particles Ω) (t : Time) (ω : Ω) :
    RegularGaps κ ρ p (realGaps (fun i => regularParticleVersion κ ρ p x₀ X i t ω)) :=
  regularRowRepair_regular h₀ _

theorem regularParticleVersion_indistinguishable
    {P : Measure Ω} {κ ρ p : ℝ} (x₀ : ℤ → ℝ) (X : Particles Ω)
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω))
    (hr : ∀ᵐ ω ∂P, ∀ t, RegularGaps κ ρ p (realGaps (fun i => X i t ω))) :
    ∀ᵐ ω ∂P, ∀ i t, regularParticleVersion κ ρ p x₀ X i t ω = X i t ω := by
  have he : ∀ᵐ ω ∂P, ∀ i t, progressiveVersion (X i) t ω = X i t ω :=
    ae_all_iff.mpr fun i => progressiveVersion_indistinguishable (X i) (hc.mono fun ω h => h i)
  filter_upwards [he, hr] with ω he hr
  intro i t
  have hrow : (fun j => progressiveVersion (X j) t ω) = (fun j => X j t ω) :=
    funext fun j => he j t
  change regularRowRepair κ ρ p x₀ (fun j => progressiveVersion (X j) t ω) i = _
  rw [hrow]
  simp only [regularRowRepair, ite_eq_left (hr t)]

theorem augmentedBrownianPast_mono {P : Measure Ω} (B : Particles Ω) :
    Monotone (augmentedBrownianPast P B) := by
  intro s t hst
  apply le_iInf
  intro u
  exact iInf_le_of_le (⟨u, lt_of_le_of_lt hst u.property⟩ : Ioi s) le_rfl

theorem StrongFor.regularParticleVersion {P : Measure Ω} {B X : Particles Ω}
    (hX : StrongFor P B X) {κ ρ p : ℝ} (hp : 0 ≤ p) (x₀ : ℤ → ℝ) :
    StrongFor P B (regularParticleVersion κ ρ p x₀ X) := by
  intro i t
  let : MeasurableSpace Ω := @augmentedBrownianPast Ω m P B t
  have hrow : Measurable (fun ω => fun j => progressiveVersion (X j) t ω) := by
    apply Measurable.of_eval
    intro j
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro n
    have hm : @Measurable Ω ℝ (@augmentedBrownianPast Ω m P B (leftTimeGrid n t)) _
        (X j (leftTimeGrid n t)) := hX j (leftTimeGrid n t)
    have hmt : @Measurable Ω ℝ (@augmentedBrownianPast Ω m P B t) _
        (X j (leftTimeGrid n t)) :=
      hm.mono (augmentedBrownianPast_mono (m := m) B (leftTimeGrid_bounds n t).1) le_rfl
    exact hmt.stronglyMeasurable
  exact (measurable_pi_apply i).comp ((measurable_regularRowRepair κ ρ p hp x₀).comp hrow)

theorem RegularDysonSolution.regularParticleVersion
    {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x₀ : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X) (hp : 0 ≤ p) :
    RegularDysonSolution P F B β κ ρ p γ x₀
      (regularParticleVersion κ ρ p x₀ X) := by
  have he := regularParticleVersion_indistinguishable x₀ X
    (hX.2.mono fun ω h => h.1)
    (hX.2.mono fun ω h t => h.2.1.regularGaps_at t)
  refine ⟨fun i =>
    (regularParticleVersion_isStronglyProgressive F hp x₀ X hX.1 i).stronglyAdapted.adapted, ?_⟩
  filter_upwards [hX.2, he] with ω hω heω
  simpa only [heω] using hω

theorem CoupledLimit.regularParticleVersion
    {P : Measure Ω} {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {X : Particles Ω}
    {κ ρ p γ : ℝ} (hlim : CoupledLimit P a XN X γ) (x₀ : ℤ → ℝ)
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω))
    (hr : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω)) :
    CoupledLimit P a XN (regularParticleVersion κ ρ p x₀ X) γ := by
  have he := regularParticleVersion_indistinguishable x₀ X hc
    (hr.mono fun ω h t => h.regularGaps_at t)
  filter_upwards [hlim, he] with ω hω heω
  simpa only [shiftedStieltjes, heω] using hω

/-- Everywhere regular progressive rows make the literal derivative
density progressive, by its everywhere valid absolutely summable series. -/
theorem covarianceDensity_isStronglyProgressive
    {F : Filtration Time m} {X : Particles Ω} {κ ρ p : ℝ}
    (hX : ∀ i, IsStronglyProgressive F (X i))
    (hr : ∀ t ω, RegularGaps κ ρ p (realGaps (fun i => X i t ω)))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    IsStronglyProgressive F
      (fun t ω => covarianceDensity (stieltjes (fun i => X i t ω)) z w) := by
  intro T
  let : MeasurableSpace Ω := F T
  have hs (i : ℤ) : StronglyMeasurable (fun q : Iic T × Ω =>
      resolvent (X i q.1 q.2) z ^ 2 * resolvent (X i q.1 q.2) w ^ 2) := by
    have hi := Complex.continuous_ofReal.measurable.comp (hX i T).measurable
    exact (((hi.sub_const z).inv.pow_const 2).mul
      ((hi.sub_const w).inv.pow_const 2)).stronglyMeasurable
  convert StronglyMeasurable.tsum (L := SummationFilter.unconditional ℤ) hs using 1
  funext q
  exact (hr q.1 q.2).covarianceDensity_stieltjes hκ hρ hz hw

/-- A causal ordinary-time integral of a progressive process is strongly
adapted, without any assumptions on exceptional paths or on the filtration. -/
theorem stronglyProgressive_timeIntegral_stronglyAdapted
    {F : Filtration Time m} {D : Time → Ω → ℂ} (hD : IsStronglyProgressive F D) :
    StronglyAdapted F (fun t ω => ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω) := by
  intro t
  let : MeasurableSpace Ω := F t
  have hclock : Measurable (fun q : ℝ × Ω =>
      ((⟨min q.1.toNNReal t, min_le_right _ _⟩ : Iic t), q.2)) :=
    ((measurable_fst.real_toNNReal.min measurable_const).subtype_mk).prodMk measurable_snd
  have hfun : StronglyMeasurable (fun q : ℝ × Ω => D (min q.1.toNNReal t) q.2) :=
    (hD t).comp_measurable hclock
  have hi := hfun.integral_prod_left' (μ := volume.restrict (Ioc 0 (t : ℝ)))
  convert hi using 1
  funext ω
  dsimp only
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

/-- The same causal integral is itself actually strongly progressive. The
measurable indicator retains only the portion up to the variable endpoint. -/
theorem stronglyProgressive_timeIntegral
    {F : Filtration Time m} {D : Time → Ω → ℂ} (hD : IsStronglyProgressive F D) :
    IsStronglyProgressive F (fun t ω => ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω) := by
  intro T
  let : MeasurableSpace Ω := F T
  let A := Iic T × Ω
  have hclock : Measurable (fun q : A × ℝ =>
      ((⟨min q.2.toNNReal T, min_le_right _ _⟩ : Iic T), q.1.2)) :=
    ((measurable_snd.real_toNNReal.min measurable_const).subtype_mk).prodMk
      (measurable_snd.comp measurable_fst)
  have hfun : StronglyMeasurable (fun q : A × ℝ => D (min q.2.toNNReal T) q.1.2) :=
    (hD T).comp_measurable hclock
  let S : Set (A × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ ((q.1.1 : Time) : ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
          (measurable_fst.comp measurable_fst)))
  have hi := (hfun.indicator hS).integral_prod_right' (ν := volume)
  convert hi using 1
  funext q
  dsimp only
  rw [intervalIntegral.integral_of_le q.1.val.coe_nonneg,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with r
  by_cases hr : r ∈ Ioc (0 : ℝ) (q.1 : ℝ)
  · have hrT : r.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans q.1.property
    have hr' : 0 < r ∧ r ≤ ((q.1 : Time) : ℝ) := hr
    simp only [Set.indicator, S, mem_ofPred_eq, mem_Ioc, hr', min_eq_left hrT]
  · have hr' : ¬ (0 < r ∧ r ≤ ((q.1 : Time) : ℝ)) := hr
    simp only [Set.indicator, S, mem_ofPred_eq, mem_Ioc, hr', ite_false]

theorem integratedCovariance_stronglyAdapted
    {F : Filtration Time m} {X : Particles Ω} {κ ρ p : ℝ}
    (hX : ∀ i, IsStronglyProgressive F (X i))
    (hr : ∀ t ω, RegularGaps κ ρ p (realGaps (fun i => X i t ω)))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    StronglyAdapted F (fun t ω => integratedCovariance X t ω z w) :=
  stronglyProgressive_timeIntegral_stronglyAdapted
    (covarianceDensity_isStronglyProgressive hX hr hκ hρ hz hw)

theorem integratedCovariance_isStronglyProgressive
    {F : Filtration Time m} {X : Particles Ω} {κ ρ p : ℝ}
    (hX : ∀ i, IsStronglyProgressive F (X i))
    (hr : ∀ t ω, RegularGaps κ ρ p (realGaps (fun i => X i t ω)))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    IsStronglyProgressive F (fun t ω => integratedCovariance X t ω z w) :=
  stronglyProgressive_timeIntegral
    (covarianceDensity_isStronglyProgressive hX hr hκ hρ hz hw)

theorem regularParticleVersion_ae_integratedCovariance_eq
    {P : Measure Ω} {κ ρ p : ℝ} (x₀ : ℤ → ℝ) (X : Particles Ω)
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω))
    (hr : ∀ᵐ ω ∂P, ∀ t, RegularGaps κ ρ p (realGaps (fun i => X i t ω))) :
    ∀ᵐ ω ∂P, ∀ (t : Time) (z w : ℂ),
      integratedCovariance (regularParticleVersion κ ρ p x₀ X) t ω z w =
        integratedCovariance X t ω z w := by
  filter_upwards [regularParticleVersion_indistinguishable x₀ X hc hr] with ω he
  intro t z w
  simp only [integratedCovariance, he]

/-- All regularity and measurability clauses hold for the selected version on
the original filtration, while the source SDE and strong-solution contracts
and a common all-coordinate, all-time version equality are preserved. -/
theorem RegularDysonSolution.exists_everywhere_regular_progressive_version
    {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x₀ : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X)
    (hStrong : StrongFor P B X) (hp : 0 ≤ p)
    (h₀ : RegularGaps κ ρ p (realGaps x₀)) :
    ∃ Y : Particles Ω,
      RegularDysonSolution P F B β κ ρ p γ x₀ Y ∧ StrongFor P B Y ∧
      (∀ i, IsStronglyProgressive F (Y i)) ∧
      (∀ t ω, RegularGaps κ ρ p (realGaps (fun i => Y i t ω))) ∧
      (∀ᵐ ω ∂P, ∀ i t, Y i t ω = X i t ω) := by
  refine ⟨InfiniteDyson.regularParticleVersion κ ρ p x₀ X, hX.regularParticleVersion hp,
    hStrong.regularParticleVersion hp x₀,
    regularParticleVersion_isStronglyProgressive F hp x₀ X hX.1,
    regularParticleVersion_regular h₀ X, ?_⟩
  exact regularParticleVersion_indistinguishable x₀ X
    (hX.2.mono fun ω h => h.1)
    (hX.2.mono fun ω h t => h.2.1.regularGaps_at t)

theorem regularParticleVersion_integratedCovariance_stronglyAdapted
    {F : Filtration Time m} {X : Particles Ω} {κ ρ p : ℝ} {x₀ : ℤ → ℝ}
    (hX : ∀ i, Adapted F (X i)) (hp : 0 ≤ p)
    (h₀ : RegularGaps κ ρ p (realGaps x₀)) (hκ : 0 < κ) (hρ : 0 < ρ)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    StronglyAdapted F (fun t ω =>
      integratedCovariance (regularParticleVersion κ ρ p x₀ X) t ω z w) :=
  integratedCovariance_stronglyAdapted
    (regularParticleVersion_isStronglyProgressive F hp x₀ X hX)
    (regularParticleVersion_regular h₀ X) hκ hρ hz hw

theorem regularParticleVersion_integratedCovariance_isStronglyProgressive
    {F : Filtration Time m} {X : Particles Ω} {κ ρ p : ℝ} {x₀ : ℤ → ℝ}
    (hX : ∀ i, Adapted F (X i)) (hp : 0 ≤ p)
    (h₀ : RegularGaps κ ρ p (realGaps x₀)) (hκ : 0 < κ) (hρ : 0 < ρ)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    IsStronglyProgressive F (fun t ω =>
      integratedCovariance (regularParticleVersion κ ρ p x₀ X) t ω z w) :=
  integratedCovariance_isStronglyProgressive
    (regularParticleVersion_isStronglyProgressive F hp x₀ X hX)
    (regularParticleVersion_regular h₀ X) hκ hρ hz hw

end
end InfiniteDyson
