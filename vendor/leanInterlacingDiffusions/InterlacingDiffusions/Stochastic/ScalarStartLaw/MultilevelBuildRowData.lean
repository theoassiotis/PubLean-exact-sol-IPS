module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! Shared stage data for constructing an upper row over a supplied
lower path on the original filtered Brownian basis. A zero clock marks an
initial point outside that compact stage. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A real contact wall is either the named moving rank or the indicated
regular physical endpoint at an exterior slot. -/
def MultilevelRowContact {κ : Type*} (index : Option κ) (endpoint : Option ℝ)
    (y : κ → ℝ) (x : ℝ) : Prop :=
  (∃ k, index = some k ∧ x = y k) ∨
    (∃ e, index = none ∧ endpoint = some e ∧ x = e)

/-- The actual coordinate equations share each stopping prefix. The
agreement of individual pushes is on the common positive prefix and uses
the same original Brownian basis. -/
structure MultilevelBuildRowStages {Ω ι κ : Type*} [Fintype ι] [LT κ]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (D : Set ℝ) (w : InterlacingWallIndices ι κ)
    (ξ : Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ)
    (physicalLower physicalUpper : Option ℝ) where
  clock : ℕ → Ω → ℝ≥0
  clock_stop : ∀ j, IsStoppingTime ℱ (fun ω => (clock j ω : WithTop ℝ≥0))
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω)
  lower : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  upper : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  equation : ∀ j i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lower j i) (upper j i) (clock j)
  initial : ∀ j, ∀ᵐ ω ∂P, 0 < clock j ω → ∀ i, (equation j i).path 0 ω = ξ ω i
  lower_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (equation j i).lowerPush ω t)
  upper_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (equation j i).upperPush ω t)
  overlap : ∀ j m, ∀ᵐ ω ∂P, 0 < clock j ω → 0 < clock m ω → ∀ t ≤ min (clock j ω) (clock m ω), ∀ i,
    (equation j i).path t ω = (equation m i).path t ω ∧
    (equation j i).lowerPush ω t = (equation m i).lowerPush ω t ∧
    (equation j i).upperPush ω t = (equation m i).upperPush ω t
  domain : ∀ j, ∀ᵐ ω ∂P, 0 < clock j ω → ∀ t ≤ clock j ω, ∀ i, (equation j i).path t ω ∈ D
  incidence : ∀ j, ∀ᵐ ω ∂P, 0 < clock j ω → ∀ t ≤ clock j ω,
    (∀ i k, w.lower i = some k → Y t ω k ≤ (equation j i).path t ω) ∧
    (∀ i k, w.upper i = some k → (equation j i).path t ω ≤ Y t ω k)
  lower_contact : ∀ j i, ∀ᵐ ω ∂P, 0 < clock j ω →
    ∀ᵐ t ∂((equation j i).lowerPush ω).measure.restrict (Iic (clock j ω)),
      MultilevelRowContact (w.lower i) physicalLower (Y t ω) ((equation j i).path t ω)
  upper_contact : ∀ j i, ∀ᵐ ω ∂P, 0 < clock j ω →
    ∀ᵐ t ∂((equation j i).upperPush ω).measure.restrict (Iic (clock j ω)),
      MultilevelRowContact (w.upper i) physicalUpper (Y t ω) ((equation j i).path t ω)

namespace MultilevelBuildRowStages

variable {Ω ι κ : Type*} [Fintype ι] [LT κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {D : Set ℝ} {w : InterlacingWallIndices ι κ}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {eL eU : Option ℝ}
  (S : MultilevelBuildRowStages P B hB ℱ hBa hind σ b D w ξ Y eL eU)

def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (S.clock j ω : WithTop ℝ≥0)

theorem lifetime_isStoppingTime : IsStoppingTime ℱ S.lifetime := by
  intro t
  change MeasurableSet[ℱ t] {ω | (⨆ j, (S.clock j ω : WithTop ℝ≥0)) ≤ (t : WithTop ℝ≥0)}
  simpa only [iSup_le_iff,ofPred_forall] using MeasurableSet.iInter (fun j => S.clock_stop j t)

theorem lt_lifetime_iff (t : ℝ≥0) (ω : Ω) :
    (t : WithTop ℝ≥0) < S.lifetime ω ↔ ∃ j, t < S.clock j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

def path (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j => (S.equation j i).path) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j t ω => (S.equation j i).lowerPush ω t) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j t ω => (S.equation j i).upperPush ω t) t ω

theorem path_adapted : StronglyAdapted ℱ S.path := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => (S.equation j i).adapted) t).measurable).stronglyMeasurable

theorem lowerPush_adapted : StronglyAdapted ℱ S.lowerPush := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => S.lower_adapted j i) t).measurable).stronglyMeasurable

theorem upperPush_adapted : StronglyAdapted ℱ S.upperPush := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => S.upper_adapted j i) t).measurable).stronglyMeasurable

/-- Positive compact prefixes of the actual upper row and its two pushes
agree with the common all-prefix patch. -/
theorem patch_eq : ∀ᵐ ω ∂P, ∀ j, 0 < S.clock j ω → ∀ t ≤ S.clock j ω, ∀ i,
    (S.equation j i).path t ω = S.path t ω i ∧
    (S.equation j i).lowerPush ω t = S.lowerPush t ω i ∧
    (S.equation j i).upperPush ω t = S.upperPush t ω i := by
  filter_upwards [S.clock_mono,ae_all_iff.mpr fun j => ae_all_iff.mpr (S.overlap j)] with ω hm h j hj t ht i
  have hEq : ∀ᶠ m : ℕ in atTop,
      (S.equation j i).path t ω = (S.equation m i).path t ω ∧
      (S.equation j i).lowerPush ω t = (S.equation m i).lowerPush ω t ∧
      (S.equation j i).upperPush ω t = (S.equation m i).upperPush ω t := by
    filter_upwards [eventually_ge_atTop j] with m hjm
    exact h j m hj (hj.trans_le (hm hjm)) t (le_min ht (ht.trans (hm hjm))) i
  constructor
  · change _ = limsup (fun m => (S.equation m i).path t ω) atTop
    rw [limsup_congr (hEq.mono fun _ h => h.1.symm),limsup_const]
  constructor
  · change _ = limsup (fun m => (S.equation m i).lowerPush ω t) atTop
    rw [limsup_congr (hEq.mono fun _ h => h.2.1.symm),limsup_const]
  · change _ = limsup (fun m => (S.equation m i).upperPush ω t) atTop
    rw [limsup_congr (hEq.mono fun _ h => h.2.2.symm),limsup_const]

theorem path_initial (hLife : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < S.lifetime ω) :
    S.path 0 =ᵐ[P] ξ := by
  filter_upwards [hLife,S.patch_eq,ae_all_iff.mpr S.initial] with ω hl hp h0
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff 0 ω).mp hl
  funext i
  exact (hp j hj 0 hj.le i).1.symm.trans (h0 j hj i)

theorem domain_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
    ∀ i, S.path t ω i ∈ D := by
  filter_upwards [S.patch_eq,ae_all_iff.mpr S.domain] with ω hp h t ht i
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff t ω).mp ht
  have hj₀ : 0 < S.clock j ω := bot_le.trans_lt hj
  rw [← (hp j hj₀ t hj.le i).1]
  exact h j hj₀ t hj.le i

theorem incidence_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
    (∀ i k, w.lower i = some k → Y t ω k ≤ S.path t ω i) ∧
    (∀ i k, w.upper i = some k → S.path t ω i ≤ Y t ω k) := by
  filter_upwards [S.patch_eq,ae_all_iff.mpr S.incidence] with ω hp h t ht
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff t ω).mp ht
  have hj₀ : 0 < S.clock j ω := bot_le.trans_lt hj
  have he : (fun i => (S.equation j i).path t ω) = S.path t ω :=
    funext fun i => (hp j hj₀ t hj.le i).1
  simpa only [← he] using h j hj₀ t hj.le

theorem regular_before_lifetime : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < S.lifetime ω →
    ContinuousOn (fun t => S.path t ω) (Iic T) ∧
    ContinuousOn (fun t => S.lowerPush t ω) (Iic T) ∧
    ContinuousOn (fun t => S.upperPush t ω) (Iic T) ∧
    (∀ i, MonotoneOn (fun t => S.lowerPush t ω i) (Iic T)) ∧
    (∀ i, MonotoneOn (fun t => S.upperPush t ω i) (Iic T)) := by
  filter_upwards [S.patch_eq,ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
    (S.equation j i).continuous_path.and
      ((S.equation j i).continuous_lower.and (S.equation j i).continuous_upper)] with ω hp hr T ht
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff T ω).mp ht
  have h : 0 < S.clock j ω := bot_le.trans_lt hj
  have he (s : ℝ≥0) (hs : s ∈ Iic T) (i : ι) := hp j h s (hs.trans hj.le) i
  refine ⟨continuousOn_pi.mpr ?_,continuousOn_pi.mpr ?_,continuousOn_pi.mpr ?_,?_,?_⟩
  · intro i
    exact (hr j i).1.continuousOn.congr (fun s hs => (he s hs i).1.symm)
  · intro i
    exact (hr j i).2.1.continuousOn.congr (fun s hs => (he s hs i).2.1.symm)
  · intro i
    exact (hr j i).2.2.continuousOn.congr (fun s hs => (he s hs i).2.2.symm)
  · intro i s hs t ht hst
    change S.lowerPush s ω i ≤ S.lowerPush t ω i
    rw [← (he s hs i).2.1,← (he t ht i).2.1]
    exact ((S.equation j i).lowerPush ω).mono hst
  · intro i s hs t ht hst
    change S.upperPush s ω i ≤ S.upperPush t ω i
    rw [← (he s hs i).2.2,← (he t ht i).2.2]
    exact ((S.equation j i).upperPush ω).mono hst

end MultilevelBuildRowStages

end InterlacingDiffusions.Stochastic.ScalarStartLaw
