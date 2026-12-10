module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedRankedUpperComparison
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Same-basis agreement of original reflected coordinates on a common
closed prefix. Rank walls and reflecting endpoints give actual contact
walls. An absent side has zero push on the prefix. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u l' u' : Ω → C(ℝ≥0, ℝ)}
  {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {r r' : Ω → ℝ≥0}

private def continuousVersion (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(ℝ≥0, ℝ) := by
  classical
  exact if h : Continuous (fun t => X t ω) then ⟨fun t => X t ω, h⟩ else ContinuousMap.const _ 0

private theorem continuousVersion_eq {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : Continuous (fun t => X t ω)) (t : ℝ≥0) : continuousVersion X ω t = X t ω := by
  simp [continuousVersion, h]

/-- Optional physical walls and Stieltjes contact on the stated prefix. -/
structure PhysicalCoordinateContact
    (X : ℝ≥0 → Ω → ℝ) (K L : Ω → StieltjesFunction ℝ≥0) (r : Ω → ℝ≥0)
    (lo hi : Option (Ω → C(ℝ≥0, ℝ))) : Prop where
  lower_bound : ∀ f, lo = some f → ∀ᵐ ω ∂P, ∀ t ≤ r ω, f ω t ≤ X t ω
  upper_bound : ∀ f, hi = some f → ∀ᵐ ω ∂P, ∀ t ≤ r ω, X t ω ≤ f ω t
  lower_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(K ω).measure.restrict (Iic (r ω)),
    ∃ f, lo = some f ∧ X t ω = f ω t
  upper_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(L ω).measure.restrict (Iic (r ω)),
    ∃ f, hi = some f ∧ X t ω = f ω t

omit [IsProbabilityMeasure P] in
/-- Physical contact restricts to any smaller closed prefix and transports
along equality of the selected physical walls there. -/
theorem PhysicalCoordinateContact.restrict_reframe
    {X : ℝ≥0 → Ω → ℝ} {K L : Ω → StieltjesFunction ℝ≥0}
    {lo hi lo' hi' : Option (Ω → C(ℝ≥0, ℝ))} {v : Ω → ℝ≥0}
    (H : PhysicalCoordinateContact (P := P) X K L r lo hi)
    (hv : ∀ᵐ ω ∂P, v ω ≤ r ω)
    (hl : Option.Rel (fun f g => ∀ᵐ ω ∂P, ∀ t ≤ v ω, f ω t = g ω t) lo lo')
    (hu : Option.Rel (fun f g => ∀ᵐ ω ∂P, ∀ t ≤ v ω, f ω t = g ω t) hi hi') :
    PhysicalCoordinateContact (P := P) X K L v lo' hi' := by
  constructor
  · intro g hg
    cases hl with
    | none => cases hg
    | some h =>
      cases hg
      filter_upwards [H.lower_bound _ rfl, hv, h] with ω hb hv hw t ht
      rw [← hw t ht]
      exact hb t (ht.trans hv)
  · intro g hg
    cases hu with
    | none => cases hg
    | some h =>
      cases hg
      filter_upwards [H.upper_bound _ rfl, hv, h] with ω hb hv hw t ht
      rw [← hw t ht]
      exact hb t (ht.trans hv)
  · cases hl with
    | none =>
      filter_upwards [H.lower_contact, hv] with ω hc hv
      exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hv) hc
    | some h =>
      filter_upwards [H.lower_contact, hv, h] with ω hc hv hw
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hv) hc
      filter_upwards [hc', ae_restrict_mem measurableSet_Iic] with t hc ht
      obtain ⟨f, hf, he⟩ := hc
      cases hf
      exact ⟨_, rfl, he.trans (hw t ht)⟩
  · cases hu with
    | none =>
      filter_upwards [H.upper_contact, hv] with ω hc hv
      exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hv) hc
    | some h =>
      filter_upwards [H.upper_contact, hv, h] with ω hc hv hw
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hv) hc
      filter_upwards [hc', ae_restrict_mem measurableSet_Iic] with t hc ht
      obtain ⟨f, hf, he⟩ := hc
      cases hf
      exact ⟨_, rfl, he.trans (hw t ht)⟩

/-- Uniqueness of positions and both original pushes on a common closed
exit prefix, even when either equation presented an absent side through
a different auxiliary wall. -/
theorem predeath_coordinate_agreement
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u r)
    (R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l' u' r')
    (hSr : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ r ω)
    (hRr : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ r' ω)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {lo hi : Option (Ω → C(ℝ≥0, ℝ))}
    (hS : PhysicalCoordinateContact (P := P) S.path S.lowerPush S.upperPush
      (boundedClosedExitTime q T) lo hi)
    (hR : PhysicalCoordinateContact (P := P) R.path R.lowerPush R.upperPush
      (boundedClosedExitTime q T) lo hi)
    (hsep : ∀ f g, lo = some f → hi = some g →
      ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, f ω t < g ω t)
    {D : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, S.path t ω ∈ D)
    (hRD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, R.path t ω ∈ D)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D) (h₀ : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      S.path t ω = R.path t ω ∧
        S.lowerPush ω t = R.lowerPush ω t ∧ S.upperPush ω t = R.upperPush ω t := by
  let v := boundedClosedExitTime q T
  let lower : Ω → C(ℝ≥0, ℝ) :=
    lo.getD (continuousVersion (fun t ω => min (S.path t ω) (R.path t ω) - 1))
  let upper : Ω → C(ℝ≥0, ℝ) :=
    hi.getD (continuousVersion (fun t ω => max (S.path t ω) (R.path t ω) + 1))
  have hLowerNone (he : lo = none) : ∀ᵐ ω ∂P, ∀ t,
      lower ω t < S.path t ω ∧ lower ω t < R.path t ω := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr t
    have hEval : lower ω t = min (S.path t ω) (R.path t ω) - 1 := by
      simp only [lower, he, Option.getD_none]
      exact continuousVersion_eq ((hs.min hr).sub continuous_const) t
    rw [hEval]
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
      (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)⟩
  have hUpperNone (he : hi = none) : ∀ᵐ ω ∂P, ∀ t,
      S.path t ω < upper ω t ∧ R.path t ω < upper ω t := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr t
    have hEval : upper ω t = max (S.path t ω) (R.path t ω) + 1 := by
      simp only [upper, he, Option.getD_none]
      exact continuousVersion_eq ((hs.max hr).add continuous_const) t
    rw [hEval]
    exact ⟨(le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one),
      (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hLower : ∀ᵐ ω ∂P, ∀ t ≤ v ω, lower ω t ≤ S.path t ω ∧ lower ω t ≤ R.path t ω := by
    cases h : lo with
    | none => exact (hLowerNone h).mono fun _ hab t _ => ⟨(hab t).1.le, (hab t).2.le⟩
    | some f =>
      filter_upwards [hS.lower_bound f h, hR.lower_bound f h] with ω hs hr t ht
      simpa only [lower, h, Option.getD_some] using And.intro (hs t ht) (hr t ht)
  have hUpper : ∀ᵐ ω ∂P, ∀ t ≤ v ω, S.path t ω ≤ upper ω t ∧ R.path t ω ≤ upper ω t := by
    cases h : hi with
    | none => exact (hUpperNone h).mono fun _ hab t _ => ⟨(hab t).1.le, (hab t).2.le⟩
    | some f =>
      filter_upwards [hS.upper_bound f h, hR.upper_bound f h] with ω hs hr t ht
      simpa only [upper, h, Option.getD_some] using And.intro (hs t ht) (hr t ht)
  have hSep : ∀ᵐ ω ∂P, ∀ t ≤ v ω, lower ω t < upper ω t := by
    cases hl : lo with
    | none =>
      filter_upwards [hLowerNone hl, hUpper] with ω hs hr t ht
      exact (hs t).1.trans_le (hr t ht).1
    | some f =>
      cases hu : hi with
      | none =>
        filter_upwards [hLower, hUpperNone hu] with ω hs hr t ht
        exact (hs t ht).1.trans_lt (hr t).1
      | some g => simpa only [lower, upper, hl, hu, Option.getD_some] using hsep f g hl hu
  let S' := S.restrictPrefixWithSupport v hSr lower upper
    (hLower.mono fun _ h t ht => (h t ht).1) (hUpper.mono fun _ h t ht => (h t ht).1)
    (hS.lower_contact.mono fun ω h => h.mono fun t ⟨f, hf, he⟩ => by
      simpa only [lower, hf, Option.getD_some] using he)
    (hS.upper_contact.mono fun ω h => h.mono fun t ⟨f, hf, he⟩ => by
      simpa only [upper, hf, Option.getD_some] using he)
  let R' := R.restrictPrefixWithSupport v hRr lower upper
    (hLower.mono fun _ h t ht => (h t ht).2) (hUpper.mono fun _ h t ht => (h t ht).2)
    (hR.lower_contact.mono fun ω h => h.mono fun t ⟨f, hf, he⟩ => by
      simpa only [lower, hf, Option.getD_some] using he)
    (hR.upper_contact.mono fun ω h => h.mono fun t ⟨f, hf, he⟩ => by
      simpa only [upper, hf, Option.getD_some] using he)
  exact S'.path_push_unique_of_contact R' hqa hqc hρ K hnoise hSD hRD L hb h₀ hSep

end InterlacingDiffusions.Stochastic.ScalarStartLaw
