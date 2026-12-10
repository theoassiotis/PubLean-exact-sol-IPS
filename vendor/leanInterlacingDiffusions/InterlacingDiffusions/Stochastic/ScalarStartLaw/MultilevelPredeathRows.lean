module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathCoordinate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowData
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Interpret the actual rank incidence and named Stieltjes contact
of an original row on a closed stopping prefix. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω ι κ : Type*} [Preorder κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {eL eU : Option ℝ} {r r' : Ω → ℝ≥0}
  {X X' : ℝ≥0 → Ω → ι → ℝ} {Y Y' : ℝ≥0 → Ω → κ → ℝ}
  {LP UP LP' UP' : ℝ≥0 → Ω → ι → ℝ}

/-- The original equations (32) on a closed prefix. The two named
regulators and their actual Stieltjes contact are part of the data. -/
structure MultilevelOriginalRowPrefix
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (w : InterlacingWallIndices ι κ) (eL eU : Option ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ)
    (LP UP : ℝ≥0 → Ω → ι → ℝ) (r : Ω → ℝ≥0) where
  lower : ι → Ω → C(ℝ≥0, ℝ)
  upper : ι → Ω → C(ℝ≥0, ℝ)
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lower i) (upper i) r
  readout : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i,
    (equation i).path t ω = X t ω i ∧ (equation i).lowerPush ω t = LP t ω i ∧
      (equation i).upperPush ω t = UP t ω i
  incidence : ∀ᵐ ω ∂P, ∀ t ≤ r ω,
    (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
    (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) ∧
    (∀ i e, w.lower i = none → eL = some e → e ≤ X t ω i) ∧
    (∀ i e, w.upper i = none → eU = some e → X t ω i ≤ e)
  lower_contact : ∀ i, ∀ᵐ ω ∂P,
    ∀ᵐ t ∂((equation i).lowerPush ω).measure.restrict (Iic (r ω)),
      MultilevelRowContact (w.lower i) eL (Y t ω) (X t ω i)
  upper_contact : ∀ i, ∀ᵐ ω ∂P,
    ∀ᵐ t ∂((equation i).upperPush ω).measure.restrict (Iic (r ω)),
      MultilevelRowContact (w.upper i) eU (Y t ω) (X t ω i)

private def rankWallPath (Y : ℝ≥0 → Ω → κ → ℝ) (k : κ) (ω : Ω) : C(ℝ≥0, ℝ) := by
  classical
  exact if h : Continuous (fun t => Y t ω) then
    ⟨fun t => Y t ω k, (continuous_apply k).comp h⟩ else ContinuousMap.const _ 0

private theorem rankWallPath_eval {ω : Ω} (h : Continuous (fun t => Y t ω)) (k : κ) (t : ℝ≥0) :
    rankWallPath Y k ω t = Y t ω k := by
  classical
  unfold rankWallPath
  rw [dite_eq_left h]
  rfl

private def physicalRankWall (Y : ℝ≥0 → Ω → κ → ℝ) (q : Option κ) (e : Option ℝ) :
    Option (Ω → C(ℝ≥0, ℝ)) :=
  match q with
  | some k => some (rankWallPath Y k)
  | none => e.map (fun a _ => ContinuousMap.const _ a)

private theorem physicalRankWall_ae_rel
    (q : Option κ) (e : Option ℝ) (v : Ω → ℝ≥0)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY' : ∀ᵐ ω ∂P, Continuous (fun t => Y' t ω))
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ v ω, Y t ω = Y' t ω) :
    Option.Rel (fun f g => ∀ᵐ ω ∂P, ∀ t ≤ v ω, f ω t = g ω t)
      (physicalRankWall Y q e) (physicalRankWall Y' q e) := by
  cases q with
  | none =>
    cases e
    · exact .none
    · exact .some (Eventually.of_forall fun _ _ _ => rfl)
  | some k =>
    refine .some ?_
    filter_upwards [hY, hY', heq] with ω h h' he t ht
    rw [rankWallPath_eval h, rankWallPath_eval h', he t ht]

private theorem ae_physicalRankWalls_separated
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hStrict : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω))
    (hLower : ∀ a, eL = some a → ∀ᵐ ω ∂P, ∀ t k, a < Y t ω k)
    (hUpper : ∀ a, eU = some a → ∀ᵐ ω ∂P, ∀ t k, Y t ω k < a)
    (hFixed : ∀ a b, eL = some a → eU = some b → a < b) (i : ι)
    (f g : Ω → C(ℝ≥0, ℝ))
    (hl : physicalRankWall Y (w.lower i) eL = some f)
    (hu : physicalRankWall Y (w.upper i) eU = some g) :
    ∀ᵐ ω ∂P, ∀ t, f ω t < g ω t := by
  cases hL : w.lower i <;> cases hU : w.upper i
  · cases hEL : eL <;> cases hEU : eU <;>
      simp only [physicalRankWall, hL, hU, hEL, hEU, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at hl hu
    subst f
    subst g
    exact Eventually.of_forall fun _ _ => hFixed _ _ hEL hEU
  · rename_i k
    cases hEL : eL <;>
      simp only [physicalRankWall, hL, hU, hEL, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at hl hu
    subst f
    subst g
    filter_upwards [hY, hLower _ hEL] with ω hc hb t
    rw [rankWallPath_eval hc]
    exact hb t k
  · rename_i k
    cases hEU : eU <;>
      simp only [physicalRankWall, hL, hU, hEU, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at hl hu
    subst f
    subst g
    filter_upwards [hY, hUpper _ hEU] with ω hc hb t
    rw [rankWallPath_eval hc]
    exact hb t k
  · rename_i j k
    simp only [physicalRankWall, hL, hU, Option.some.injEq] at hl hu
    subst f
    subst g
    filter_upwards [hY, hStrict] with ω hc hs t
    rw [rankWallPath_eval hc, rankWallPath_eval hc]
    exact hs t (w.ordered i j k hL hU)

private theorem rankWall_lower_bound (Y : ℝ≥0 → Ω → κ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (k : Option κ) (e : Option ℝ) (f : Ω → C(ℝ≥0, ℝ))
    (hf : physicalRankWall Y k e = some f)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hRank : ∀ j, k = some j → ∀ᵐ ω ∂P, ∀ t ≤ r ω, Y t ω j ≤ X t ω)
    (hEnd : ∀ a, k = none → e = some a → ∀ᵐ ω ∂P, ∀ t ≤ r ω, a ≤ X t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ r ω, f ω t ≤ X t ω := by
  cases hk : k with
  | some j =>
    simp only [physicalRankWall,hk,Option.some.injEq] at hf
    subst f
    filter_upwards [hY,hRank j hk] with ω hc h t ht
    rw [rankWallPath_eval hc]
    exact h t ht
  | none =>
    cases he : e <;> simp only [physicalRankWall,hk,he,Option.map_none,Option.map_some,
      reduceCtorEq,Option.some.injEq] at hf
    subst f
    exact hEnd _ hk he

private theorem rankWall_upper_bound (Y : ℝ≥0 → Ω → κ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (k : Option κ) (e : Option ℝ) (f : Ω → C(ℝ≥0, ℝ))
    (hf : physicalRankWall Y k e = some f)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hRank : ∀ j, k = some j → ∀ᵐ ω ∂P, ∀ t ≤ r ω, X t ω ≤ Y t ω j)
    (hEnd : ∀ a, k = none → e = some a → ∀ᵐ ω ∂P, ∀ t ≤ r ω, X t ω ≤ a) :
    ∀ᵐ ω ∂P, ∀ t ≤ r ω, X t ω ≤ f ω t := by
  cases hk : k with
  | some j =>
    simp only [physicalRankWall,hk,Option.some.injEq] at hf
    subst f
    filter_upwards [hY,hRank j hk] with ω hc h t ht
    rw [rankWallPath_eval hc]
    exact h t ht
  | none =>
    cases he : e <;> simp only [physicalRankWall,hk,he,Option.map_none,Option.map_some,
      reduceCtorEq,Option.some.injEq] at hf
    subst f
    exact hEnd _ hk he

private theorem exists_physicalRankWall_contact {ω : Ω} {t : ℝ≥0} {x : ℝ}
    (hY : Continuous (fun t => Y t ω)) {k : Option κ} {e : Option ℝ}
    (h : MultilevelRowContact k e (Y t ω) x) :
    ∃ f, physicalRankWall Y k e = some f ∧ x = f ω t := by
  rcases h with ⟨j, rfl, h⟩ | ⟨a, rfl, rfl, h⟩
  · exact ⟨_, rfl, h.trans (rankWallPath_eval hY j t).symm⟩
  · exact ⟨_, rfl, h⟩

private theorem MultilevelOriginalRowPrefix.physicalContact
    (S : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU X Y LP UP r)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (i : ι) :
    let U := S.equation i
    PhysicalCoordinateContact (P := P) U.path U.lowerPush U.upperPush r
      (physicalRankWall Y (w.lower i) eL) (physicalRankWall Y (w.upper i) eU) := by
  intro U
  constructor
  · intro f hf
    apply rankWall_lower_bound Y U.path (w.lower i) eL f hf hY
    · intro j hj
      filter_upwards [S.incidence,S.readout] with ω h hc t ht
      rw [(hc t ht i).1]
      exact (h t ht).1 i j hj
    · intro a hi ha
      filter_upwards [S.incidence,S.readout] with ω h hc t ht
      rw [(hc t ht i).1]
      exact (h t ht).2.2.1 i a hi ha
  · intro f hf
    apply rankWall_upper_bound Y U.path (w.upper i) eU f hf hY
    · intro j hj
      filter_upwards [S.incidence,S.readout] with ω h hc t ht
      rw [(hc t ht i).1]
      exact (h t ht).2.1 i j hj
    · intro a hi ha
      filter_upwards [S.incidence,S.readout] with ω h hc t ht
      rw [(hc t ht i).1]
      exact (h t ht).2.2.2 i a hi ha
  · filter_upwards [hY,S.lower_contact i,S.readout] with ω hy h hc
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [(hc t ht i).1]
    exact exists_physicalRankWall_contact hy h
  · filter_upwards [hY,S.upper_contact i,S.readout] with ω hy h hc
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [(hc t ht i).1]
    exact exists_physicalRankWall_contact hy h

/-- Once the preceding row has been identified on a common closed
prefix, compare the entire next row and its two original pushes. -/
theorem MultilevelOriginalRowPrefix.agreement [Countable ι]
    (S : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU X Y LP UP r)
    (R : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU X' Y' LP' UP' r')
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hSr : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ r ω)
    (hRr : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ r' ω)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY' : ∀ᵐ ω ∂P, Continuous (fun t => Y' t ω))
    (hEqY : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, Y t ω = Y' t ω)
    (hStrict : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y' t ω))
    (hLower : ∀ a, eL = some a → ∀ᵐ ω ∂P, ∀ t k, a < Y' t ω k)
    (hUpper : ∀ a, eU = some a → ∀ᵐ ω ∂P, ∀ t k, Y' t ω k < a)
    (hFixed : ∀ a b, eL = some a → eU = some b → a < b)
    {D : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, ∀ i, X t ω i ∈ D)
    (hRD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, ∀ i, X' t ω i ∈ D)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D) (h₀ : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      X t ω = X' t ω ∧ LP t ω = LP' t ω ∧ UP t ω = UP' t ω := by
  let v := boundedClosedExitTime q T
  have hCoord (i : ι) :
      ∀ᵐ ω ∂P, ∀ t ≤ v ω, (S.equation i).path t ω = (R.equation i).path t ω ∧
        (S.equation i).lowerPush ω t = (R.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (R.equation i).upperPush ω t := by
    have hSrD : ∀ᵐ ω ∂P, ∀ t ≤ v ω, (S.equation i).path t ω ∈ D := by
      filter_upwards [S.readout,hSr,hSD] with ω hs hv hd t ht
      exact (hs t (ht.trans hv) i).1 ▸ hd t ht i
    have hRrD : ∀ᵐ ω ∂P, ∀ t ≤ v ω, (R.equation i).path t ω ∈ D := by
      filter_upwards [R.readout,hRr,hRD] with ω hr hv hd t ht
      exact (hr t (ht.trans hv) i).1 ▸ hd t ht i
    have hInit : (S.equation i).path 0 =ᵐ[P] (R.equation i).path 0 := by
      filter_upwards [S.readout,R.readout,h₀] with ω hs hr hi
      exact (hs 0 bot_le i).1.trans ((congrFun hi i).trans (hr 0 bot_le i).1.symm)
    have hSC := (S.physicalContact hY i).restrict_reframe hSr
      (physicalRankWall_ae_rel (w.lower i) eL v hY hY' hEqY)
      (physicalRankWall_ae_rel (w.upper i) eU v hY hY' hEqY)
    have hRC := (R.physicalContact hY' i).restrict_reframe hRr
      (physicalRankWall_ae_rel (w.lower i) eL v hY' hY' (Eventually.of_forall fun _ _ _ => rfl))
      (physicalRankWall_ae_rel (w.upper i) eU v hY' hY' (Eventually.of_forall fun _ _ _ => rfl))
    exact predeath_coordinate_agreement (S.equation i) (R.equation i) hSr hRr hqa hqc hSC hRC
      (fun f g hl hu => (ae_physicalRankWalls_separated (w := w) hY' hStrict hLower hUpper hFixed i
        f g hl hu).mono fun _ h t _ => h t)
      hρ K hnoise hSrD hRrD L hb hInit
  filter_upwards [ae_all_iff.mpr hCoord,S.readout,R.readout,hSr,hRr] with ω he hs hr hvs hvr t ht
  have h (i : ι) := he i t ht
  have hS (i : ι) := hs t (ht.trans hvs) i
  have hR (i : ι) := hr t (ht.trans hvr) i
  exact ⟨funext fun i => (hS i).1.symm.trans ((h i).1.trans (hR i).1),
    funext fun i => (hS i).2.1.symm.trans ((h i).2.1.trans (hR i).2.1),
    funext fun i => (hS i).2.2.symm.trans ((h i).2.2.trans (hR i).2.2)⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
