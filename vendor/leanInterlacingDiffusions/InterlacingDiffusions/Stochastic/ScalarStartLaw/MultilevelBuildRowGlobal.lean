module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowIntegrals
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathRows
public import InterlacingDiffusions.Stochastic.OneWallGlobalStieltjes

/-! A cofinal nested construction gives the original equation and
named regulator measures on each finite prefix of the glued row. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem exists_adapted_rowStieltjes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {K : ℝ≥0 → Ω → ℝ}
    (hKa : StronglyAdapted ℱ K)
    (hKr : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) ∧ Monotone (fun t => K t ω) ∧ K 0 ω = 0)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ R : Ω → StieltjesFunction ℝ≥0, StronglyAdapted ℱ (fun t ω => R ω t) ∧
      (∀ ω, Continuous (R ω)) ∧ (∀ ω, R ω 0 = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, R ω t = K t ω := by
  classical
  obtain ⟨N,hSub,hN,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hKr)
  let f (t : ℝ≥0) := N.piecewise (fun _ : Ω => (0 : ℝ)) (K t)
  let R (ω : Ω) := continuousMonotoneStieltjes (fun t => f t ω)
  have hReg (ω : Ω) : Continuous (fun t => f t ω) ∧ Monotone (fun t => f t ω) ∧ f 0 ω = 0 := by
    by_cases h : ω ∈ N
    · simpa only [f,piecewise_eq_of_mem _ _ _ h] using
        (show Continuous (fun _ : ℝ≥0 => (0 : ℝ)) ∧ Monotone (fun _ : ℝ≥0 => (0 : ℝ)) ∧
          (0 : ℝ) = 0 from ⟨continuous_const,monotone_const,rfl⟩)
    · have hk : Continuous (fun t => K t ω) ∧ Monotone (fun t => K t ω) ∧ K 0 ω = 0 := by
        by_contra hh
        exact h (hSub hh)
      simpa only [f,piecewise_eq_of_notMem _ _ _ h] using hk
  have hEv (ω : Ω) (t : ℝ≥0) : R ω t = f t ω :=
    continuousMonotoneStieltjes_apply_of_regular _ (hReg ω) t
  have hGood : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hN0
  refine ⟨R,?_,fun ω => continuous_continuousMonotoneStieltjes _,fun ω => continuousMonotoneStieltjes_zero _,?_⟩
  · intro t
    change StronglyMeasurable[ℱ t] (fun ω => R ω t)
    have : (fun ω => R ω t) = f t := funext (fun ω => hEv ω t)
    rw [this]
    exact stronglyMeasurable_const.piecewise (ℱ.mono bot_le _ (hNull N hN hN0)) (hKa t)
  · exact hGood.mono fun ω h t => (hEv ω t).trans (piecewise_eq_of_notMem _ _ _ h)

private def rowWallPath {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ) (i : ι) (ω : Ω) : C(ℝ≥0,ℝ) := by
  classical
  exact if h : Continuous (fun t => X t ω) then
    ⟨fun t => X t ω i,(continuous_apply i).comp h⟩ else ContinuousMap.const _ 0

private theorem rowWallPath_apply {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ) (i : ι) {ω : Ω}
    (h : Continuous (fun t => X t ω)) (t : ℝ≥0) : rowWallPath X i ω t = X t ω i := by
  simp only [rowWallPath,dite_eq_left h,ContinuousMap.coe_mk]

/-- At an exterior side without a reflecting endpoint the auxiliary
continuous wall stays a unit distance from the actual row. Real walls
take the exact supplied moving rank or fixed regular endpoint. -/
private def originalWall {Ω ι κ : Type*} (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ)
    (d : ℝ) (e : Option ℝ) (k : Option κ) (i : ι) (ω : Ω) : C(ℝ≥0,ℝ) :=
  k.elim (e.elim (rowWallPath X i ω + ContinuousMap.const _ d) (ContinuousMap.const _))
    (fun j => rowWallPath Y j ω)

private theorem originalWall_apply {Ω ι κ : Type*}
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ)
    (d : ℝ) (e : Option ℝ) (k : Option κ) (i : ι) {ω : Ω}
    (hX : Continuous (fun t => X t ω)) (hY : Continuous (fun t => Y t ω)) (t : ℝ≥0) :
    originalWall X Y d e k i ω t = k.elim (e.elim (X t ω i+d) id) (Y t ω) := by
  cases k <;> cases e <;>
    simp only [originalWall,Option.elim_none,Option.elim_some,ContinuousMap.const_apply,
      ContinuousMap.add_apply,rowWallPath_apply _ _ hX,rowWallPath_apply _ _ hY,id_eq]

private theorem originalWall_contact {Ω ι κ : Type*}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
    (d : ℝ) {e : Option ℝ} {k : Option κ} {i : ι} {ω : Ω}
    (hX : Continuous (fun t => X t ω)) (hY : Continuous (fun t => Y t ω)) (t : ℝ≥0)
    (h : MultilevelRowContact k e (Y t ω) (X t ω i)) :
    X t ω i = originalWall X Y d e k i ω t := by
  rw [originalWall_apply X Y d e k i hX hY t]
  rcases h with ⟨j,hj,h⟩ | ⟨a,hk,ha,h⟩
  · simpa only [hj,Option.elim_some] using h
  · simpa only [hk,ha,Option.elim_none,Option.elim_some,id_eq] using h

namespace MultilevelBuildRowStages

variable {Ω ι κ : Type*} [Fintype ι] [Preorder κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {D : Set ℝ} {w : InterlacingWallIndices ι κ}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {eL eU : Option ℝ}
  (S : MultilevelBuildRowStages P B hB ℱ hBa hind σ b D w ξ Y eL eU)

private theorem transfer_glued_contact
    (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) (r : Ω → ℝ≥0) (i : ι)
    (K : Ω → StieltjesFunction ℝ≥0) (R : ℕ → Ω → StieltjesFunction ℝ≥0) (k : Option κ) (e : Option ℝ)
    (hAgree : ∀ᵐ ω ∂P, ∀ j, 0 < S.clock j ω → ∀ t ≤ S.clock j ω, R j ω t = K ω t)
    (hContact : ∀ j, ∀ᵐ ω ∂P, 0 < S.clock j ω →
      ∀ᵐ t ∂(R j ω).measure.restrict (Iic (S.clock j ω)),
        MultilevelRowContact k e (Y t ω) ((S.equation j i).path t ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(K ω).measure.restrict (Iic (r ω)),
      MultilevelRowContact k e (Y t ω) (S.path t ω i) := by
  filter_upwards [hCofinal,hAgree,ae_all_iff.mpr hContact,S.patch_eq] with ω hco hg hcp hp
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff (r ω) ω).mp (hco.symm ▸ WithTop.coe_lt_top (r ω))
  have hpos : 0 < S.clock j ω := bot_le.trans_lt hj
  have hStop : Reflection.stoppedStieltjes (K ω) (r ω) = Reflection.stoppedStieltjes (R j ω) (r ω) := by
    ext t
    exact (hg j hpos _ ((min_le_right t (r ω)).trans hj.le)).symm
  rw [← Reflection.stoppedStieltjes_measure (K ω) (r ω),hStop,Reflection.stoppedStieltjes_measure]
  have hc := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hj.le) (hcp j hpos)
  filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t ht hTime
  rw [← (hp j hpos t (hTime.trans hj.le) i).1]
  exact ht

/-- Cofinality of the actual clocks yields the original equation on
every finite prefix, with the same supplied lower path, Brownian
drivers, and glued coordinate and regulator processes. -/
theorem exists_originalRowPrefix_with_wall_readout
    (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLower : ∀ e, eL = some e → ∀ x ∈ D, e ≤ x)
    (hUpper : ∀ e, eU = some e → ∀ x ∈ D, x ≤ e)
    (r : Ω → ℝ≥0) :
    ∃ Q : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU
      S.path Y S.lowerPush S.upperPush r,
      (∀ i, StronglyAdapted ℱ (fun t ω => (Q.equation i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (Q.equation i).upperPush ω t)) ∧
      (∀ᵐ ω ∂P, ∀ t i, (Q.equation i).lowerPush ω t = S.lowerPush t ω i ∧
        (Q.equation i).upperPush ω t = S.upperPush t ω i) ∧
      ∀ᵐ ω ∂P, ∀ t i,
        Q.lower i ω t = (w.lower i).elim (eL.elim (S.path t ω i - 1) id) (Y t ω) ∧
        Q.upper i ω t = (w.upper i).elim (eU.elim (S.path t ω i + 1) id) (Y t ω) := by
  let lower i ω := originalWall S.path Y (-1) eL (w.lower i) i ω
  let upper i ω := originalWall S.path Y 1 eU (w.upper i) i ω
  have hR := S.ae_global_regular hCofinal
  have hXC := hR.mono fun _ h => h.1
  have hIL : ∀ᵐ ω ∂P, ∀ t ≤ r ω,
      (∀ i k, w.lower i = some k → Y t ω k ≤ S.path t ω i) ∧
      (∀ i k, w.upper i = some k → S.path t ω i ≤ Y t ω k) ∧
      (∀ i e, w.lower i = none → eL = some e → e ≤ S.path t ω i) ∧
      (∀ i e, w.upper i = none → eU = some e → S.path t ω i ≤ e) := by
    filter_upwards [hCofinal,S.incidence_before_lifetime,S.ae_global_domain hCofinal] with ω hc hi hd t _
    have h := hi t (hc.symm ▸ WithTop.coe_lt_top t)
    exact ⟨h.1,h.2,fun i e _ he => hLower e he _ (hd t i),fun i e _ he => hUpper e he _ (hd t i)⟩
  choose L haL hCL hL0 heL using fun i =>
    exists_adapted_rowStieltjes (P := P)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (S.lowerPush_adapted t))
      (hR.mono fun _ h => (h.2 i).1) hNull
  choose U haU hCU hU0 heU using fun i =>
    exists_adapted_rowStieltjes (P := P)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (S.upperPush_adapted t))
      (hR.mono fun _ h => (h.2 i).2) hNull
  have hContactL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂(L i ω).measure.restrict (Iic (r ω)),
      MultilevelRowContact (w.lower i) eL (Y t ω) (S.path t ω i) := by
    apply S.transfer_glued_contact hCofinal r i (L i) (fun j => (S.equation j i).lowerPush)
      (w.lower i) eL _ (fun j => S.lower_contact j i)
    filter_upwards [S.patch_eq,heL i] with ω h he j hpos t ht
    exact (h j hpos t ht i).2.1.trans (he t).symm
  have hContactU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂(U i ω).measure.restrict (Iic (r ω)),
      MultilevelRowContact (w.upper i) eU (Y t ω) (S.path t ω i) := by
    apply S.transfer_glued_contact hCofinal r i (U i) (fun j => (S.equation j i).upperPush)
      (w.upper i) eU _ (fun j => S.upper_contact j i)
    filter_upwards [S.patch_eq,heU i] with ω h he j hpos t ht
    exact (h j hpos t ht i).2.2.trans (he t).symm
  let eqn (i : ι) : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b (lower i) (upper i) r := by
    have hN := S.ae_global_noise hCofinal i
    have hD := S.ae_global_drift hCofinal i
    refine {
      path := fun t ω => S.path t ω i
      noise := S.noise i
      drift := S.drift i
      lowerPush := L i
      upperPush := U i
      adapted := fun t => (continuous_apply i).comp_stronglyMeasurable (S.path_adapted t)
      continuous_path := hXC.mono fun _ hc => (continuous_apply i).comp hc
      continuous_lower := .of_forall (hCL i)
      continuous_upper := .of_forall (hCU i)
      lower_zero := .of_forall (hL0 i)
      upper_zero := .of_forall (hU0 i)
      regulator_adapted := fun t => (haL i t).sub (haU i t)
      lower_bound := ?_
      upper_bound := ?_
      lower_contact := ?_
      upper_contact := ?_
      noise_adapted := S.noise_adapted i
      noise_continuous := hN.mono fun _ hc => hc.1
      drift_adapted := S.drift_adapted i
      drift_continuous := hD.mono fun _ hc => hc.1
      drift_integrable := hD.mono fun _ hc s t => (hc.1.comp continuous_real_toNNReal).intervalIntegrable s t
      noise_prefix := hN.mono fun _ hc t _ => hc.2 t
      drift_prefix := hD.mono fun _ hc t _ => hc.2 t
      integral_equation := ?_ }
    · filter_upwards [hXC,hY,hIL] with ω hx hy hi t ht
      change originalWall S.path Y (-1) eL (w.lower i) i ω t ≤ S.path t ω i
      rw [originalWall_apply S.path Y (-1) eL (w.lower i) i hx hy t]
      cases hk : w.lower i with
      | some k => exact (hi t ht).1 i k hk
      | none =>
        rcases eL.eq_none_or_eq_some with he | ⟨e,he⟩
        · simp only [he,Option.elim_none]
          linarith
        · simpa only [he,Option.elim_none,Option.elim_some,id_eq] using (hi t ht).2.2.1 i e hk he
    · filter_upwards [hXC,hY,hIL] with ω hx hy hi t ht
      change S.path t ω i ≤ originalWall S.path Y 1 eU (w.upper i) i ω t
      rw [originalWall_apply S.path Y 1 eU (w.upper i) i hx hy t]
      cases hk : w.upper i with
      | some k => exact (hi t ht).2.1 i k hk
      | none =>
        rcases eU.eq_none_or_eq_some with he | ⟨e,he⟩
        · simp only [he,Option.elim_none]
          linarith
        · simpa only [he,Option.elim_none,Option.elim_some,id_eq] using (hi t ht).2.2.2 i e hk he
    · filter_upwards [hXC,hY,hContactL i] with ω hx hy hl
      exact hl.mono fun t h => originalWall_contact (-1) hx hy t h
    · filter_upwards [hXC,hY,hContactU i] with ω hx hy hu
      exact hu.mono fun t h => originalWall_contact 1 hx hy t h
    · filter_upwards [heL i,heU i,S.ae_global_equation hCofinal i] with ω hl hu h t _
      rw [hl t,hu t]
      exact h t
  have hPush : ∀ᵐ ω ∂P, ∀ t i, L i ω t = S.lowerPush t ω i ∧
      U i ω t = S.upperPush t ω i := by
    filter_upwards [ae_all_iff.mpr heL,ae_all_iff.mpr heU] with ω hl hu t i
    exact ⟨hl i t,hu i t⟩
  have hRead : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (eqn i).path t ω = S.path t ω i ∧
      (eqn i).lowerPush ω t = S.lowerPush t ω i ∧
      (eqn i).upperPush ω t = S.upperPush t ω i :=
    hPush.mono fun ω h t _ i => ⟨rfl,h t i⟩
  have hWalls : ∀ᵐ ω ∂P, ∀ t i,
      lower i ω t = (w.lower i).elim (eL.elim (S.path t ω i - 1) id) (Y t ω) ∧
      upper i ω t = (w.upper i).elim (eU.elim (S.path t ω i + 1) id) (Y t ω) := by
    filter_upwards [hXC,hY] with ω hx hy t i
    refine ⟨?_,?_⟩
    · simpa only [lower, sub_eq_add_neg] using
        originalWall_apply S.path Y (-1) eL (w.lower i) i hx hy t
    · simpa only [upper] using
        originalWall_apply S.path Y 1 eU (w.upper i) i hx hy t
  exact ⟨⟨lower,upper,eqn,hRead,hIL,hContactL,hContactU⟩,fun i => ⟨haL i,haU i⟩,hPush,hWalls⟩

theorem exists_originalRowPrefix_with_adaptedPushes
    (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLower : ∀ e, eL = some e → ∀ x ∈ D, e ≤ x)
    (hUpper : ∀ e, eU = some e → ∀ x ∈ D, x ≤ e)
    (r : Ω → ℝ≥0) :
    ∃ Q : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU
      S.path Y S.lowerPush S.upperPush r,
      (∀ i, StronglyAdapted ℱ (fun t ω => (Q.equation i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (Q.equation i).upperPush ω t)) ∧
      ∀ᵐ ω ∂P, ∀ t i, (Q.equation i).lowerPush ω t = S.lowerPush t ω i ∧
        (Q.equation i).upperPush ω t = S.upperPush t ω i := by
  obtain ⟨Q,ha,hp,_⟩ := S.exists_originalRowPrefix_with_wall_readout hCofinal hNull hY hLower hUpper r
  exact ⟨Q,ha,hp⟩

/-- The original equation on any finite prefix, with literal readout
of the already constructed row and regulators. -/
theorem exists_originalRowPrefix
    (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLower : ∀ e, eL = some e → ∀ x ∈ D, e ≤ x)
    (hUpper : ∀ e, eU = some e → ∀ x ∈ D, x ≤ e)
    (r : Ω → ℝ≥0) :
    Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w eL eU
      S.path Y S.lowerPush S.upperPush r) := by
  obtain ⟨Q,_⟩ := S.exists_originalRowPrefix_with_adaptedPushes hCofinal hNull hY hLower hUpper r
  exact ⟨Q⟩

end MultilevelBuildRowStages

end InterlacingDiffusions.Stochastic.ScalarStartLaw
