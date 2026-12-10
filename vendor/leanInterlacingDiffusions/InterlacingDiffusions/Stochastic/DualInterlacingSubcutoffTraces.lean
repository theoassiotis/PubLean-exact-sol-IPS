module

public import InterlacingDiffusions.Stochastic.DualInterlacingClockLimits

/-! Y traces at narrower joint cutoffs. The additional cutoff may come from
the reflected row. Only its upper bound by the genuine Y stage and its
convergence time enter these results. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (x i)}
  (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))
  (δ : ℕ → ℝ)

theorem path_continuousAt_before_coordinate_lifetimes :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ContinuousAt (fun r => path F r ω) u := by
  filter_upwards [physicalClock_covers_before_lifetimes F,path_eq_raw_on_common_prefix F]
    with ω hc hp u hu
  obtain ⟨m,hm⟩ := (hc u).mp hu
  apply ((raw_continuous F m ω).continuousAt).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hm] with s hs
  exact hp m s hs.le

theorem tendsto_raw_of_live_coordinate_subcutoff :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F (δ j) j ω) →
      Tendsto r atTop (𝓝 u) →
      Tendsto (fun j => raw F j (r j) ω) atTop (𝓝 (path F u ω)) := by
  filter_upwards [path_continuousAt_before_coordinate_lifetimes F,path_eq_raw_on_common_prefix F]
    with ω hc hp u hu r hr hT
  apply ((hc u hu).tendsto.comp hT).congr'
  exact Eventually.of_forall fun j => hp j (r j) ((hr j).trans (stageClock_le_physical F _ j ω))

theorem eventually_compact_range_of_live_coordinate_subcutoff :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F (δ j) j ω) →
      Tendsto r atTop (𝓝 u) →
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ᶠ j : ℕ in atTop, ∀ i, raw F j (r j) ω i ∈ K := by
  filter_upwards [physicalClock_covers_before_lifetimes F,path_eq_raw_on_common_prefix F]
    with ω hCov hp u hu r hr hT
  obtain ⟨m,hm⟩ := (hCov u).mp hu
  let K := ⋃ i : Fin (n+1), Icc ((E i).lower m) ((E i).upper m)
  refine ⟨K,isCompact_iUnion fun _ => isCompact_Icc,?_,?_⟩
  · exact iUnion_subset fun i => (E i).inside m
  · filter_upwards [hT.eventually (Iio_mem_nhds hm)] with j hj i
    have he : raw F j (r j) ω = raw F m (r j) ω :=
      (hp j (r j) ((hr j).trans (stageClock_le_physical F _ j ω))).symm.trans (hp m (r j) hj.le)
    rw [he]
    apply mem_iUnion.mpr
    refine ⟨i,((F i).prefix_data m).prefix_bounds (scalarInteriorHorizon_pos m)
      ((E i).lower_initial m) ((E i).upper_initial m) ω ?_⟩
    exact hj.le.trans (physicalClock_le F m ω i)

variable (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc)

include hδ hδ0 hinit in
theorem tendsto_gap_zero_at_interior_death_of_subcutoff :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime F δ ω = (u : WithTop ℝ≥0) →
      (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F (δ j) j ω) →
      Tendsto r atTop (𝓝 u) →
      ∃ i k : Fin (n+1), i ≠ k ∧
        Tendsto (fun j => dist (raw F j (r j) ω i) (raw F j (r j) ω k)) atTop (𝓝 0) := by
  filter_upwards [tendsto_raw_of_live_coordinate_subcutoff F δ,
    not_injective_at_interior_death F δ hδ hδ0 hinit] with ω hraw hn u hu hphys r hr hT
  obtain ⟨i,k,hEq,hne⟩ := Function.not_injective_iff.mp (hn u hu hphys)
  refine ⟨i,k,hne,?_⟩
  have hC : Continuous (fun z : Fin (n+1) → ℝ => dist (z i) (z k)) :=
    (continuous_apply i).dist (continuous_apply k)
  have h := (hC.tendsto (path F u ω)).comp (hraw u hphys r hr hT)
  simpa only [Function.comp_def,hEq,dist_self] using h

include hδ hδ0 hinit in
theorem tendsto_coordinate_endpoint_at_physical_death_of_subcutoff
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime F δ ω = (u : WithTop ℝ≥0) →
      ∀ i, (F i).lifetime ω = (u : WithTop ℝ≥0) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F (δ j) j ω) →
      Tendsto r atTop (𝓝 u) →
      Tendsto (fun j => (raw F j (r j) ω i : EReal)) atTop (𝓝 ((F i).endpoint ω)) := by
  filter_upwards [stageClock_strict_lt_lifetime F δ hδ hδ0 hinit,path_eq_raw_on_common_prefix F,
    ae_all_iff.mpr fun i => (F i).finite_lifetime_tendsto_endpoint hNull R]
    with ω hlt hp ht u hu i hi r hr hT
  have hT' : Tendsto r atTop (𝓝[<] u) := tendsto_nhdsWithin_iff.mpr
    ⟨hT,Eventually.of_forall fun j => (hr j).trans_lt
      (WithTop.coe_lt_coe.mp ((hlt j).trans_eq hu))⟩
  apply ((ht i u hi).comp hT').congr'
  apply Eventually.of_forall
  intro j
  exact congrArg (fun z : Fin (n+1) → ℝ => (z i : EReal))
    (hp j (r j) ((hr j).trans (stageClock_le_physical F _ j ω)))

/-- On the genuine live clock, the Y state remains strictly ordered in the
physical interval and is continuous at every live observation time. -/
theorem path_live_properties (hδ : ∀ j, 0 < δ j)
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime F δ ω →
      StrictMono (path F t ω) ∧ (∀ i, path F t ω i ∈ I) ∧
        ContinuousAt (fun s => path F s ω) t := by
  filter_upwards [path_eq_raw_on_common_prefix F,path_continuousAt_before_coordinate_lifetimes F]
    with ω hp hC t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F δ ω t).mp ht
  have heq : path F t ω = walls F (δ j) j t ω :=
    (hp j t (hj.le.trans (stageClock_le_physical F _ j ω))).trans
      (walls_eq_raw F (δ j) j ω hj.le).symm
  exact ⟨heq.symm ▸ walls_strictMono F (hδ j) (hinit j) j ω t,
    fun i => heq.symm ▸ (E i).inside j (walls_bounds F (δ j) j ω t i),
    hC t (fun i => ht.trans_le (lifetime_le_coordinate F δ ω i))⟩

theorem finite_death_cases (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ¬ (T : WithTop ℝ≥0) < lifetime F δ ω →
      ∃ u ≤ T, lifetime F δ ω = (u : WithTop ℝ≥0) ∧
        (((∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) ∧ ¬ Function.Injective (path F u ω)) ∨
          ∃ i, (F i).lifetime ω = (u : WithTop ℝ≥0)) := by
  filter_upwards [not_injective_at_interior_death F δ hδ hδ0 hinit] with ω hn T hT
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_of_lt ((le_of_not_gt hT).trans_lt (WithTop.coe_lt_top T)))
  have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ le_of_not_gt hT)
  refine ⟨u,huT,hu.symm,?_⟩
  by_cases hphys : ∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω
  · exact Or.inl ⟨hphys,hn u hu.symm hphys⟩
  · push Not at hphys
    obtain ⟨i,hi⟩ := hphys
    exact Or.inr ⟨i,le_antisymm hi ((lifetime_le_coordinate F δ ω i).trans_eq' hu.symm)⟩

end InterlacingDiffusions.Stochastic.DualInterlacingClock
