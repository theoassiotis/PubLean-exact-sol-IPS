module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialDualEndpoint

/-! Physical traces of the autonomous row along any coupled subcutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.RandomInitialDualClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  (G : ∀ i : Fin (n+1),
    RandomInitialInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b E (fun ω => y ω i))

set_option quotPrecheck false
local notation "F" => prefixes G

theorem lifetime_le_coordinate (ω : Ω) (i : Fin (n+1)) :
    lifetime G ω ≤ (G i).lifetime ω := by
  refine iSup_le fun j => (WithTop.coe_le_coe.mpr
    (stageClock_le_coordinate F j i ω)).trans ?_
  exact le_iSup (fun j => ((G i).clock j ω : WithTop ℝ≥0)) j

theorem stageClock_strict_lt_lifetime (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ j, (stageClock F j ω : WithTop ℝ≥0) < lifetime G ω := by
  filter_upwards [lt_lifetime_iff_no_collision G hy, path_eq_raw_on_common_prefix G,
    ae_all_iff.mpr fun i => (G i).clock_strict_lt_lifetime] with ω hs hp hphys j
  apply (hs _).mpr
  refine ⟨?_,fun i =>
    (WithTop.coe_le_coe.mpr (stageClock_le_coordinate F j i ω)).trans_lt (hphys i j)⟩
  rintro ⟨r,hr,hno⟩
  have heq := (hp j r (hr.trans (stageClock_le_physical F j ω))).trans
    (walls_eq_raw F j ω hr).symm
  exact hno (heq.symm ▸ (walls_strictMono F j ω r (hy ω)
    (fun i => (G i).initial_mem j ω)).injective)

theorem path_continuousAt_before_coordinate_lifetimes :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) →
      ContinuousAt (fun r => path G r ω) u := by
  filter_upwards [physicalClock_covers_before_lifetimes G,path_eq_raw_on_common_prefix G]
    with ω hc hp u hu
  obtain ⟨m,hm⟩ := (hc u).mp hu
  apply ((raw_continuous F m ω).continuousAt).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hm] with s hs
  exact hp m s hs.le

theorem path_live_properties (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime G ω →
      StrictMono (path G t ω) ∧ (∀ i, path G t ω i ∈ I) ∧
        ContinuousAt (fun s => path G s ω) t := by
  filter_upwards [path_eq_raw_on_common_prefix G,path_continuousAt_before_coordinate_lifetimes G]
    with ω hp hC t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G ω t).mp ht
  have heq : path G t ω = walls F j t ω :=
    (hp j t (hj.le.trans (stageClock_le_physical F j ω))).trans
      (walls_eq_raw F j ω hj.le).symm
  exact ⟨heq.symm ▸ walls_strictMono F j ω t (hy ω) (fun i => (G i).initial_mem j ω),
    fun i => heq.symm ▸ E.inside j (walls_bounds F j ω t (hy ω)
      (fun l => (G l).initial_mem j ω) i),
    hC t (fun i => ht.trans_le (lifetime_le_coordinate G ω i))⟩

theorem not_injective_at_interior_death (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime G ω = (u : WithTop ℝ≥0) →
      (∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) →
      ¬ Function.Injective (path G u ω) := by
  filter_upwards [lt_lifetime_iff_no_collision G hy] with ω he u hu hphys
  have hcoll : ω ∈ collisionEvent (path G) u := by
    by_contra hc
    exact (lt_irrefl (_ : WithTop ℝ≥0)) (((he u).mpr ⟨hc,hphys⟩).trans_eq hu)
  obtain ⟨s,hs,hsno⟩ := hcoll
  have hsu : s = u := by
    apply le_antisymm hs
    by_contra! hbad
    have hS : (s : WithTop ℝ≥0) < lifetime G ω :=
      (WithTop.coe_lt_coe.mpr hbad).trans_eq hu.symm
    exact ((he s).mp hS).1 ⟨s,le_rfl,hsno⟩
  simpa only [hsu] using hsno

theorem finite_death_cases (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ¬ (T : WithTop ℝ≥0) < lifetime G ω →
      ∃ u ≤ T, lifetime G ω = (u : WithTop ℝ≥0) ∧
        (((∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) ∧ ¬ Function.Injective (path G u ω)) ∨
          ∃ i, (G i).lifetime ω = (u : WithTop ℝ≥0)) := by
  filter_upwards [not_injective_at_interior_death G hy] with ω hn T hT
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_of_lt ((le_of_not_gt hT).trans_lt (WithTop.coe_lt_top T)))
  have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ le_of_not_gt hT)
  refine ⟨u,huT,hu.symm,?_⟩
  by_cases hphys : ∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω
  · exact Or.inl ⟨hphys,hn u hu.symm hphys⟩
  · push Not at hphys
    obtain ⟨i,hi⟩ := hphys
    exact Or.inr ⟨i,le_antisymm hi ((lifetime_le_coordinate G ω i).trans_eq' hu.symm)⟩

theorem tendsto_raw_of_live_coordinate_subcutoff :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F j ω) →
      Tendsto r atTop (𝓝 u) →
      Tendsto (fun j => raw F j (r j) ω) atTop (𝓝 (path G u ω)) := by
  filter_upwards [path_continuousAt_before_coordinate_lifetimes G,path_eq_raw_on_common_prefix G]
    with ω hc hp u hu r hr hT
  apply ((hc u hu).tendsto.comp hT).congr'
  exact Eventually.of_forall fun j => hp j (r j) ((hr j).trans (stageClock_le_physical F j ω))

theorem eventually_compact_range_of_live_coordinate_subcutoff :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F j ω) →
      Tendsto r atTop (𝓝 u) →
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ᶠ j : ℕ in atTop, ∀ i, raw F j (r j) ω i ∈ K := by
  filter_upwards [physicalClock_covers_before_lifetimes G,path_eq_raw_on_common_prefix G]
    with ω hCov hp u hu r hr hT
  obtain ⟨m,hm⟩ := (hCov u).mp hu
  refine ⟨Icc (E.lower m) (E.upper m),isCompact_Icc,E.inside m,?_⟩
  filter_upwards [hT.eventually (Iio_mem_nhds hm)] with j hj i
  have he : raw F j (r j) ω = raw F m (r j) ω :=
    (hp j (r j) ((hr j).trans (stageClock_le_physical F j ω))).symm.trans (hp m (r j) hj.le)
  rw [he]
  exact ((G i).prefix_data m).prefix_bounds (scalarInteriorHorizon_pos m)
    ((G i).initial_mem m) ω (hj.le.trans (physicalClock_le_coordinate F m i ω))

theorem tendsto_gap_zero_at_interior_death_of_subcutoff (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime G ω = (u : WithTop ℝ≥0) →
      (∀ i, (u : WithTop ℝ≥0) < (G i).lifetime ω) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F j ω) →
      Tendsto r atTop (𝓝 u) →
      ∃ i k : Fin (n+1), i ≠ k ∧
        Tendsto (fun j => dist (raw F j (r j) ω i) (raw F j (r j) ω k)) atTop (𝓝 0) := by
  filter_upwards [tendsto_raw_of_live_coordinate_subcutoff G,
    not_injective_at_interior_death G hy] with ω hraw hn u hu hphys r hr hT
  obtain ⟨i,k,hEq,hne⟩ := Function.not_injective_iff.mp (hn u hu hphys)
  refine ⟨i,k,hne,?_⟩
  have hC : Continuous (fun z : Fin (n+1) → ℝ => dist (z i) (z k)) :=
    (continuous_apply i).dist (continuous_apply k)
  have h := (hC.tendsto (path G u ω)).comp (hraw u hphys r hr hT)
  simpa only [Function.comp_def,hEq,dist_self] using h

theorem tendsto_coordinate_endpoint_at_physical_death_of_subcutoff
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∀ i, (G i).lifetime ω = (u : WithTop ℝ≥0) →
      ∀ r : ℕ → ℝ≥0, (∀ j, r j ≤ stageClock F j ω) →
      Tendsto r atTop (𝓝 u) →
      Tendsto (fun j => (raw F j (r j) ω i : EReal)) atTop (𝓝 ((G i).endpoint ω)) := by
  filter_upwards [ae_all_iff.mpr fun i => (G i).tendsto_subcutoff_endpoint R]
    with ω hTrace u i hi r hr hT
  exact hTrace i u r hi (fun j => (hr j).trans (stageClock_le_coordinate F j i ω)) hT

end InterlacingDiffusions.Stochastic.RandomInitialDualClock
