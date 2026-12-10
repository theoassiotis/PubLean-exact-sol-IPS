module

public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime
public import InterlacingDiffusions.Analysis.ScalarDiffusionEndpoint

/-! Compact exit geometry and measurable endpoint states for the actual
random-initial interior family. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

/-- Every finite compact-prefix clock is strictly before the actual maximal
interior lifetime. A later strictly larger interval leaves a positive margin
at this clock, and its deterministic horizon is also strictly larger. -/
theorem clock_strict_lt_lifetime : ∀ᵐ ω ∂P, ∀ n,
    (F.clock n ω : WithTop ℝ≥0) < F.lifetime ω := by
  filter_upwards [F.consistency_event] with ω hc n
  obtain ⟨N,hN⟩ := E.eventually_contains_compact isCompact_Icc (E.inside n)
  let m := max N (n+1)
  have hnm : n<m := (Nat.lt_succ_self n).trans_le (le_max_right _ _)
  have hclock : F.clock n ω ≤ F.clock m ω := (hc n m hnm.le).1
  have hH : scalarInteriorHorizon n < scalarInteriorHorizon m := by
    change (n : ℝ≥0)+1<(m : ℝ≥0)+1
    simpa only [add_comm] using add_lt_add_right (Nat.cast_lt.mpr hnm : (n : ℝ≥0)<m) (1 : ℝ≥0)
  have hcT : F.clock n ω < scalarInteriorHorizon m :=
    (boundedClosedExitTime_le _ _ ω).trans_lt hH
  have hstrict : F.clock n ω < F.clock m ω := by
    by_contra hnlt
    have he : F.clock m ω=F.clock n ω := le_antisymm (le_of_not_gt hnlt) hclock
    have ht := boundedClosedExitTime_touch
      (scalarInteriorSensor (F.prefix_data m).path (E.lower m) (E.upper m))
      (scalarInteriorHorizon m) ω
      (scalarInteriorSensor_continuous _ _ _ ω ((F.prefix_data m).continuous_path ω))
      (show F.clock m ω<scalarInteriorHorizon m by rw [he];exact hcT)
    have hsmall := (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
      (F.initial_mem n) ω (t := F.clock n ω) le_rfl
    have hi := hN m (le_max_left _ _) hsmall
    have hp := (hc n m hnm.le).2 (F.clock n ω) le_rfl
    change min ((F.prefix_data m).path (F.clock m ω) ω-E.lower m)
      (E.upper m-(F.prefix_data m).path (F.clock m ω) ω) ≤ 0 at ht
    rw [he,←hp] at ht
    exact (not_le_of_gt (lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2))) ht
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hstrict)
    (le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) m)

theorem clock_tendsto_finite_lifetime : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun n => F.clock n ω) atTop (𝓝[<] L) := by
  filter_upwards [F.consistency_event,F.clock_strict_lt_lifetime] with ω hc hs L hL
  have hmono : Monotone (fun n => F.clock n ω) := fun n m hnm => (hc n m hnm).1
  have hle (n) : F.clock n ω ≤ L := WithTop.coe_le_coe.mp
    ((le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans_eq hL)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω r).mp (by rw [hL];exact WithTop.coe_lt_coe.mpr hr)
      exact eventually_atTop.mpr ⟨n,fun m hnm => hn.trans_le (hmono hnm)⟩
    · intro r hr
      exact Eventually.of_forall fun n => (hle n).trans_lt hr
  · apply Eventually.of_forall
    intro n
    change F.clock n ω<L
    exact WithTop.coe_lt_coe.mp (show (F.clock n ω : WithTop ℝ≥0)<(L : WithTop ℝ≥0) from by rw [←hL];exact hs n)

/-- At a finite interior lifetime, the actual exit states eventually lie
outside every compact subset of I. Thus the finite lifetime cannot be caused
by the growing artificial finite horizons. -/
theorem finite_lifetime_compact_escape : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) → ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∃ N : ℕ, ∀ n, N ≤ n → F.path (F.clock n ω) ω ∉ K := by
  filter_upwards [F.finite_lifetime_spatial_exit] with ω he L hL K hK hKI
  obtain ⟨N, hN⟩ := E.eventually_contains_compact hK hKI
  obtain ⟨M, hM⟩ := scalarInteriorHorizon_covers L
  refine ⟨max N M, ?_⟩
  intro n hn hmem
  have htime : L < scalarInteriorHorizon n :=
    hM.trans_le (scalarInteriorHorizon_monotone ((le_max_right N M).trans hn))
  have hstrict := hN n ((le_max_left N M).trans hn) hmem
  rcases he L hL n htime with hl | hu
  · rw [hl] at hstrict
    exact (lt_irrefl _ hstrict.1)
  · rw [hu] at hstrict
    exact (lt_irrefl _ hstrict.2)

/-- A measurable extended-real endpoint trace, defined from the actual
compact-exit states, with no choice of a hypothetical endpoint law. -/
def endpoint (ω : Ω) : EReal := limsup (fun n => ((F.prefix_data n).path (F.clock n ω) ω : EReal)) atTop

private theorem endpoint_clock_measurable (n : ℕ) : Measurable (F.clock n) := by
  apply measurable_of_Iic
  intro r
  have hs := (F.clock_isStoppingTime n) r
  have he : (F.clock n) ⁻¹' Iic r =
      {ω | (F.clock n ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_Iic,mem_ofPred_eq,WithTop.coe_le_coe]
  rw [he]
  exact ℱ.le r _ hs

private theorem endpoint_state_measurable (n : ℕ) :
    Measurable (fun ω => ((F.prefix_data n).path (F.clock n ω) ω : EReal)) := by
  have hpair : Measurable (fun ω => (F.clock n ω,ω)) :=
    (endpoint_clock_measurable F n).prodMk measurable_id
  have hj := (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (F.prefix_data n).continuous_path
    (fun t => ((F.prefix_data n).adapted t).mono (ℱ.le t))).measurable
  exact continuous_coe_real_ereal.measurable.comp (hj.comp hpair)

theorem endpoint_measurable : Measurable F.endpoint := by
  exact Measurable.limsup (endpoint_state_measurable F)

/-- The random initial distribution may be supported by any deterministic
compact interior set. Shift an existing exhaustion to contain this set in
its very first open chart. -/
theorem _root_.InterlacingDiffusions.ScalarInteriorExhaustion.exists_with_initial_compact
    {J : Set ℝ} {z : ℝ} (D : ScalarInteriorExhaustion J z)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ D' : ScalarInteriorExhaustion J z, K ⊆ Ioo (D'.lower 0) (D'.upper 0) := by
  obtain ⟨N, hN⟩ := D.eventually_contains_compact hK hKJ
  let D' : ScalarInteriorExhaustion J z := {
    lower := fun n => D.lower (N + n)
    upper := fun n => D.upper (N + n)
    lower_antitone := fun _ _ h => D.lower_antitone (Nat.add_le_add_left h N)
    upper_monotone := fun _ _ h => D.upper_monotone (Nat.add_le_add_left h N)
    lower_initial := fun n => D.lower_initial (N + n)
    upper_initial := fun n => D.upper_initial (N + n)
    inside := fun n => D.inside (N + n)
    covers := fun y hy => by
      obtain ⟨n, hn⟩ := D.covers y hy
      have h : n ≤ N + n := Nat.le_add_left n N
      exact ⟨n, (D.lower_antitone h).trans_lt hn.1, hn.2.trans_le (D.upper_monotone h)⟩ }
  exact ⟨D', by simpa only [D', Nat.add_zero] using hN N le_rfl⟩

/-- A cutoff can be chosen by any part of the coupling. Staying within the
scalar prefix and converging to its actual finite lifetime suffices for its
state to converge to the same physical trace. -/
theorem tendsto_subcutoff_of_tendsto_path :
    ∀ᵐ ω ∂P, ∀ (L : ℝ≥0) (r : ℕ → ℝ≥0) (z : EReal),
      F.lifetime ω = (L : WithTop ℝ≥0) →
      (∀ n, r n ≤ F.clock n ω) → Tendsto r atTop (𝓝 L) →
      Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 z) →
      Tendsto (fun n => ((F.prefix_data n).path (r n) ω : EReal)) atTop (𝓝 z) := by
  filter_upwards [F.path_prefix, F.clock_strict_lt_lifetime] with ω hp hlt L r z hL hr hConv hPath
  have hrL : ∀ n, r n < L := fun n =>
    WithTop.coe_lt_coe.mp (hL ▸ (WithTop.coe_le_coe.mpr (hr n)).trans_lt (hlt n))
  have hrW : Tendsto r atTop (𝓝[<] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hConv, Eventually.of_forall hrL⟩
  exact (hPath.comp hrW).congr' (Eventually.of_forall fun n =>
    congrArg Real.toEReal (hp n (r n) (hr n)))

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
