module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowContacts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerInitialLocalization

/-! Deterministic compact position bounds at the actual joint exits of
a reflected row over an already live lower row. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {I D : Set ℝ} {c : ℝ} {n : ℕ} {eL eU : Option ℝ}
  {G : MultilevelBuildRowGeometry I D c n eL eU}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
  (F : MultilevelBuildRowCompact P B hB ℱ hBa hind σ b G w ξ Y)

theorem ae_exists_positive_clock_and_lowerClock_gt :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ j, 0 < F.clock j ω ∧ t < F.lowerClock j ω := by
  filter_upwards [F.initial_valid,ae_all_iff.mpr F.ae_clock_pos_of_initial] with ω hξ hPos t
  have hI := Filter.eventually_all.mpr (fun i => G.eventually_strict_artificial (ξ ω i) (hξ.1 i))
  exact ((F.lowerClock_cofinal ω t).and hI).exists.imp fun j hj =>
    ⟨hPos j (bot_le.trans_lt hj.1) hj.2,hj.1⟩

/-- On the indicated time-zero event all stage starts, including clipped
starts at earlier stages, lie in this single compact interval. -/
theorem ae_initial_mem_outer_of_positive_clock (j : ℕ) :
    ∀ᵐ ω ∂P, 0 < F.clock j ω → ∀ k i,
      F.path k 0 ω i ∈ Icc (G.outerLower j) (G.outerUpper j) := by
  filter_upwards [F.initial_valid,F.Z_eq,F.ae_initial_eq j] with ω hξ hZ h0 hj k i
  rcases le_total k j with hkj | hjk
  · exact ⟨(G.outerLower_antitone hkj).trans ((F.family k).domain i ω 0).1,
      ((F.family k).domain i ω 0).2.trans (G.outerUpper_monotone hkj)⟩
  · have hm : ξ ω i ∈ Icc (G.outerLower j) (G.outerUpper j) :=
      G.inner_mem_outer j ((h0 hj i) ▸ F.path_mem_inner j ω hj 0 bot_le i)
    have hkm : ξ ω i ∈ Icc (G.outerLower k) (G.outerUpper k) :=
      ⟨(G.outerLower_antitone hjk).trans hm.1,hm.2.trans (G.outerUpper_monotone hjk)⟩
    rw [F.initial_eq_of_mem_outer k i ω
      ((hj.trans_le (F.clock_le_lower j ω)).trans_le (F.lowerClock_monotone ω hjk)) hkm
      (fun r hr => hZ 0 ▸ hξ.2.1 i r hr) (fun r hr => hZ 0 ▸ hξ.2.2 i r hr)]
    exact hm

theorem ae_eventually_artificial_hit_of_early (j : ℕ) :
    ∀ᵐ ω ∂P, 0 < F.clock j ω → (∀ k, F.clock k ω < F.lowerClock j ω) →
      ∀ᶠ k in atTop, ∃ i,
        (eL = none ∧ F.path k (F.clock k ω) ω i = G.inner.lower k) ∨
          (eU = none ∧ F.path k (F.clock k ω) ω i = G.inner.upper k) := by
  filter_upwards [F.ae_initial_eq j,ae_all_iff.mpr F.ae_clock_pos_of_initial] with ω hInit hPos hj hEarly
  filter_upwards [eventually_ge_atTop j] with k hjk
  have hLower : 0 < F.lowerClock k ω :=
    (hj.trans_le (F.clock_le_lower j ω)).trans_le (F.lowerClock_monotone ω hjk)
  have hPositive : 0 < F.clock k ω := by
    apply hPos k hLower
    intro i
    have hi := regularWallCompactClock_strict_before hj i
    rw [hInit hj i] at hi
    exact ⟨fun h => (G.innerLower_antitone hjk).trans_lt (hi.1 (by simp [h])),
      fun h => (hi.2 (by simp [h])).trans_le (G.innerUpper_monotone hjk)⟩
  have hBefore : F.clock k ω < F.lowerClock k ω := (hEarly k).trans_le (F.lowerClock_monotone ω hjk)
  obtain ⟨i,hi⟩ := regularWallCompactClock_hit_artificial (F.q_continuous k ω)
    (F.path_continuous k ω)
    (fun i => ⟨fun _ => (F.path_mem_inner k ω hPositive 0 bot_le i).1,
      fun _ => (F.path_mem_inner k ω hPositive 0 bot_le i).2⟩) hBefore
  refine ⟨i,?_⟩
  rcases hi with ⟨h,hx⟩ | ⟨h,hx⟩
  · have he : eL = none := by cases eL <;> simp_all
    change F.path k (F.clock k ω) ω i = G.innerLower k at hx
    exact Or.inl ⟨he,hx.trans (by simp only [MultilevelBuildRowGeometry.innerLower,he,Option.getD_none])⟩
  · have he : eU = none := by cases eU <;> simp_all
    change F.path k (F.clock k ω) ω i = G.innerUpper k at hx
    exact Or.inr ⟨he,hx.trans (by simp only [MultilevelBuildRowGeometry.innerUpper,he,Option.getD_none])⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact
