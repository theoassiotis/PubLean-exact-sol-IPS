module

public import InterlacingDiffusions.Reflection.GlobalSkorokhodMap
public import InterlacingDiffusions.Reflection.Restart
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The continuous reflected position can be constructed when the moving walls
meet initially. The two classical regulators are available on every interval
starting at a strictly positive time at which the walls have separated. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Closed moving walls, with compatible starting position. -/
structure ClosedWallData where
  input : C(ℝ≥0, ℝ)
  lower : C(ℝ≥0, ℝ)
  upper : C(ℝ≥0, ℝ)
  wall_order (t : ℝ≥0) : lower t ≤ upper t
  initial_lower : lower 0 ≤ input 0
  initial_upper : input 0 ≤ upper 0

private def contactOffset (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem contactOffset_pos (n : ℕ) : 0 < contactOffset n := by
  unfold contactOffset
  positivity

private theorem contactOffset_tendsto : Tendsto contactOffset atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def ClosedWallData.separate (D : ClosedWallData) (n : ℕ) : GlobalData :=
  ⟨(D.input, (⟨fun t => D.lower t - contactOffset n,
      D.lower.continuous.sub continuous_const⟩,
    ⟨fun t => D.upper t + contactOffset n,
      D.upper.continuous.add continuous_const⟩)),
    (fun t => by
      change D.lower t - contactOffset n < D.upper t + contactOffset n
      linarith [D.wall_order t, contactOffset_pos n]),
    (by
      change D.lower 0 - contactOffset n ≤ D.input 0
      linarith [D.initial_lower, contactOffset_pos n]),
    (by
      change D.input 0 ≤ D.upper 0 + contactOffset n
      linarith [D.initial_upper, contactOffset_pos n])⟩

private theorem closedWall_separate_distance (D : ClosedWallData) (m n : ℕ) (t : ℝ≥0) :
    dist (globalMap (D.separate m) t) (globalMap (D.separate n) t) ≤
      |contactOffset m - contactOffset n| := by
  rw [Real.dist_eq]
  have h := (globalSolution (D.separate m)).path_data_stability
    (globalSolution (D.separate n)) (εz := 0) (εl := |contactOffset m - contactOffset n|)
    (εr := |contactOffset m - contactOffset n|) le_rfl (abs_nonneg _) (abs_nonneg _) t
    (fun _ _ => by simp [ClosedWallData.separate, GlobalData.input])
    (fun s _ => by
      change |(D.lower s - contactOffset m) - (D.lower s - contactOffset n)| ≤ _
      rw [show (D.lower s - contactOffset m) - (D.lower s - contactOffset n) =
        contactOffset n - contactOffset m by ring, abs_sub_comm])
    (fun s _ => by
      change |(D.upper s + contactOffset m) - (D.upper s + contactOffset n)| ≤ _
      rw [show (D.upper s + contactOffset m) - (D.upper s + contactOffset n) =
        contactOffset m - contactOffset n by ring])
  simpa [globalMap] using h

private theorem closedWall_separate_uniformCauchy (D : ClosedWallData) :
    UniformCauchySeqOn (fun n t => globalMap (D.separate n) t) atTop (univ : Set ℝ≥0) := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  have hnear : ∀ᶠ n in atTop, contactOffset n < ε / 2 :=
    (tendsto_order.mp contactOffset_tendsto).2 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  refine ⟨N, fun m hm n hn t _ => (closedWall_separate_distance D m n t).trans_lt ?_⟩
  rw [abs_lt]
  constructor <;>
    linarith [hN m hm, hN n hn, contactOffset_pos m, contactOffset_pos n]

private theorem exists_closedWall_uniformLimit (D : ClosedWallData) :
    ∃ p : ℝ≥0 → ℝ, TendstoUniformly (fun n t => globalMap (D.separate n) t) p atTop := by
  have hc := closedWall_separate_uniformCauchy D
  have he (t : ℝ≥0) : ∃ x : ℝ,
      Tendsto (fun n => globalMap (D.separate n) t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn t (mem_univ t)⟩
  choose p hp using he
  exact ⟨p, tendstoUniformlyOn_univ.mp
    (hc.tendstoUniformlyOn_of_tendsto (fun t _ => hp t))⟩

/-- The uniform limit of the genuine reflected positions for separated walls. -/
@[no_expose]
def closedWallMap (D : ClosedWallData) : C(ℝ≥0, ℝ) :=
  ⟨(exists_closedWall_uniformLimit D).choose,
    (exists_closedWall_uniformLimit D).choose_spec.continuous
      (Eventually.of_forall fun n => (globalMap (D.separate n)).continuous).frequently⟩

private theorem tendsto_closedWallMap (D : ClosedWallData) (t : ℝ≥0) :
    Tendsto (fun n => globalMap (D.separate n) t) atTop (𝓝 (closedWallMap D t)) :=
  (exists_closedWall_uniformLimit D).choose_spec.tendsto_at t

private theorem closedWallMap_dist_approx (D : ClosedWallData) (n : ℕ) (t : ℝ≥0) :
    dist (closedWallMap D t) (globalMap (D.separate n) t) ≤ contactOffset n := by
  have h : Tendsto (fun m => |contactOffset m - contactOffset n|) atTop
      (𝓝 (contactOffset n)) := by
    simpa [abs_of_nonneg (contactOffset_pos n).le] using
      (contactOffset_tendsto.sub_const (contactOffset n)).abs
  exact le_of_tendsto_of_tendsto' ((tendsto_closedWallMap D t).dist tendsto_const_nhds) h
    (fun m => closedWall_separate_distance D m n t)

theorem closedWallMap_bounds (D : ClosedWallData) (t : ℝ≥0) :
    D.lower t ≤ closedWallMap D t ∧ closedWallMap D t ≤ D.upper t := by
  constructor
  · have h : Tendsto (fun n => D.lower t - contactOffset n) atTop (𝓝 (D.lower t)) := by
      simpa using tendsto_const_nhds.sub contactOffset_tendsto
    exact le_of_tendsto_of_tendsto' h (tendsto_closedWallMap D t)
      (fun n => (globalSolution (D.separate n)).lower_bound t)
  · have h : Tendsto (fun n => D.upper t + contactOffset n) atTop (𝓝 (D.upper t)) := by
      simpa using tendsto_const_nhds.add contactOffset_tendsto
    exact le_of_tendsto_of_tendsto' (tendsto_closedWallMap D t) h
      (fun n => (globalSolution (D.separate n)).upper_bound t)

theorem closedWallMap_zero (D : ClosedWallData) : closedWallMap D 0 = D.input 0 := by
  have h := tendsto_closedWallMap D 0
  have he (n : ℕ) : globalMap (D.separate n) 0 = D.input 0 := by
    let S := globalSolution (D.separate n)
    change S.path 0 = D.input 0
    have h := S.decomposition 0
    rw [S.lower_zero, S.upper_zero, add_zero, sub_zero] at h
    exact h
  exact tendsto_nhds_unique h (by simpa only [he] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => D.input 0) atTop (𝓝 (D.input 0))))

/-- The same prefix stability estimate holds at a collapsed starting gap. -/
theorem closedWallMap_data_stability (D E : ClosedWallData)
    {εz εl εr : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl) (hεr : 0 ≤ εr)
    (t : ℝ≥0) (hz : ∀ u ≤ t, |D.input u - E.input u| ≤ εz)
    (hl : ∀ u ≤ t, |D.lower u - E.lower u| ≤ εl)
    (hr : ∀ u ≤ t, |D.upper u - E.upper u| ≤ εr) :
    |closedWallMap D t - closedWallMap E t| ≤ 2 * εz + max εl εr := by
  refine le_of_tendsto' ((tendsto_closedWallMap D t).sub (tendsto_closedWallMap E t)).abs ?_
  intro n
  exact (globalSolution (D.separate n)).path_data_stability
    (globalSolution (E.separate n)) hεz hεl hεr t hz
    (fun u hu => by
      change |(D.lower u - contactOffset n) - (E.lower u - contactOffset n)| ≤ _
      rw [show (D.lower u - contactOffset n) - (E.lower u - contactOffset n) =
        D.lower u - E.lower u by ring]
      exact hl u hu)
    (fun u hu => by
      change |(D.upper u + contactOffset n) - (E.upper u + contactOffset n)| ≤ _
      rw [show (D.upper u + contactOffset n) - (E.upper u + contactOffset n) =
        D.upper u - E.upper u by ring]
      exact hr u hu)

/-- The continuous closed-wall map agrees with every genuine classical solution. -/
theorem closedWallMap_eq_solution (D : ClosedWallData)
    (S : TwoWallSolution D.input D.lower D.upper) : closedWallMap D = S.path := by
  ext t
  have hbound (n : ℕ) :
      |globalMap (D.separate n) t - S.path t| ≤ contactOffset n := by
    have h := (globalSolution (D.separate n)).path_data_stability S
      (εz := 0) (εl := contactOffset n) (εr := contactOffset n)
      le_rfl (contactOffset_pos n).le (contactOffset_pos n).le t
      (fun _ _ => by simp [ClosedWallData.separate, GlobalData.input])
      (fun u _ => by
        change |D.lower u - contactOffset n - D.lower u| ≤ contactOffset n
        rw [show D.lower u - contactOffset n - D.lower u = -contactOffset n by ring,
          abs_neg, abs_of_pos (contactOffset_pos n)])
      (fun u _ => by
        change |D.upper u + contactOffset n - D.upper u| ≤ contactOffset n
        rw [add_sub_cancel_left, abs_of_pos (contactOffset_pos n)])
    simpa [globalMap] using h
  have h := le_of_tendsto_of_tendsto'
    (((tendsto_closedWallMap D t).sub_const (S.path t)).abs) contactOffset_tendsto hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- A restart after wall separation has both ordinary Stieltjes regulators. -/
theorem closedWallMap_restart {D : ClosedWallData} {a : ℝ≥0}
    (hsep : ∀ t ≥ a, D.lower t < D.upper t) :
    ∃ S : TwoWallSolution (restartInput D.input (closedWallMap D a) a)
        (restartContinuous D.lower a) (restartContinuous D.upper a),
      S.path = restartContinuous (closedWallMap D) a := by
  have hbound := closedWallMap_bounds D a
  let E : GlobalData := ⟨(restartInput D.input (closedWallMap D a) a,
    (restartContinuous D.lower a, restartContinuous D.upper a)),
    (fun t => hsep (a + t) le_self_add),
    (by simpa using hbound.1), (by simpa using hbound.2)⟩
  refine ⟨globalSolution E, ?_⟩
  ext t
  have hdist (n : ℕ) :
      |globalMap (D.separate n) (a + t) - (globalSolution E).path t| ≤
        3 * contactOffset n := by
    have h := ((globalSolution (D.separate n)).restart a).path_data_stability
      (globalSolution E) (εz := contactOffset n) (εl := contactOffset n)
      (εr := contactOffset n) (contactOffset_pos n).le (contactOffset_pos n).le
      (contactOffset_pos n).le t
      (fun u _ => by
        change |(D.input (a + u) - D.input a + globalMap (D.separate n) a) -
          (D.input (a + u) - D.input a + closedWallMap D a)| ≤ _
        rw [add_sub_add_left_eq_sub, abs_sub_comm]
        simpa only [Real.dist_eq] using closedWallMap_dist_approx D n a)
      (fun u _ => by
        change |D.lower (a + u) - contactOffset n - D.lower (a + u)| ≤ _
        rw [show D.lower (a + u) - contactOffset n - D.lower (a + u) =
          -contactOffset n by ring, abs_neg, abs_of_pos (contactOffset_pos n)])
      (fun u _ => by
        change |D.upper (a + u) + contactOffset n - D.upper (a + u)| ≤ _
        rw [add_sub_cancel_left, abs_of_pos (contactOffset_pos n)])
    calc
      _ ≤ 2 * contactOffset n + contactOffset n := by simpa [globalMap] using h
      _ = _ := by ring
  have ht := ((tendsto_closedWallMap D (a + t)).sub_const ((globalSolution E).path t)).abs
  have hzero : Tendsto (fun n => 3 * contactOffset n) atTop (𝓝 0) := by
    simpa using contactOffset_tendsto.const_mul 3
  have h := le_of_tendsto_of_tendsto' ht hzero hdist
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm

/-- Adaptedness of the continuous position persists when the initial walls meet. -/
theorem adapted_closedWallMap {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (D : Ω → ClosedWallData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) :
    Adapted F (fun t ω => closedWallMap (D ω) t) := by
  intro t
  let : MeasurableSpace Ω := F t
  have hsep (n : ℕ) : Measurable (fun ω => globalMap ((D ω).separate n) t) :=
    adapted_globalMap F (fun ω => (D ω).separate n) hz
      (fun u => (hl u).sub measurable_const) (fun u => (hr u).add measurable_const) t
  exact measurable_of_tendsto_metrizable hsep
    (tendsto_pi_nhds.mpr fun ω => tendsto_closedWallMap (D ω) t)

end InterlacingDiffusions.Reflection
