module

public import InterlacingDiffusions.Stochastic.PositiveTimePathLaw
public import Mathlib.MeasureTheory.Measure.Continuity

/-! A uniform bound on genuine positive-restart exits controls the
open-time path all the way down to zero. The argument uses continuity
from below on nested elapsed windows and a countable neighbourhood basis. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- A right-hand neighbourhood of zero on the open positive-time carrier. -/
def zeroGerm : Filter PositiveTime := comap (Subtype.val : PositiveTime → ℝ≥0) (𝓝 0)

variable {E A : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace A]

/-- A genuine exit from the open ball in the given elapsed interval. -/
def elapsedExit (read : C(E,A)) (z : A) (ε : ℝ) (T : ℝ≥0) : Set C(ℝ≥0,E) :=
  {p | ∃ r ≤ T, ε ≤ dist (read (p r)) z}

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
@[measurability] theorem measurableSet_elapsedExit (read : C(E,A)) (z : A) (ε : ℝ) (T : ℝ≥0) :
    MeasurableSet (elapsedExit read z ε T) := by
  have hC : IsCompact (Iic T) := by
    rw [show Iic T = Icc 0 T from by ext r; simp [zero_le]]
    exact isCompact_Icc
  have hO : IsOpen (read ⁻¹' Metric.ball z ε) := Metric.isOpen_ball.preimage read.continuous
  have he : elapsedExit read z ε T = {p : C(ℝ≥0,E) | MapsTo p (Iic T) (read ⁻¹' Metric.ball z ε)}ᶜ := by
    ext p
    simp only [elapsedExit,mem_ofPred_eq,mem_compl_iff,MapsTo,mem_Iic,mem_preimage,Metric.mem_ball]
    push Not
    rfl
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hC hO).measurableSet.compl

/-- An exit on the positive-time carrier at or before a positive horizon. -/
def positiveExit (read : C(E,A)) (z : A) (ε : ℝ) (T : ℝ≥0) : Set C(PositiveTime,E) :=
  {p | ∃ t : PositiveTime, t.val ≤ T ∧ ε ≤ dist (read (p t)) z}

/-- Uniform control of exits on every elapsed restart window yields an
almost-sure limit at zero for the given continuous observation. The bound
may tend to zero without any summability requirement. -/
theorem ae_tendsto_zero_of_uniform_restart_exit
    (ν : Measure C(PositiveTime,E)) (μ : ℕ → Measure C(ℝ≥0,E))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0))
    (hμ : ∀ n, ν.map (restrict ⟨a n,hPos n⟩) = μ n)
    (read : C(E,A)) (z : A)
    (hBound : ∀ ε > 0, ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m → μ m (elapsedExit read z ε (a n-a m)) ≤ b n) :
    ∀ᵐ (p : C(PositiveTime,E)) ∂ν, Tendsto (read ∘ p) zeroGerm (𝓝 z) := by
  have hNull (ε : ℝ) (hε : 0 < ε) : ν (⋂ n : ℕ, positiveExit read z ε (a n)) = 0 := by
    obtain ⟨b,hb,hbd⟩ := hBound ε hε
    have hWindow (n : ℕ) : ν (positiveExit read z ε (a n)) ≤ b n := by
      let U (m : ℕ) : Set C(PositiveTime,E) :=
        restrict ⟨a (n+m),hPos (n+m)⟩ ⁻¹' elapsedExit read z ε (a n-a (n+m))
      have hU (m : ℕ) (p : C(PositiveTime,E)) : p ∈ U m ↔
          ∃ t : PositiveTime, a (n+m) ≤ t.val ∧ t.val ≤ a n ∧ ε ≤ dist (read (p t)) z := by
        have hAn : a (n+m) ≤ a n := hAnti (Nat.le_add_right n m)
        change (∃ r ≤ a n-a (n+m), ε ≤ dist (read (restrict ⟨a (n+m),hPos (n+m)⟩ p r)) z) ↔ _
        constructor
        · rintro ⟨r,hr,hDist⟩
          have hLe : a (n+m) ≤ a (n+m)+r := le_self_add
          have hLe' : a (n+m)+r ≤ a n := calc
            _ ≤ a (n+m)+(a n-a (n+m)) := by gcongr
            _ = a n := add_tsub_cancel_of_le hAn
          exact ⟨⟨a (n+m)+r,(hPos (n+m)).trans_le hLe⟩,hLe,hLe',hDist⟩
        · rintro ⟨t,htL,htU,hDist⟩
          refine ⟨t.val-a (n+m),tsub_le_tsub_right htU _,?_⟩
          have he : restrict ⟨a (n+m),hPos (n+m)⟩ p (t.val-a (n+m)) = p t :=
            congrArg p (Subtype.ext (add_tsub_cancel_of_le htL))
          rw [he]
          exact hDist
      have hMono : Monotone U := by
        intro m k hmk p hp
        obtain ⟨t,htL,htU,htD⟩ := (hU m p).mp hp
        exact (hU k p).mpr ⟨t,(hAnti (by omega : n+m ≤ n+k)).trans htL,htU,htD⟩
      have hAll : positiveExit read z ε (a n) = ⋃ m : ℕ, U m := by
        ext p
        constructor
        · rintro ⟨t,htU,htDist⟩
          obtain ⟨k,hk⟩ := exists_restart_lt a hLim t
          have htL : a (n+k) ≤ t.val := (hAnti (Nat.le_add_left k n)).trans hk.le
          exact mem_iUnion.mpr ⟨k,(hU k p).mpr ⟨t,htL,htU,htDist⟩⟩
        · intro hp
          obtain ⟨k,hk⟩ := mem_iUnion.mp hp
          obtain ⟨t,_,htU,htDist⟩ := (hU k p).mp hk
          exact ⟨t,htU,htDist⟩
      rw [hAll,hMono.measure_iUnion]
      apply iSup_le
      intro m
      change ν (restrict ⟨a (n+m),hPos (n+m)⟩ ⁻¹' elapsedExit read z ε (a n-a (n+m))) ≤ b n
      rw [← Measure.map_apply (measurable_restrict _) (measurableSet_elapsedExit _ _ _ _),hμ]
      exact hbd n (n+m) (Nat.le_add_right n m)
    exact le_antisymm (ge_of_tendsto' hb fun n =>
      (measure_mono (iInter_subset (fun j : ℕ => positiveExit read z ε (a j)) n)).trans (hWindow n)) bot_le
  have hGood (j : ℕ) : ∀ᵐ p ∂ν, p ∉ ⋂ n : ℕ, positiveExit read z (a j : ℝ) (a n) := by
    apply ae_iff.mpr
    have he : {p : C(PositiveTime,E) | ¬p ∉ ⋂ n : ℕ, positiveExit read z (a j : ℝ) (a n)} =
        ⋂ n : ℕ, positiveExit read z (a j : ℝ) (a n) := by ext p; simp only [mem_ofPred_eq,not_not]
    rw [he]
    exact hNull (a j : ℝ) (NNReal.coe_pos.mpr (hPos j))
  filter_upwards [ae_all_iff.mpr hGood] with p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hLim).2 _ hε').exists
  have hj' : (a j : ℝ) < ε := by
    simpa only [Real.coe_toNNReal ε hε.le] using NNReal.coe_lt_coe.mpr hj
  have hN : ∃ n, p ∉ positiveExit read z (a j : ℝ) (a n) := by
    by_contra! h
    exact hp j (mem_iInter.mpr h)
  obtain ⟨n,hn⟩ := hN
  change {t : PositiveTime | dist ((read ∘ p) t) z < ε} ∈ zeroGerm
  refine ⟨Iic (a n),Iic_mem_nhds (hPos n),?_⟩
  intro t ht
  exact (not_le.mp (fun h => hn ⟨t,ht,h⟩)).trans hj'

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
