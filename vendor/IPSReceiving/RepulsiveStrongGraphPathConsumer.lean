import RepulsiveStrongGraphConsumer
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Bases
import Mathlib.Topology.DenseEmbedding

/-! Borel path graphs for additive equations with drift integrable from
zero. Strict positive-time constraints use compact intervals bounded away
from zero. A dense deterministic sequence encodes the cumulative equation. -/

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- All-time containment in an open set is a Borel event in continuous
path space. -/
theorem measurableSet_continuousPath_stays_open {E : Type*} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) :
    MeasurableSet {f : C(ℝ≥0,E) | ∀ t, f t ∈ U} := by
  have he : {f : C(ℝ≥0,E) | ∀ t, f t ∈ U} =
      ⋂ n : ℕ, {f : C(ℝ≥0,E) | MapsTo f (Icc 0 (n : ℝ≥0)) U} := by
    ext f
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h n t _
      exact h t
    · intro h t
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact h n ⟨bot_le,hn⟩
  rw [he]
  exact MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

/-- Strict containment for every positive time is encoded by compact
intervals with positive left endpoints. This permits a boundary initial
state, including initially coinciding particles. -/
theorem measurableSet_continuousPath_positive_stays_open {E : Type*} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) :
    MeasurableSet {f : C(ℝ≥0,E) | ∀ t > 0, f t ∈ U} := by
  have he : {f : C(ℝ≥0,E) | ∀ t > 0, f t ∈ U} =
      ⋂ m : ℕ, ⋂ n : ℕ, {f : C(ℝ≥0,E) | MapsTo f (Icc (((m : ℝ≥0)+1)⁻¹) n) U} := by
    ext f
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h m n t ht
      exact h t (lt_of_lt_of_le (by positivity) ht.1)
    · intro h t ht
      obtain ⟨m,hm⟩ := exists_nat_ge t⁻¹
      obtain ⟨n,hn⟩ := exists_nat_ge t
      have hl : (((m : ℝ≥0)+1)⁻¹) ≤ t :=
        (inv_le_comm₀ (by positivity) ht).mpr (hm.trans (le_add_of_nonneg_right zero_le_one))
      exact h m n ⟨hl,hn⟩
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

private theorem continuous_cumulative_of_symmetric_window_integrable {N : ℕ}
    {f : ℝ → Fin N → ℝ}
    (h : ∀ n : ℕ, IntegrableOn f (Icc (-(n:ℝ)) n) volume) :
    Continuous (fun t : ℝ≥0 => ∫ r in (0:ℝ)..(t:ℝ), f r) := by
  have hInt (a b : ℝ) : IntervalIntegrable f volume a b := by
    obtain ⟨n,hn⟩ := exists_nat_ge (max |a| |b|)
    have hIn (z : ℝ) (hz : z ∈ uIcc a b) : z ∈ Icc (-(n:ℝ)) n := by
      have ha := (le_max_left |a| |b|).trans hn
      have hb := (le_max_right |a| |b|).trans hn
      rcases (mem_uIcc.mp hz) with hz | hz
      · exact ⟨(neg_le_of_abs_le ha).trans hz.1,hz.2.trans (le_of_abs_le hb)⟩
      · exact ⟨(neg_le_of_abs_le hb).trans hz.1,hz.2.trans (le_of_abs_le ha)⟩
    exact ((h n).mono_set hIn).intervalIntegrable
  exact (intervalIntegral.continuous_primitive hInt 0).comp NNReal.continuous_coe

/-- The deterministic cumulative additive relation. The drift is tested
on all finite windows after extending the path constantly to negative
times via `Real.toNNReal`. -/
def clockedCumulativeAdditiveSolutionGraph {N : ℕ} (clock : ℝ≥0 → ℝ≥0) (V U : Set (Fin N → ℝ))
    (Φ drift : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    Set (C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)) :=
  {p | p.2 0 = x ∧ (∀ t, p.2 t ∈ V) ∧ (∀ t > 0, p.2 t ∈ U) ∧
    (∀ n : ℕ, IntegrableOn (fun r : ℝ => drift (p.2 r.toNNReal)) (Icc (-(n:ℝ)) n) volume) ∧
    ∀ t, Φ (p.2 (clock t))-Φ x = p.1 (clock t)-p.1 0 +
      ∫ r in (0:ℝ)..(clock t:ℝ), drift (p.2 r.toNNReal)}

/-- The untruncated additive equation, with its positive-time support and
local drift integrability included. -/
def cumulativeAdditiveSolutionGraph {N : ℕ} (V U : Set (Fin N → ℝ))
    (Φ drift : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    Set (C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)) :=
  clockedCumulativeAdditiveSolutionGraph id V U Φ drift x

/-- Measurability of the exact cumulative equation uses local drift
integrability and continuity to pass from a countable dense time set to
all times. The positivity event retains its compact-window quantifiers. -/
theorem measurableSet_clockedCumulativeAdditiveSolutionGraph {N : ℕ}
    (clock : ℝ≥0 → ℝ≥0) (hClock : Continuous clock)
    {V U : Set (Fin N → ℝ)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ drift : (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : Measurable Φ) (hΦCont : ContinuousOn Φ V) (hDrift : Measurable drift)
    (x : Fin N → ℝ) : MeasurableSet (clockedCumulativeAdditiveSolutionGraph clock V U Φ drift x) := by
  let Path := C(ℝ≥0,Fin N → ℝ)
  let f (p : Path × Path) (r : ℝ) := drift (p.2 r.toNNReal)
  have hEval : Measurable (fun p : (Path × Path) × ℝ => p.1.2 p.2.toNNReal) := by
    exact (show Continuous (fun p : (Path × Path) × ℝ => p.1.2 p.2.toNNReal) by fun_prop).measurable
  have hF : StronglyMeasurable (Function.uncurry f) := (hDrift.comp hEval).stronglyMeasurable
  have hInt (n : ℕ) : MeasurableSet {p : Path × Path |
      IntegrableOn (f p) (Icc (-(n:ℝ)) n) volume} :=
    measurableSet_integrable (μ := volume.restrict (Icc (-(n:ℝ)) n)) hF
  have hIntegral (t : ℝ≥0) : Measurable (fun p : Path × Path => ∫ r in (0:ℝ)..(t:ℝ), f p r) := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (hF.integral_prod_right (ν := volume.restrict (Ioc (0:ℝ) (t:ℝ)))).measurable
  have hEq (t : ℝ≥0) : MeasurableSet {p : Path × Path |
      Φ (p.2 t)-Φ x = p.1 t-p.1 0+∫ r in (0:ℝ)..(t:ℝ), f p r} :=
    measurableSet_eq_fun
      ((hΦ.comp ((ContinuousMap.measurable_eval t).comp measurable_snd)).sub measurable_const)
      ((((ContinuousMap.measurable_eval t).comp measurable_fst).sub
        ((ContinuousMap.measurable_eval 0).comp measurable_fst)).add (hIntegral t))
  have hGraph : clockedCumulativeAdditiveSolutionGraph clock V U Φ drift x =
      {p : Path × Path | p.2 0 = x} ∩
      (Prod.snd ⁻¹' {q : Path | ∀ t, q t ∈ V}) ∩
      (Prod.snd ⁻¹' {q : Path | ∀ t > 0, q t ∈ U}) ∩
      (⋂ n : ℕ, {p : Path × Path | IntegrableOn (f p) (Icc (-(n:ℝ)) n) volume}) ∩
      (⋂ n : ℕ, {p : Path × Path | Φ (p.2 (clock (denseSeq ℝ≥0 n)))-Φ x =
        p.1 (clock (denseSeq ℝ≥0 n))-p.1 0+∫ r in (0:ℝ)..(clock (denseSeq ℝ≥0 n):ℝ), f p r}) := by
    ext p
    simp only [clockedCumulativeAdditiveSolutionGraph,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter]
    constructor
    · intro hp
      exact ⟨⟨⟨⟨hp.1,hp.2.1⟩,hp.2.2.1⟩,hp.2.2.2.1⟩,fun n => hp.2.2.2.2 _⟩
    · rintro ⟨⟨⟨⟨hStart,hLive⟩,hStrict⟩,hIntegrable⟩,hDense⟩
      refine ⟨hStart,hLive,hStrict,hIntegrable,?_⟩
      have hLeft : Continuous (fun t => Φ (p.2 (clock t))-Φ x) :=
        ((hΦCont.comp_continuous p.2.continuous (fun t => hLive t)).comp hClock).sub continuous_const
      have hRight : Continuous (fun t => p.1 (clock t)-p.1 0+∫ r in (0:ℝ)..(clock t:ℝ), f p r) :=
        ((p.1.continuous.comp hClock).sub continuous_const).add
          ((continuous_cumulative_of_symmetric_window_integrable hIntegrable).comp hClock)
      exact congrFun ((denseRange_denseSeq (α := ℝ≥0)).equalizer hLeft hRight (funext hDense))
  rw [hGraph]
  exact (((((ContinuousMap.measurable_eval 0).comp measurable_snd) (measurableSet_singleton x)).inter
    ((measurableSet_continuousPath_stays_open V hV).preimage measurable_snd)).inter
    ((measurableSet_continuousPath_positive_stays_open U hU).preimage measurable_snd)).inter
    (MeasurableSet.iInter hInt) |>.inter (MeasurableSet.iInter fun n => hEq (clock (denseSeq ℝ≥0 n)))

theorem measurableSet_cumulativeAdditiveSolutionGraph {N : ℕ}
    {V U : Set (Fin N → ℝ)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ drift : (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : Measurable Φ) (hΦCont : ContinuousOn Φ V) (hDrift : Measurable drift)
    (x : Fin N → ℝ) : MeasurableSet (cumulativeAdditiveSolutionGraph V U Φ drift x) :=
  measurableSet_clockedCumulativeAdditiveSolutionGraph id continuous_id hV hU hΦ hΦCont hDrift x

/-- A finite prefix is represented on the same Polish path space by
constant tails. Its equation is imposed only through the horizon. -/
def finiteCumulativeAdditiveSolutionGraph {N : ℕ} (T : ℝ≥0) (V U : Set (Fin N → ℝ))
    (Φ drift : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    Set (C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)) :=
  clockedCumulativeAdditiveSolutionGraph (fun t => min t T) V U Φ drift x ∩
    {p | (∀ t, p.1 t = p.1 (min t T)) ∧ ∀ t, p.2 t = p.2 (min t T)}

/-- Restrict a path to a deterministic horizon and extend its terminal
value constantly. -/
def flatContinuousPath {E : Type*} [TopologicalSpace E] (T : ℝ≥0) (f : C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  ⟨fun t => f (min t T),f.continuous.comp (continuous_id.min continuous_const)⟩

theorem measurable_flatContinuousPath {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] (T : ℝ≥0) :
    Measurable (flatContinuousPath (E := E) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (min t T)

/-- Restriction to any positive horizon preserves the actual additive
equation and its locally integrable drift. -/
theorem flatContinuousPath_mem_finiteCumulativeAdditiveSolutionGraph {N : ℕ}
    {T : ℝ≥0} (hT : 0 < T) {V U : Set (Fin N → ℝ)}
    {Φ drift : (Fin N → ℝ) → (Fin N → ℝ)} {x : Fin N → ℝ}
    {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)}
    (hp : p ∈ cumulativeAdditiveSolutionGraph V U Φ drift x) :
    (flatContinuousPath T p.1,flatContinuousPath T p.2) ∈
      finiteCumulativeAdditiveSolutionGraph T V U Φ drift x := by
  classical
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa only [flatContinuousPath,ContinuousMap.coe_mk,zero_min] using hp.1
  · intro t
    exact hp.2.1 (min t T)
  · intro t ht
    exact hp.2.2.1 (min t T) (lt_min ht hT)
  · intro n
    let f (r : ℝ) := drift (p.2 r.toNNReal)
    let g (r : ℝ) := drift (p.2 T)
    have hF : IntegrableOn f (Icc (-(n:ℝ)) n) volume := hp.2.2.2.1 n
    have hG : IntegrableOn g (Icc (-(n:ℝ)) n) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_ne_top)
    have hP : Integrable ((Iic (T:ℝ)).piecewise f g) (volume.restrict (Icc (-(n:ℝ)) n)) :=
      Integrable.piecewise measurableSet_Iic.nullMeasurableSet hF.integrableOn hG.integrableOn
    apply hP.congr
    exact ae_of_all _ fun r => by
      by_cases hr : r ≤ (T:ℝ)
      · have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr
        simp only [Set.piecewise,mem_Iic,hr,ite_true,flatContinuousPath,ContinuousMap.coe_mk,
          min_eq_left hle,f]
      · have hle : T ≤ r.toNNReal := by
          exact_mod_cast ((Real.coe_toNNReal r (T.coe_nonneg.trans (not_le.mp hr).le)).symm ▸ (not_le.mp hr).le)
        simp only [Set.piecewise,mem_Iic,hr,ite_false,flatContinuousPath,ContinuousMap.coe_mk,
          min_eq_right hle,g]
  · intro t
    have he := hp.2.2.2.2 (min t T)
    change Φ (p.2 (min t T))-Φ x = p.1 (min t T)-p.1 0+_ at he
    change Φ (p.2 (min (min t T) T))-Φ x = p.1 (min (min t T) T)-p.1 (min 0 T)+_
    simp only [min_assoc,min_self,zero_min]
    rw [he]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [id_eq] at hr
    rw [uIcc_of_le (min t T).coe_nonneg] at hr
    have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (by exact_mod_cast min_le_right t T))
    simp only [flatContinuousPath,ContinuousMap.coe_mk,min_eq_left hle]
  · intro t
    simp only [flatContinuousPath,ContinuousMap.coe_mk,min_assoc,min_self]
  · intro t
    simp only [flatContinuousPath,ContinuousMap.coe_mk,min_assoc,min_self]

theorem measurableSet_finiteCumulativeAdditiveSolutionGraph {N : ℕ}
    (T : ℝ≥0) {V U : Set (Fin N → ℝ)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ drift : (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : Measurable Φ) (hΦCont : ContinuousOn Φ V) (hDrift : Measurable drift)
    (x : Fin N → ℝ) : MeasurableSet (finiteCumulativeAdditiveSolutionGraph T V U Φ drift x) := by
  have hFlat : MeasurableSet {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ) |
      (∀ t, p.1 t = p.1 (min t T)) ∧ ∀ t, p.2 t = p.2 (min t T)} := by
    have hEq : {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ) |
        (∀ t, p.1 t = p.1 (min t T)) ∧ ∀ t, p.2 t = p.2 (min t T)} =
        (⋂ t : ℝ≥0, {p | p.1 t = p.1 (min t T)}) ∩
          (⋂ t : ℝ≥0, {p | p.2 t = p.2 (min t T)}) := by
      ext p
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [hEq]
    exact ((isClosed_iInter fun t => isClosed_eq
      ((continuous_eval_const t).comp continuous_fst)
      ((continuous_eval_const (min t T)).comp continuous_fst)).inter
      (isClosed_iInter fun t => isClosed_eq
        ((continuous_eval_const t).comp continuous_snd)
        ((continuous_eval_const (min t T)).comp continuous_snd))).measurableSet
  exact (measurableSet_clockedCumulativeAdditiveSolutionGraph (fun t => min t T)
    (continuous_id.min continuous_const) hV hU hΦ hΦCont hDrift x).inter hFlat

#print axioms measurableSet_continuousPath_positive_stays_open
#print axioms measurableSet_cumulativeAdditiveSolutionGraph

end ExactSolIPS
