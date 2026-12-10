module

public import InterlacingDiffusions.Stochastic.InterlacingContactAtomlessness
public import InterlacingDiffusions.Stochastic.TwoLevelCompactStages

/-! Fixed-time strictness of every genuine moving wall in the constructed
compact X/Y stages. The comparison uses the same Brownian coordinate for
each autonomous wall as the common stage construction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (y i)}
  (F : ∀ i, ScalarInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) (E i))
  (w : InterlacingWallIndices ι (Fin (n+1)))
  (δ : ℕ → ℝ) (outer inner : ScalarInteriorExhaustion I (y 0))
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {x : ι → I}

open LaguerreGeneral.Internal

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => lower F w δ outer
local notation "hi" => upper F w δ outer
local notation "clockY" => DualInterlacingClock.stageClock F
local notation "rawY" => DualInterlacingClock.raw F

/-- At any fixed positive time before a joint compact cutoff, every
specified moving-wall inequality of the actual chart is strict almost surely.
The cutoff can be any restriction of the common Y stage clock. -/
theorem ae_strict_movingWalls_of_regular
    (R : ScalarDiffusionRegularOn a b I)
    (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
    (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ)
    (S : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
      (lo j) (hi j) (fun i _ => (x i).val))
    (κ : Ω → ℝ≥0) (hκ : ∀ᵐ ω ∂P, κ ω ≤ clockY (δ j) j ω)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ ω →
      (∀ i k, w.lower i = some k → rawY j t ω k < (S.equation i).path t ω) ∧
      (∀ i k, w.upper i = some k → (S.equation i).path t ω < rawY j t ω k) := by
  have hκX : ∀ᵐ ω ∂P, κ ω ≤ scalarInteriorHorizon j :=
    hκ.mono fun ω h => h.trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω)
  let X i := (S.equation i).restrictPrefix κ hκX (lo j i) (hi j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let Y k := (DualInterlacingClock.equations F (δ j) j k).scalarRestrict κ hκ
  have hX (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (X i).path s ω ∈ Icc (outer.lower j) (outer.upper j) :=
    Eventually.of_forall fun ω s _ => S.domain i ω s
  have hYPath (k : Fin (n+1)) (s : ℝ≥0) (ω : Ω) : (Y k).path s ω = rawY j s ω k := rfl
  have hY (k : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (Y k).path s ω ∈ Icc (outer.lower j) (outer.upper j) := by
    filter_upwards [hκ] with ω h s hs
    have hEq := congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω (hs.trans h)) k
    rw [hYPath,← hEq]
    have hI := hYIn j k (DualInterlacingClock.walls_bounds F (δ j) j ω s k)
    exact ⟨((hPad j).1.trans hI.1).le,(hI.2.trans (hPad j).2).le⟩
  have hSep : ∀ᵐ ω ∂P, t ≤ κ ω → ∀ i, lo j i ω t < hi j i ω t :=
    Eventually.of_forall fun ω _ i => lower_lt_upper F w δ outer inner hPad hYIn hδ hGap j ω t i
  have hL (i : ι) (k : Fin (n+1)) (hik : w.lower i = some k) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ ω, lo j i ω s = (Y k).path s ω := by
    filter_upwards [hκ] with ω h s hs
    simp only [lower,InterlacingWallIndices.wall,hik,DualInterlacingClock.wallPath_apply,hYPath]
    exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω (hs.trans h)) k
  have hU (i : ι) (k : Fin (n+1)) (hik : w.upper i = some k) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ ω, hi j i ω s = (Y k).path s ω := by
    filter_upwards [hκ] with ω h s hs
    simp only [upper,InterlacingWallIndices.wall,hik,DualInterlacingClock.wallPath_apply,hYPath]
    exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω (hs.trans h)) k
  have hBase : y 0 ∈ I := outer.inside j ⟨(outer.lower_initial j).le,(outer.upper_initial j).le⟩
  have hOuter : outer.lower j < outer.upper j := (outer.lower_initial j).trans (outer.upper_initial j)
  exact ae_strict_movingWall_incidence_of_regular X Y hInd R hBase hOuter (outer.inside j)
    hX hY ht hSep (fun i k => w.lower i = some k) (fun i k => w.upper i = some k) hL hU

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
