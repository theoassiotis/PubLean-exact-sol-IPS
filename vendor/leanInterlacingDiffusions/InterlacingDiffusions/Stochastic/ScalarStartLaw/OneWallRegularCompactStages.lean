module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStages
public import InterlacingDiffusions.Analysis.ScalarOneWallExhaustion
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts

/-! Actual compact upper stages for one genuine regular reflecting end.
The opposing open end uses strictly padded artificial walls. Ranked walls
are always the actual autonomous lower trajectories through their cutoff. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {ι : Type*} {n : ℕ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {E : ∀ k, ScalarInteriorExhaustion I (y k)} {x : ι → ℝ}

/-- Two nested upper charts with a common physical reflecting endpoint,
containing all the supplied lower charts and the actual upper starts. -/
structure Charts {ι : Type*} {n : ℕ} {I : Set ℝ} (isLower : Bool) (wall : ℝ)
    {y : Fin (n+1) → ℝ} (E : ∀ k, ScalarInteriorExhaustion I (y k)) (x : ι → ℝ) where
  innerInterior : ScalarInteriorExhaustion I (y 0)
  outerInterior : ScalarInteriorExhaustion I (y 0)
  connected : OrdConnected I
  wall_mem : wall ∈ closure I
  wall_side : ∀ v ∈ I, if isLower then wall < v else v < wall
  y_inside : ∀ j k, Icc ((E k).lower j) ((E k).upper j) ⊆
    Ioo (innerInterior.lower j) (innerInterior.upper j)
  x_inside : ∀ j i, x i ∈ insert wall (Ioo (innerInterior.lower j) (innerInterior.upper j))
  padded : ∀ j, outerInterior.lower j < innerInterior.lower j ∧ innerInterior.upper j < outerInterior.upper j

/-- A finite collection of actual autonomous charts can be enclosed in
one pair of nested regular reflecting charts. The physical wall can
itself be an upper initial value. -/
theorem exists_charts [Finite ι]
    (E : ∀ k, ScalarInteriorExhaustion I (y k)) (x : ι → ℝ)
    (hI : OrdConnected I) (hwall : wall ∈ closure I)
    (hside : ∀ v ∈ I, if isLower then wall < v else v < wall)
    (hx : ∀ i, x i ∈ insert wall I) : Nonempty (Charts isLower wall E x) := by
  classical
  let K := E 0
  let A (j : ℕ) := (range (fun k => (E k).lower j) ∪ range (fun k => (E k).upper j)) ∪ (range x ∩ I)
  have hFin (j : ℕ) : (A j).Finite :=
    ((finite_range _).union (finite_range _)).union ((finite_range x).subset inter_subset_left)
  have hI' (j : ℕ) : A j ⊆ I := by
    rintro z ((⟨k,rfl⟩ | ⟨k,rfl⟩) | hz)
    · exact (E k).inside j ⟨le_rfl,((E k).lower_initial j |>.trans ((E k).upper_initial j)).le⟩
    · exact (E k).inside j ⟨((E k).lower_initial j |>.trans ((E k).upper_initial j)).le,le_rfl⟩
    · exact hz.2
  choose J hJ using fun j => K.eventually_contains_compact (hFin j).isCompact (hI' j)
  let index (j : ℕ) := max j ((Finset.range (j+1)).sup J)
  have hIndex : Monotone index := fun j k hjk =>
    max_le_max hjk (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hjk 1)))
  let inner := K.reindex index hIndex (fun _ => le_max_left _ _)
  have hInside (j : ℕ) : A j ⊆ Ioo (inner.lower j) (inner.upper j) :=
    hJ j (index j) ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (le_max_right _ _))
  obtain ⟨outer,hPad⟩ := inner.exists_strictly_padded
  refine ⟨⟨inner,outer,hI,hwall,hside,?_,?_,hPad⟩⟩
  · intro j k z hz
    have hlo := hInside j (Or.inl (Or.inl (mem_range_self k)))
    have hup := hInside j (Or.inl (Or.inr (mem_range_self k)))
    exact ⟨hlo.1.trans_le hz.1,hz.2.trans_lt hup.2⟩
  · intro j i
    rcases hx i with he | hI
    · exact Or.inl he
    · exact Or.inr (hInside j (Or.inr ⟨mem_range_self i,hI⟩))

namespace Charts

variable (C : Charts isLower wall E x)

/-- The smaller closed chart, with the genuine regular side fixed. -/
def inner : ScalarOneWallExhaustion I isLower wall :=
  ScalarOneWallExhaustion.ofInterior C.innerInterior C.connected C.wall_mem C.wall_side

/-- The larger closed chart, whose artificial side strictly pads the smaller. -/
def outer : ScalarOneWallExhaustion I isLower wall :=
  ScalarOneWallExhaustion.ofInterior C.outerInterior C.connected C.wall_mem C.wall_side

theorem inner_outer_bounds (j : ℕ) : C.outer.lower j ≤ C.inner.lower j ∧ C.inner.upper j ≤ C.outer.upper j := by
  by_cases hc : isLower = true
  · simpa only [inner,outer,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,
      ScalarOneWallExhaustion.ofInterior,hc,ite_true] using
        And.intro (le_rfl : wall ≤ wall) (C.padded j).2.le
  · have h := Bool.eq_false_of_ne_true hc
    simpa only [inner,outer,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,
      ScalarOneWallExhaustion.ofInterior,h,Bool.false_eq_true,ite_false] using
        And.intro (C.padded j).1.le (le_rfl : wall ≤ wall)

theorem lower_pad (j : ℕ) (h : isLower = false) : C.outer.lower j < C.inner.lower j := by
  simpa only [inner,outer,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.ofInterior,
    h,Bool.false_eq_true,ite_false] using (C.padded j).1

theorem upper_pad (j : ℕ) (h : isLower = true) : C.inner.upper j < C.outer.upper j := by
  simpa only [inner,outer,ScalarOneWallExhaustion.upper,ScalarOneWallExhaustion.ofInterior,
    h,ite_true] using (C.padded j).2

theorem inner_of_openInterior {j : ℕ} {v : ℝ}
    (hv : v ∈ Ioo (C.innerInterior.lower j) (C.innerInterior.upper j)) :
    v ∈ Ioo (C.inner.lower j) (C.inner.upper j) := by
  have hs := C.wall_side v (C.innerInterior.inside j (Ioo_subset_Icc_self hv))
  by_cases hc : isLower = true
  · simp only [hc,ite_true] at hs
    simpa only [mem_Ioo,inner,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,
      ScalarOneWallExhaustion.ofInterior,hc,ite_true] using And.intro hs hv.2
  · have h := Bool.eq_false_of_ne_true hc
    simp only [h,Bool.false_eq_true,ite_false] at hs
    simpa only [mem_Ioo,inner,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,
      ScalarOneWallExhaustion.ofInterior,h,Bool.false_eq_true,ite_false] using And.intro hv.1 hs

theorem y_mem_inner (j : ℕ) (k : Fin (n+1)) :
    Icc ((E k).lower j) ((E k).upper j) ⊆ Ioo (C.inner.lower j) (C.inner.upper j) :=
  fun _ hv => C.inner_of_openInterior (C.y_inside j k hv)

theorem x_mem_inner (j : ℕ) (i : ι) : x i ∈ Icc (C.inner.lower j) (C.inner.upper j) := by
  rcases C.x_inside j i with he | hv
  · rw [he]
    have hgap := C.inner.lower_lt_upper j
    by_cases hc : isLower = true
    · rw [show C.inner.lower j = wall by simp [ScalarOneWallExhaustion.lower,hc]] at hgap ⊢
      exact ⟨le_rfl,hgap.le⟩
    · have h := Bool.eq_false_of_ne_true hc
      rw [show C.inner.upper j = wall by simp [ScalarOneWallExhaustion.upper,h]] at hgap ⊢
      exact ⟨hgap.le,le_rfl⟩
  · exact Ioo_subset_Icc_self (C.inner_of_openInterior hv)

theorem x_strict_artificial (j : ℕ) (i : ι) : if isLower then x i < C.inner.upper j else C.inner.lower j < x i := by
  rcases C.x_inside j i with he | hv
  · rw [he]
    by_cases hc : isLower = true
    · simpa only [ScalarOneWallExhaustion.upper,hc,ite_true] using C.inner.wall_gap j
    · have h := Bool.eq_false_of_ne_true hc
      simpa only [ScalarOneWallExhaustion.lower,h,Bool.false_eq_true,ite_false] using C.inner.wall_gap j
  · have h := C.inner_of_openInterior hv
    by_cases hc : isLower = true
    · simpa only [hc,ite_true] using h.2
    · simpa only [ite_eq_right hc] using h.1

end Charts

/-- Exterior lower slots at the finite regular reflecting lower end. -/
def physicalLower {κ : Type*} [LT κ] (w : InterlacingWallIndices ι κ) (isLower : Bool) (i : ι) : Bool :=
  isLower && (w.lower i).isNone

/-- Exterior upper slots at the finite regular reflecting upper end. -/
def physicalUpper {κ : Type*} [LT κ] (w : InterlacingWallIndices ι κ) (isLower : Bool) (i : ι) : Bool :=
  !isLower && (w.upper i).isNone

variable {Ω : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ) (C : Charts isLower wall E x)

/-- Genuine ranked walls are unchanged. An exterior slot uses the closed
regular boundary on the selected side and the padded endpoint otherwise. -/
def lower (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) (C.outer.lower j) w.lower

def upper (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) (C.outer.upper j) w.upper

set_option quotPrecheck false
local notation "lo" => lower F w δ C
local notation "hi" => upper F w δ C
local notation "Ywalls" => DualInterlacingClock.walls F
local notation "σ" => (fun r => Real.sqrt (2*a r))

omit [Fintype ι] [Nonempty ι] in
theorem wall_mem_inner (j : ℕ) (ω : Ω) (t : ℝ≥0) (k : Fin (n+1)) :
    Ywalls (δ j) j t ω k ∈ Ioo (C.inner.lower j) (C.inner.upper j) :=
  C.y_mem_inner j k (DualInterlacingClock.walls_bounds F (δ j) j ω t k)

omit [Fintype ι] [Nonempty ι] in
theorem lower_lt_upper (hδ : ∀ j, 0 < δ j)
    (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) : lo j i ω t < hi j i ω t := by
  have hInner (k : Fin (n+1)) := wall_mem_inner F δ C j ω t k
  have hPad := C.inner_outer_bounds j
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply]
      using C.outer.lower_lt_upper j
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using hPad.1.trans_lt (hInner k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using (hInner k).2.trans_le hPad.2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,DualInterlacingClock.wallPath_apply]
      using DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t (w.ordered i k k' hl hu)

omit [Nonempty ι] in
/-- The actual compact upper equations use the source coefficients,
including their continuous (BC+) values at the reflecting end. -/
theorem exists_prefixes
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hInitL : ∀ i k, w.lower i = some k → y k ≤ x i)
    (hInitU : ∀ i k, w.upper i = some k → x i ≤ y k) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j) (lo j) (hi j) (fun i _ => x i)) := by
  have hExists (j : ℕ) := by
    let l := C.outer.lower j
    let u := C.outer.upper j
    have hEnd : (if isLower then l else u) = wall := C.outer.physical_wall j
    have hDOM : Icc l u \ {if isLower then l else u} ⊆ I := by rw [hEnd]; exact C.outer.chart_subset j
    obtain ⟨hB,hσ,hN⟩ := (hEnd.symm ▸ D : ScalarRegularEndpointLimits a b I (if isLower then l else u)).compact_coefficients
      R isLower (C.outer.lower_lt_upper j) hDOM L hb hρ hnoise
    have hYa (k : Fin (n+1)) : Adapted ℱ (fun t ω => DualInterlacingClock.wallPath F (δ j) j k ω t) :=
      fun t => (DualInterlacingClock.wallPath_adapted F (δ j) j k t).measurable
    have hInitLo (i : ι) (ω : Ω) : lo j i ω 0 ≤ x i := by
      cases h : w.lower i with
      | none =>
          simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            (C.inner_outer_bounds j).1.trans (C.x_mem_inner j i).1
      | some k =>
          simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
            DualInterlacingClock.walls_initial] using hInitL i k h
    have hInitHi (i : ι) (ω : Ω) : x i ≤ hi j i ω 0 := by
      cases h : w.upper i with
      | none =>
          simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            (C.x_mem_inner j i).2.trans (C.inner_outer_bounds j).2
      | some k =>
          simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
            DualInterlacingClock.walls_initial] using hInitU i k h
    have hDomain (i : ι) (ω : Ω) (t : ℝ≥0) : l ≤ lo j i ω t ∧ hi j i ω t ≤ u := by
      constructor
      · cases h : w.lower i with
        | none => simp only [l,lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [l,lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
              (C.inner_outer_bounds j).1.trans (wall_mem_inner F δ C j ω t k).1.le
      · cases h : w.upper i with
        | none => simp only [u,upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [u,upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
              (wall_mem_inner F δ C j ω t k).2.le.trans (C.inner_outer_bounds j).2
    exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u
      (C.outer.lower_lt_upper j).le L hB hσ hρ 2
      (by simpa only [NNReal.coe_ofNat] using hN) (fun i _ => x i)
      (fun _ => stronglyMeasurable_const) (lo j) (hi j)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) (scalarInteriorHorizon j)
      (fun i ω t _ => lower_lt_upper F w δ C hδ hGap j ω t i)
      hInitLo hInitHi (fun i ω t _ => hDomain i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
