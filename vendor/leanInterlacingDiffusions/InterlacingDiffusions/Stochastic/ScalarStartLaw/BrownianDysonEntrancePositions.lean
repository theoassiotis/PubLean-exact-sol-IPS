module

public import InterlacingDiffusions.Reflection.ClosedGelfandTsetlinMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayInitialLaw

/-! Continuous physical Gelfand–Tsetlin positions on a common Brownian
basis at strict and coincident starting points. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

/-- Continue a finite array by repeating the last entry at each next row. -/
private def extendRows (N : ℕ) (x : ∀ n, Fin (n+1) → ℝ) : ∀ n, Fin (n+1) → ℝ
  | 0 => x 0
  | n+1 => if n < N then x (n+1) else
    let y := extendRows N x n
    Fin.snoc y (y (Fin.last n))

private theorem extendRows_eq {N : ℕ} {x : ∀ n, Fin (n+1) → ℝ} {n : ℕ} (hn : n ≤ N) :
    extendRows N x n = x n := by
  cases n with
  | zero => rw [extendRows]
  | succ n => rw [extendRows, ite_eq_left (Nat.lt_of_succ_le hn)]

private theorem snoc_interlaces {n : ℕ} {x : Fin (n+1) → ℝ} (hx : Monotone x) :
    unequalInterlaces (Fin.snoc x (x (Fin.last n))) x := by
  intro i
  constructor
  · simp only [InterlacingDiffusions.lower, Fin.snoc_castSucc, le_refl]
  · change x i ≤ (Fin.snoc x (x (Fin.last n)) : Fin (n+2) → ℝ) i.succ
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last]
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hx j.castSucc_le_succ

private theorem extendRows_monotone (N : ℕ) (x : ∀ n, Fin (n+1) → ℝ)
    (hx : ∀ n, Monotone (x n)) : ∀ n, Monotone (extendRows N x n) := by
  intro n
  induction n with
  | zero => simpa only [extendRows] using hx 0
  | succ n ih =>
    by_cases hn : n < N
    · simpa only [extendRows, ite_eq_left hn] using hx (n+1)
    · rw [extendRows, ite_eq_right hn]
      exact Fin.monotone_iff_le_succ.mpr fun i =>
        ((snoc_interlaces ih i).1).trans (snoc_interlaces ih i).2

private theorem extendRows_interlaces (N : ℕ) (x : ∀ n, Fin (n+1) → ℝ)
    (hm : ∀ n, Monotone (x n)) (hx : ∀ n < N, unequalInterlaces (x (n+1)) (x n))
    (n : ℕ) : unequalInterlaces (extendRows N x (n+1)) (extendRows N x n) := by
  by_cases hn : n < N
  · rw [extendRows_eq (Nat.succ_le_of_lt hn), extendRows_eq hn.le]
    exact hx n hn
  · rw [extendRows, ite_eq_right hn]
    exact snoc_interlaces (extendRows_monotone N x hm n)

private theorem measurable_extendRows {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (x : Ω → ∀ n, Fin (n+1) → ℝ) (hx : ∀ n i, Measurable (fun ω => x ω n i)) :
    ∀ n i, Measurable (fun ω => extendRows N (x ω) n i) := by
  intro n
  induction n with
  | zero => simpa only [extendRows] using hx 0
  | succ n ih =>
    intro i
    by_cases hn : n < N
    · simpa only [extendRows, ite_eq_left hn] using hx (n+1) i
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [extendRows, ite_eq_right hn, Fin.snoc_last] using ih (Fin.last n)
      · simpa only [extendRows, ite_eq_right hn, Fin.snoc_castSucc] using ih j

/-- A continuous Brownian driver version, with its initial value subtracted.
The other branch is used only on the null set where the given driver is
not continuous. -/
@[no_expose]
def driverPath (N : ℕ) (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N))
    (n : ℕ) (i : Fin (n+1)) : C(ℝ≥0, ℝ) := by
  classical
  let B := fun t => constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p
  exact if h : Continuous B then ⟨fun t => B t - B 0, h.sub continuous_const⟩ else 0

theorem driverPath_zero (N : ℕ) (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N))
    (n : ℕ) (i : Fin (n+1)) : driverPath N p n i 0 = 0 := by
  classical
  by_cases h : Continuous (fun t => constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p)
  · simp [driverPath, h]
  · simp [driverPath, h]

attribute [local instance] constructedBrownianDriverMeasure_probability

private theorem driverPath_ae (N : ℕ) (n : ℕ) (i : Fin (n+1)) :
    ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N),
      ∀ t, driverPath N p n i t =
        constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p := by
  let B := (constructedBrownianDrivers_contract (BrownianGTDriverIndex N)).1
    (brownianGTDriverIndex N n i)
  filter_upwards [B.cont, B.eval_zero_ae_eq_zero] with p hp h0 t
  simp [driverPath, hp, h0]

private theorem measurable_driverPath (N n : ℕ) (i : Fin (n+1)) (t : ℝ≥0) :
    Measurable (fun p => driverPath N p n i t) := by
  let : (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)).IsComplete :=
    constructedBrownianDriverMeasure_complete _
  apply (aemeasurable_iff_measurable (μ := constructedBrownianDriverMeasure (BrownianGTDriverIndex N))).mp
  apply (constructedCouplingDriver_measurable _ (brownianGTDriverIndex N n i) t).aemeasurable.congr
  exact (driverPath_ae N n i).mono fun p hp => (hp t).symm

private def initialPositions {N : ℕ} (ν : Measure (GTInteriorRow univ N)) (c : ℝ)
    (p : BrownianGTCanonicalSample ν) (n : ℕ) : Fin (n+1) → ℝ := by
  classical
  exact if ∀ j < N, unequalInterlaces (brownianGTCanonicalInitial ν (j+1) p).val
      (brownianGTCanonicalInitial ν j p).val then
    extendRows N (fun j => (brownianGTCanonicalInitial ν j p).val) n
  else fun _ => c

private theorem initialPositions_interlaces {N : ℕ} (ν : Measure (GTInteriorRow univ N))
    (c : ℝ) (p : BrownianGTCanonicalSample ν) (n : ℕ) :
    unequalInterlaces (initialPositions ν c p (n+1)) (initialPositions ν c p n) := by
  classical
  by_cases h : ∀ j < N, unequalInterlaces (brownianGTCanonicalInitial ν (j+1) p).val
      (brownianGTCanonicalInitial ν j p).val
  · simpa only [initialPositions, ite_eq_left h] using
      extendRows_interlaces N _ (fun j =>
        (brownianGTCanonicalInitial ν j p).property.1.monotone) h n
  · simp only [initialPositions, ite_eq_right h]
    exact fun _ => ⟨le_rfl, le_rfl⟩

private theorem initialPositions_ae {N : ℕ} (ν : Measure (GTInteriorRow univ N))
    [IsProbabilityMeasure ν] (c : ℝ) :
    ∀ᵐ p ∂brownianGTCanonicalMeasure ν, ∀ n ≤ N,
      initialPositions ν c p n = (brownianGTCanonicalInitial ν n p).val := by
  filter_upwards [brownianGTCanonicalInitial_interlaces ν] with p hp n hn
  rw [initialPositions, ite_eq_left hp, extendRows_eq hn]

/-- Driving paths for the strict approximating array. This makes only
almost-sure changes to the initial data and to the original drivers. -/
@[no_expose]
def strictInputs {N : ℕ} (ν : Measure (GTInteriorRow univ N)) (c : ℝ)
    (p : BrownianGTCanonicalSample ν) : ClosedGTInputs where
  path n i := ContinuousMap.const _ (initialPositions ν c p n i) + driverPath N p.2 n i
  initial n := by
    simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, driverPath_zero, add_zero]
      using initialPositions_interlaces ν c p n

/-- Driving paths for the array started at the common point. -/
def coincidentInputs (N : ℕ) (c : ℝ)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) : ClosedGTInputs where
  path n i := ContinuousMap.const _ c + driverPath N p n i
  initial n := by
    intro i
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, driverPath_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩


theorem strictInputs_ae {N : ℕ} (ν : Measure (GTInteriorRow univ N)) [IsProbabilityMeasure ν]
    (c : ℝ) :
    ∀ᵐ p ∂brownianGTCanonicalMeasure ν, ∀ n ≤ N, ∀ i t,
      (strictInputs ν c p).path n i t = (brownianGTCanonicalInitial ν n p).val i +
        brownianGTCanonicalDriver ν n i t p := by
  have hMap : MeasurePreserving (fun p : BrownianGTCanonicalSample ν => p.2)
      (brownianGTCanonicalMeasure ν) (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) :=
    (measurePreserving_snd (μ := brownianGTInitialMeasure ν)).comp
      (completion_toRaw_measurePreserving ((brownianGTInitialMeasure ν).prod
        (constructedBrownianDriverMeasure (BrownianGTDriverIndex N))))
  have hdriver : ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N), ∀ n i t,
      driverPath N p n i t = constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => driverPath_ae N n i
  filter_upwards [initialPositions_ae ν c, hMap.quasiMeasurePreserving.ae hdriver] with p hinit hBp
  intro n hn i t
  change initialPositions ν c p n i + driverPath N p.2 n i t = _
  rw [hinit n hn, hBp n i t]
  rfl


theorem coincidentInputs_ae (N : ℕ) (c : ℝ) :
    ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N), ∀ n i t,
      (coincidentInputs N c p).path n i t =
        c + constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p := by
  have hdriver : ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N), ∀ n i t,
      driverPath N p n i t = constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => driverPath_ae N n i
  filter_upwards [hdriver] with p hp n i t
  change c + driverPath N p n i t = _
  rw [hp n i t]

/-- The physical row as a function of the common Brownian drivers. -/
def coincidentRow (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) : Fin (n+1) → ℝ :=
  fun i => closedGTMap (coincidentInputs N c p) n i t

theorem measurable_coincidentRow (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (coincidentRow N c n t) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (ConstructedBrownianDriverSpace (BrownianGTDriverIndex N))) :=
    Filtration.const ℝ≥0 _ le_rfl
  have hm : ∀ k i, Adapted F (fun t p => (coincidentInputs N c p).path k i t) := by
    intro k i t
    exact measurable_const.add (measurable_driverPath N k i t)
  exact measurable_pi_iff.mpr fun i => adapted_closedGTMap F (coincidentInputs N c) hm n i t

theorem coincidentRow_zero (N : ℕ) (c : ℝ) (n : ℕ)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) :
    coincidentRow N c n 0 p = fun _ => c := by
  funext i
  change closedGTMap (coincidentInputs N c p) n i 0 = _
  rw [closedGTMap_initial]
  simp [coincidentInputs, driverPath_zero]

theorem continuous_coincidentRow (N : ℕ) (c : ℝ) (n : ℕ)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) :
    Continuous (fun t => coincidentRow N c n t p) :=
  continuous_pi fun i => (closedGTMap (coincidentInputs N c p) n i).continuous

theorem coincidentRow_interlaces (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) :
    unequalInterlaces (coincidentRow N c (n+1) t p) (coincidentRow N c n t p) :=
  closedGTMap_interlaces (coincidentInputs N c p) n t


/-- On the common Brownian basis, all the strict-start positions converge
to the coincident positions, uniformly at all times in each coordinate. -/
theorem ae_strictInputs_stability (N : ℕ) (c : ℝ) :
    ∀ᵐ ω ∂measure N c, ∀ k n, n ≤ N → ∀ i t,
      |closedGTMap (strictInputs (startLaw N c k) c (approximation N c k ω)) n i t -
        coincidentRow N c n t ω.2 i| ≤ (2 * (n : ℝ) + 1) * (spacing k * (N : ℝ)) := by
  have hh (k : ℕ) :
      ∀ᵐ p ∂brownianGTCanonicalMeasure (startLaw N c k), ∀ n ≤ N, ∀ i,
        |initialPositions (startLaw N c k) c p n i - c| ≤ spacing k * (N : ℝ) := by
    have hb : ∀ i, |(top N c k).val i - c| ≤ spacing k * (N : ℝ) := by
      intro i
      have h := top_bounds N c k i
      rw [abs_of_nonneg (sub_nonneg.mpr h.1), sub_le_iff_le_add]
      simpa only [add_comm c] using h.2
    filter_upwards [initialPositions_ae (startLaw N c k) c,
      brownianGTCanonicalInitial_dirac_bound (top N c k) c (spacing k * (N : ℝ)) hb]
      with p hi hp n hn i
    rw [hi n hn]
    exact hp n hn i
  filter_upwards [ae_all_iff.mpr (fun k => (measurePreserving_approximation N c k).quasiMeasurePreserving.ae (hh k))]
    with ω hω k n hn i t
  apply closedGTMap_stability _ _ (mul_nonneg (spacing_pos k).le (by positivity)) t n ?_ i t le_rfl
  intro j hj q s hs
  change |(initialPositions (startLaw N c k) c (approximation N c k ω) j q +
    driverPath N ω.2 j q s) - (c + driverPath N ω.2 j q s)| ≤ _
  rw [add_sub_add_right_eq_sub]
  exact hω k j (hj.trans hn) q

theorem ae_tendsto_strictPositions (N : ℕ) (c : ℝ) :
    ∀ᵐ ω ∂measure N c, ∀ n, n ≤ N → ∀ t,
      Tendsto (fun k i =>
        closedGTMap (strictInputs (startLaw N c k) c (approximation N c k ω)) n i t)
        atTop (𝓝 (coincidentRow N c n t ω.2)) := by
  filter_upwards [ae_strictInputs_stability N c] with ω hω n hn t
  apply tendsto_pi_nhds.mpr
  intro i
  have hr : Tendsto (fun k => (2 * (n : ℝ) + 1) * (spacing k * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (spacing_tendsto.mul_const (N : ℝ)).const_mul (2 * (n : ℝ) + 1)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hr
  rw [Real.dist_eq]
  exact hω k n hn i t

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
