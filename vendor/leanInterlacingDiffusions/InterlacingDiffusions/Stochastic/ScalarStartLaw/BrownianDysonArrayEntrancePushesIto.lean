module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesMatching

/-! Brownian noise and the actual unit Itô equation on a three-coordinate
positive restart of an interior reflected particle and its two walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The canonical integral of the unit integrand at a prescribed time is
exactly the supplied Brownian increment. -/
theorem continuousLocalIto_one_eq_increment {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ u v, u ≤ v →
      Indep (MeasurableSpace.comap (fun ω => B v ω-B u ω) inferInstance) (ℱ u) P) (T : ℝ≥0) :
    continuousLocalIto hB ℱ hBa hind (fun _ _ => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) T =ᵐ[P] fun ω => B T ω-B 0 ω := by
  let U : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  let hUa : StronglyAdapted ℱ U := fun _ => stronglyMeasurable_const
  let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := Eventually.of_forall fun _ => continuous_const
  have h := MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
    hB ℱ hBa hind U hUa hUc T
  have hs : randomLeftSum B U T = fun (_ : ℕ) ω => B T ω - B 0 ω := by
    funext j ω
    simp only [U,randomLeftSum,simpleItoSum,one_mul]
    rw [Finset.sum_range_sub (fun i => B (uniformItoTime T j i) ω),uniformItoTime_last,uniformItoTime_zero]
  rw [hs] at h
  apply tendstoInMeasure_ae_unique h
  apply tendstoInMeasure_of_tendsto_ae
  · intro _
    exact (((hBa T).mono (ℱ.le T)).sub ((hBa 0).mono (ℱ.le 0))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => tendsto_const_nhds

/-- The unit canonical stochastic integral uses the actual Stieltjes
versions of both reference pushes at each deterministic horizon. -/
theorem BrownianGTStieltjesPushReadout.ae_unit_ito_equation
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
    {hB : ∀ n i, IsBrownianReal (B n i) P} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
    {hind : ∀ n i u v, u ≤ v →
      Indep (MeasurableSpace.comap (fun ω => B n i v ω-B n i u ω) inferInstance) (ℱ u) P}
    {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n} {N : ℕ}
    {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}
    {G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν} {n : ℕ} {i : Fin (n+2)}
    (R : BrownianGTStieltjesPushReadout G n i) (hn : n < N) (T : ℝ≥0) :
    (fun ω => (G.ref (n+1)).path T ω i - (G.ref (n+1)).path 0 ω i -
      (R.lower ω T - R.upper ω T)) =ᵐ[P]
      continuousLocalIto (hB (n+1) i) ℱ (hBa (n+1) i) (hind (n+1) i)
        (fun _ _ => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) T := by
  filter_upwards [R.readout,G.ae_unit_path_equation (n+1) (Nat.succ_le_of_lt hn),
    continuousLocalIto_one_eq_increment (hB (n+1) i) (hBa (n+1) i) (hind (n+1) i) T]
      with ω hR hG hI
  rw [hI,hG T i,hG 0 i,← (hR T).1,← (hR T).2,← (hR 0).1,← (hR 0).2,R.lower_zero,R.upper_zero]
  ring

namespace BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "F" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)

/-- The lower wall, reflected coordinate, and upper wall in that order. -/
def coincidentIntervalRow (n : ℕ) : Fin 3 → ℕ := ![n,n+1,n]

def coincidentIntervalCoordinate (n : ℕ) (j : Fin n) (i : Fin 3) :
    Fin (coincidentIntervalRow n i+1) := by
  refine Fin.cases (motive := fun k => Fin (coincidentIntervalRow n k+1)) j.castSucc (fun k => ?_) i
  refine Fin.cases (motive := fun k => Fin (coincidentIntervalRow n k.succ+1)) j.castSucc.succ (fun k => ?_) k
  exact Fin.cases (motive := fun k => Fin (coincidentIntervalRow n k.succ.succ+1)) j.succ (fun k => Fin.elim0 k) k

def coincidentIntervalDriverIndex (N n : ℕ) (j : Fin n) (i : Fin 3) : BrownianGTDriverIndex N :=
  brownianGTDriverIndex N (coincidentIntervalRow n i) (coincidentIntervalCoordinate n j i)

theorem coincidentIntervalDriverIndex_injective (N n : ℕ) (hn : n < N) (j : Fin n) :
    Function.Injective (coincidentIntervalDriverIndex N n j) := by
  have hN (i : Fin 3) : coincidentIntervalRow n i ≤ N := by
    fin_cases i
    · exact hn.le
    · exact Nat.succ_le_of_lt hn
    · exact hn.le
  have hDecode (i : Fin 3) : ((coincidentIntervalDriverIndex N n j i).1.val,
      (coincidentIntervalDriverIndex N n j i).2.val) =
      (coincidentIntervalRow n i,(coincidentIntervalCoordinate n j i).val) := by
    rw [coincidentIntervalDriverIndex,brownianGTDriverIndex,dite_eq_left (hN i)]
  intro i k h
  have hP := (hDecode i).symm.trans
    ((congrArg (fun x : BrownianGTDriverIndex N => (x.1.val,x.2.val)) h).trans (hDecode k))
  have hR : coincidentIntervalRow n i = coincidentIntervalRow n k := congrArg Prod.fst hP
  have hI : (coincidentIntervalCoordinate n j i).val = (coincidentIntervalCoordinate n j k).val :=
    congrArg Prod.snd hP
  fin_cases i <;> fin_cases k
  all_goals first
    | rfl
    | (change n = n+1 at hR; omega)
    | (change n+1 = n at hR; omega)
    | (change j.val = j.val+1 at hI; omega)
    | (change j.val+1 = j.val at hI; omega)

/-- The three different literal, recentered drivers on the same basis. -/
def coincidentIntervalDriver (N n : ℕ) (j : Fin n) (s : ℝ≥0) (i : Fin 3) : ℝ≥0 → (Driver N) → ℝ :=
  brownianGTShiftDriver (constructedBrownianGTDriver N) s (coincidentIntervalRow n i)
    (coincidentIntervalCoordinate n j i)

theorem coincidentIntervalDriver_cross_joint (N n : ℕ) (hn : n < N) (j : Fin n) (s : ℝ≥0) :
    let B := coincidentIntervalDriver N n j s
    (∀ i k, i ≠ k → ∀ u v, u ≤ v →
      IndepFun (fun p => B i v p-B i u p) (fun p => B k v p-B k u p) (P N)) ∧
    (∀ i k, i ≠ k → ∀ u v, u ≤ v →
      Indep (MeasurableSpace.comap (fun p => (B i v p-B i u p,B k v p-B k u p)) inferInstance)
        (brownianGTShiftFiltration (F N) s u) (P N)) := by
  let C := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  intro B
  have he (i : Fin 3) (u v : ℝ≥0) (p : Driver N) : B i v p-B i u p =
      constructedBrownianDriver _ (coincidentIntervalDriverIndex N n j i) (s+v) p -
      constructedBrownianDriver _ (coincidentIntervalDriverIndex N n j i) (s+u) p := by
    simp only [B,coincidentIntervalDriver,brownianGTShiftDriver,constructedBrownianGTDriver,
      coincidentIntervalDriverIndex]
    ring
  constructor
  · intro i k hik u v huv
    simp only [he]
    exact C.2.2.2.1 _ _ ((coincidentIntervalDriverIndex_injective N n hn j).ne hik)
      _ _ (add_le_add_right huv s)
  · intro i k hik u v huv
    simp only [he,brownianGTShiftFiltration_apply]
    exact C.2.2.2.2.1 _ _ ((coincidentIntervalDriverIndex_injective N n hn j).ne hik)
      _ _ (add_le_add_right huv s)

/-- The literal physical positions of the same three coordinates. -/
def coincidentIntervalPath (N : ℕ) (c : ℝ) (n : ℕ) (j : Fin n) (s t : ℝ≥0)
    (p : Driver N) (i : Fin 3) : ℝ :=
  coincidentRow N c (coincidentIntervalRow n i) (s+t) p (coincidentIntervalCoordinate n j i)

end BrownianGTCoalescence
end InterlacingDiffusions.Stochastic.ScalarStartLaw
