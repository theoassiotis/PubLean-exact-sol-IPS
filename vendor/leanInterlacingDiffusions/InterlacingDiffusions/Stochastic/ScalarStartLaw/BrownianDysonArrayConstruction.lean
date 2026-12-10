module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArray

/-! The Brownian reference array on the completed product of its
arbitrary strict Gibbs initial distribution and independent drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

local notation "GRow" => GTInteriorRow (univ : Set ℝ)

/-- A strict top row and all lower rows, in the Gibbs order. -/
abbrev BrownianGTInitialArray (N : ℕ) := GRow N × LowerRows GRow N

/-- The finite coordinate indices of the physical driver array. -/
abbrev BrownianGTDriverIndex (N : ℕ) := Σ j : Fin (N+1), Fin (j.val+1)

/-- The Gibbs initial array with an arbitrary upper initial probability. -/
def brownianGTInitialMeasure {N : ℕ} (ν : Measure (GRow N)) : Measure (BrownianGTInitialArray N) :=
  ν ⊗ₘ lowerRowsLink brownianGTLink N

instance brownianGTInitialMeasure_probability {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (brownianGTInitialMeasure ν) := by
  unfold brownianGTInitialMeasure
  infer_instance

local notation "Pdrv" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "ℱdrv" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)

attribute [local instance] constructedBrownianDriverMeasure_probability

abbrev BrownianGTCanonicalSample {N : ℕ} (ν : Measure (GRow N)) :=
  InitialProductSpace (brownianGTInitialMeasure ν) (Pdrv N)

def brownianGTCanonicalMeasure {N : ℕ} (ν : Measure (GRow N)) : Measure (BrownianGTCanonicalSample ν) :=
  ((brownianGTInitialMeasure ν).prod (Pdrv N)).completion

instance brownianGTCanonicalMeasure_probability {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (brownianGTCanonicalMeasure ν) :=
  completion_probability ((brownianGTInitialMeasure ν).prod (Pdrv N))

def brownianGTCanonicalFiltration {N : ℕ} (ν : Measure (GRow N)) : Filtration ℝ≥0
    (inferInstance : MeasurableSpace (BrownianGTCanonicalSample ν)) :=
  initialProductCompleteFiltration (brownianGTInitialMeasure ν) (Pdrv N) (ℱdrv N)

/-- Read the assigned coordinate of a Gibbs initial array. -/
def brownianGTInitialRow (N n : ℕ) (p : BrownianGTInitialArray N) : GRow n :=
  if hn : n ≤ N then (restrictRowArray n N hn p).1 else brownianGTPoint n

theorem measurable_brownianGTInitialRow (N n : ℕ) : Measurable (brownianGTInitialRow N n) := by
  unfold brownianGTInitialRow
  split
  · exact measurable_fst.comp (measurable_restrictRowArray n N _)
  · exact measurable_const

private theorem brownianGTInitialRow_top (N : ℕ) (p : BrownianGTInitialArray N) :
    brownianGTInitialRow N N p = p.1 := by
  cases N <;> simp [brownianGTInitialRow,restrictRowArray]

private theorem brownianGTInitialRow_below {N n : ℕ} (hn : n ≤ N) (p : BrownianGTInitialArray (N+1)) :
    brownianGTInitialRow (N+1) n p = brownianGTInitialRow N n p.2 := by
  simp [brownianGTInitialRow,hn,hn.trans (Nat.le_succ N),restrictRowArray]

private theorem lowerRowsAt_readout_congr {V : Type*} {X Y : ∀ n, ℝ≥0 → V → GRow n}
    {N : ℕ} {p : V} (h : ∀ n < N, X n 0 p = Y n 0 p) :
    lowerRowsAt X 0 N p = lowerRowsAt Y 0 N p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact Prod.ext (h N (Nat.lt_succ_self N))
      (ih fun n hn => h n (hn.trans (Nat.lt_succ_self N)))

private theorem brownianGTInitialRow_lower {V : Type*} (N : ℕ)
    (p : V → BrownianGTInitialArray N) (v : V) :
    lowerRowsAt (fun n _ v => brownianGTInitialRow N n (p v)) 0 N v = (p v).2 := by
  induction N with
  | zero =>
    change PUnit.unit = (p v).2
    cases (p v).2
    rfl
  | succ N ih =>
    change (brownianGTInitialRow (N+1) N (p v),
      lowerRowsAt (fun n _ v => brownianGTInitialRow (N+1) n (p v)) 0 N v) = _
    refine Prod.ext ?_ ?_
    · rw [brownianGTInitialRow_below le_rfl,brownianGTInitialRow_top]
    · rw [lowerRowsAt_readout_congr (Y := fun n _ v => brownianGTInitialRow N n (p v).2)
        (fun n hn => brownianGTInitialRow_below hn.le (p v)),ih (fun v => (p v).2)]

/-- Reading every row of a Gibbs array in order reassembles the original array. -/
theorem brownianGTInitialRow_readout (N : ℕ) (p : BrownianGTInitialArray N) :
    (brownianGTInitialRow N N p,lowerRowsAt (fun n _ => brownianGTInitialRow N n) 0 N p) = p :=
  Prod.ext (brownianGTInitialRow_top N p) (brownianGTInitialRow_lower N id p)

/-- Literal initial row read from the Gibbs coordinate. -/
def brownianGTCanonicalInitial {N : ℕ} (ν : Measure (GRow N)) (n : ℕ)
    (p : BrownianGTCanonicalSample ν) : GRow n :=
  brownianGTInitialRow N n p.1

theorem brownianGTCanonicalInitial_measurable {N : ℕ} (ν : Measure (GRow N)) (n : ℕ) :
    Measurable[brownianGTCanonicalFiltration ν 0] (brownianGTCanonicalInitial ν n) :=
  (measurable_brownianGTInitialRow N n).comp
    (initialProductCompleteFiltration_initial_measurable (brownianGTInitialMeasure ν) (Pdrv N) (ℱdrv N))

theorem brownianGTCanonicalInitial_readout {N : ℕ} (ν : Measure (GRow N))
    (p : BrownianGTCanonicalSample ν) :
    (brownianGTCanonicalInitial ν N p,lowerRowsAt (fun n _ => brownianGTCanonicalInitial ν n) 0 N p) = p.1 :=
  Prod.ext (brownianGTInitialRow_top N p.1)
    (brownianGTInitialRow_lower N (fun p : BrownianGTCanonicalSample ν => p.1) p)

/-- Coordinate injection for rows present in the actual finite driver array. -/
def brownianGTDriverIndex (N n : ℕ) (i : Fin (n+1)) : BrownianGTDriverIndex N :=
  if h : n ≤ N then ⟨⟨n,Nat.lt_succ_of_le h⟩,i⟩ else ⟨0,0⟩

@[simp] private theorem brownianGTDriverIndex_apply {N : ℕ} (i : BrownianGTDriverIndex N) :
    brownianGTDriverIndex N i.1.val i.2 = i := by
  cases i with
  | mk j i => simp [brownianGTDriverIndex,Nat.le_of_lt_succ j.isLt]

/-- The supplied Brownian path at each physical coordinate. -/
def brownianGTCanonicalDriver {N : ℕ} (ν : Measure (GRow N)) (n : ℕ)
    (i : Fin (n+1)) (t : ℝ≥0) (p : BrownianGTCanonicalSample ν) : ℝ :=
  constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p.2

theorem brownianGTCanonicalDriver_contract {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :
    let ℱ := brownianGTCanonicalFiltration ν
    let μ := brownianGTCanonicalMeasure ν
    let B := brownianGTCanonicalDriver ν
    (∀ n i, IsBrownianReal (B n i) μ) ∧
    (∀ n i, StronglyAdapted ℱ (B n i)) ∧
    (∀ n i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ) := by
  intro ℱ μ B
  let c := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  have hC (i : BrownianGTDriverIndex N) :=
    initialProductComplete_brownian (brownianGTInitialMeasure ν) (Pdrv N) (ℱdrv N)
      (constructedBrownianDriver _ i) (c.1 i) (c.2.1 i)
  refine ⟨fun n i => (hC (brownianGTDriverIndex N n i)).1,
    fun n i => (hC (brownianGTDriverIndex N n i)).2,?_⟩
  intro n i s t hst
  let j := brownianGTDriverIndex N n i
  exact indep_initialProductComplete (brownianGTInitialMeasure ν) (Pdrv N) (ℱdrv N) s
    (fun ω => constructedBrownianDriver _ j t ω-constructedBrownianDriver _ j s ω)
    ((constructedCouplingDriver_measurable _ j t).sub (constructedCouplingDriver_measurable _ j s))
    (c.2.2.1 j s t hst)

set_option maxHeartbeats 2400000 in
/-- The actual full-line Brownian array and the law (36) from any strict top
initial probability, with its explicit independent product Brownian basis. -/
theorem exists_brownianGTCanonicalArray {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :
    let c := brownianGTCanonicalDriver_contract ν
    Nonempty (BrownianGTArrayOnBasis (B := brownianGTCanonicalDriver ν)
      c.1 c.2.1 c.2.2 (brownianGTCanonicalInitial ν) N ν) := by
  intro c
  let μ := brownianGTInitialMeasure ν
  let ι := BrownianGTDriverIndex N
  let P := Pdrv N
  let Ω := BrownianGTCanonicalSample ν
  let Q := brownianGTCanonicalMeasure ν
  let ξ := brownianGTCanonicalInitial ν
  let B := brownianGTCanonicalDriver ν
  let D (i : ι) (ω : ConstructedBrownianDriverSpace ι) (t : ℝ≥0) :=
    constructedBrownianDriver ι i t ω
  have hDm (i : ι) : Measurable (D i) :=
    Measurable.of_eval fun t => constructedCouplingDriver_measurable ι i t
  have hDmV : Measurable (fun ω i => D i ω) := Measurable.of_eval hDm
  have hC : ∀ (i : ι) (p : Ω) (t : ℝ≥0), B i.1.val i.2 t p = D i p.2 t := by
    intro i p t
    simp [B,D,ι,brownianGTCanonicalDriver]
  have hCPath (i : ι) : (fun (p : Ω) t => B i.1.val i.2 t p) =
      D i ∘ (fun p : Ω => p.2) :=
    funext fun p => funext (hC i p)
  have hMap : MeasurePreserving (fun p : Ω => p.2) Q P :=
    (measurePreserving_snd (μ := μ) (ν := P)).comp
      (completion_toRaw_measurePreserving (μ.prod P))
  have hInd : iIndepFun (fun (i : ι) p t => B i.1.val i.2 t p) Q := by
    rw [show (fun (i : ι) p t => B i.1.val i.2 t p) =
      (fun i => D i ∘ (fun p : Ω => p.2)) from funext hCPath]
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hDm i).comp hMap.measurable).aemeasurable)).2
    calc
      _ = P.map (fun ω i => D i ω) := by
        rw [show (fun (p : Ω) i => (D i ∘ (fun p : Ω => p.2)) p) =
          (fun ω i => D i ω) ∘ (fun p : Ω => p.2) from rfl,
          ← Measure.map_map hDmV hMap.measurable,hMap.map_eq]
      _ = Measure.pi (fun i => P.map (D i)) :=
        (constructedBrownianDrivers_iIndepFun_paths ι).map_fun_eq_pi_map (fun i => (hDm i).aemeasurable)
      _ = _ := by
        congr 1
        funext i
        rw [← Measure.map_map (hDm i) hMap.measurable,hMap.map_eq]
  have hI : (fun p : Ω => (ξ N p,lowerRowsAt (fun n _ => ξ n) 0 N p)) = fun p : Ω => p.1 :=
    funext (brownianGTCanonicalInitial_readout ν)
  have hInit : Q.map (fun p : Ω => (ξ N p,lowerRowsAt (fun n _ => ξ n) 0 N p)) =
      ν ⊗ₘ lowerRowsLink brownianGTLink N := by
    rw [hI]
    exact (initialProductCompleteFiltration_initial_hasLaw μ P).map_eq
  have hFresh : IndepFun (fun p : Ω => (ξ N p,lowerRowsAt (fun n _ => ξ n) 0 N p))
      (fun p (i : ι) t => B i.1.val i.2 t p) Q := by
    rw [hI]
    rw [show (fun p (i : ι) t => B i.1.val i.2 t p) =
      (fun ω i => D i ω) ∘ (fun p : Ω => p.2) from
        funext fun p => funext fun i => funext (hC i p)]
    exact (initialProductComplete_indep_projections μ P).comp measurable_id hDmV
  exact exists_brownianGTArrayOnBasis (hB := c.1) (hBa := c.2.1) (hind := c.2.2)
    ξ N (brownianGTCanonicalInitial_measurable ν) ν hInit hInd hFresh
    (initialProductCompleteFiltration_null_initial μ P (ℱdrv N))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
