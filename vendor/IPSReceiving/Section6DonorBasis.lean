import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayConstruction

/-! The independently initialized Brownian basis used for the Gibbs array
in arXiv:2210.12450v2, Section 6.5. The construction generalizes the Brownian array's initialized basis to an arbitrary interior chamber. -/


noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

/-- Typed coordinate carrier of a strict initialized array. -/
abbrev Section6InitialArray (I : Set ℝ) (N : ℕ) :=
  GTInteriorRow I N × LowerRows (GTInteriorRow I) N

variable {I : Set ℝ}

/-- An open interval with an interior point admits strict default rows
at every size for the total coordinate observations. -/
theorem section6ExistsDefaultInteriorRows (hI : IsOpen I) {c : ℝ} (hc : c ∈ I) :
    Nonempty (∀ n, GTInteriorRow I n) := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hI c hc
  refine ⟨fun n => ⟨(fun i => c + r * ((i.val : ℝ) / (n+1 : ℝ))), ?_, ?_⟩⟩
  · intro i j hij
    have hOrder : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    have hN : 0 < (n : ℝ)+1 := by positivity
    have hFrac := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hOrder hN) hr
    exact add_lt_add_right hFrac c
  · intro i
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg hr.le (by positivity))]
    have hi : (i.val : ℝ) / (n+1 : ℝ) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      exact_mod_cast i.isLt
    simpa only [mul_one] using mul_lt_mul_of_pos_left hi hr

/-- Read a coordinate row of the finite array, extending past the top by an
arbitrary interior default. Only rows at or below the top are used. -/
def section6InitialRow (z : ∀ n, GTInteriorRow I n) (N n : ℕ)
    (x : Section6InitialArray I N) : GTInteriorRow I n :=
  if hn : n ≤ N then (restrictRowArray n N hn x).1 else z n

theorem measurable_section6InitialRow (z : ∀ n, GTInteriorRow I n) (N n : ℕ) :
    Measurable (section6InitialRow z N n) := by
  unfold section6InitialRow
  split
  · exact measurable_fst.comp (measurable_restrictRowArray n N _)
  · exact measurable_const

private theorem section6InitialRow_top (z : ∀ n, GTInteriorRow I n)
    (N : ℕ) (p : Section6InitialArray I N) :
    section6InitialRow z N N p = p.1 := by
  cases N <;> simp [section6InitialRow, restrictRowArray]

private theorem section6InitialRow_below (z : ∀ n, GTInteriorRow I n)
    {N n : ℕ} (hn : n ≤ N) (p : Section6InitialArray I (N+1)) :
    section6InitialRow z (N+1) n p = section6InitialRow z N n p.2 := by
  simp [section6InitialRow, hn, hn.trans (Nat.le_succ N), restrictRowArray]

private theorem lowerRowsAt_readout_congr {V : Type*} {X Y : ∀ n, ℝ≥0 → V → GTInteriorRow I n}
    {N : ℕ} {p : V} (h : ∀ n < N, X n 0 p = Y n 0 p) :
    lowerRowsAt X 0 N p = lowerRowsAt Y 0 N p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact Prod.ext (h N (Nat.lt_succ_self N)) (ih fun n hn => h n (hn.trans (Nat.lt_succ_self N)))

private theorem section6InitialRow_lower (z : ∀ n, GTInteriorRow I n) {V : Type*} (N : ℕ)
    (p : V → Section6InitialArray I N) (v : V) :
    lowerRowsAt (fun n _ v => section6InitialRow z N n (p v)) 0 N v = (p v).2 := by
  induction N with
  | zero =>
    change PUnit.unit = (p v).2
    cases (p v).2
    rfl
  | succ N ih =>
    change (section6InitialRow z (N+1) N (p v),
      lowerRowsAt (fun n _ v => section6InitialRow z (N+1) n (p v)) 0 N v) = _
    refine Prod.ext ?_ ?_
    · rw [section6InitialRow_below z le_rfl, section6InitialRow_top]
    · rw [lowerRowsAt_readout_congr (Y := fun n _ v => section6InitialRow z N n (p v).2)
        (fun n hn => section6InitialRow_below z hn.le (p v)), ih (fun v => (p v).2)]

theorem section6InitialRow_readout (z : ∀ n, GTInteriorRow I n)
    (N : ℕ) (p : Section6InitialArray I N) :
    (section6InitialRow z N N p, lowerRowsAt (fun n _ => section6InitialRow z N n) 0 N p) = p :=
  Prod.ext (section6InitialRow_top z N p) (section6InitialRow_lower z N id p)

local notation "Pdrv" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "ℱdrv" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- Completed product of the desired initial-array law and the independent
canonical Brownian drivers. -/
abbrev Section6CanonicalSample {N : ℕ} (m : Measure (Section6InitialArray I N)) :=
  InitialProductSpace m (Pdrv N)

variable {N : ℕ} (m : Measure (Section6InitialArray I N))

def section6CanonicalMeasure : Measure (Section6CanonicalSample m) :=
  (m.prod (Pdrv N)).completion

instance section6CanonicalMeasure_probability [IsProbabilityMeasure m] :
    IsProbabilityMeasure (section6CanonicalMeasure m) :=
  completion_probability (m.prod (Pdrv N))

def section6CanonicalFiltration : Filtration ℝ≥0
    (inferInstance : MeasurableSpace (Section6CanonicalSample m)) :=
  initialProductCompleteFiltration m (Pdrv N) (ℱdrv N)

def section6CanonicalInitial (z : ∀ n, GTInteriorRow I n) (n : ℕ)
    (p : Section6CanonicalSample m) : GTInteriorRow I n :=
  section6InitialRow z N n p.1

def section6CanonicalDriver (n : ℕ) (i : Fin (n+1)) (t : ℝ≥0)
    (p : Section6CanonicalSample m) : ℝ :=
  constructedBrownianDriver _ (brownianGTDriverIndex N n i) t p.2

private theorem section6CanonicalDriver_apply (i : BrownianGTDriverIndex N)
    (p : Section6CanonicalSample m) (t : ℝ≥0) :
    section6CanonicalDriver m i.1.val i.2 t p = constructedBrownianDriver _ i t p.2 := by
  obtain ⟨j,i⟩ := i
  simp [section6CanonicalDriver, brownianGTDriverIndex, Nat.le_of_lt_succ j.isLt]

/-- Both the coordinate Brownian contract and joint vector increment
independence hold in the filtration containing the entire initial array. -/
theorem section6CanonicalDriver_contract [IsProbabilityMeasure m] :
    let ℱ := section6CanonicalFiltration m
    let μ := section6CanonicalMeasure m
    let B := section6CanonicalDriver m
    (∀ n i, IsBrownianReal (B n i) μ) ∧
    (∀ n i, StronglyAdapted ℱ (B n i)) ∧
    (∀ n i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ) ∧
    (∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω (i : BrownianGTDriverIndex N) =>
        B i.1.val i.2 t ω - B i.1.val i.2 s ω) inferInstance) (ℱ s) μ) := by
  intro ℱ μ B
  let c := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  have hC (i : BrownianGTDriverIndex N) :=
    initialProductComplete_brownian m (Pdrv N) (ℱdrv N)
      (constructedBrownianDriver _ i) (c.1 i) (c.2.1 i)
  refine ⟨fun n i => (hC (brownianGTDriverIndex N n i)).1,
    fun n i => (hC (brownianGTDriverIndex N n i)).2, ?_, ?_⟩
  · intro n i s t hst
    let j := brownianGTDriverIndex N n i
    exact indep_initialProductComplete m (Pdrv N) (ℱdrv N) s
      (fun ω => constructedBrownianDriver _ j t ω - constructedBrownianDriver _ j s ω)
      ((constructedCouplingDriver_measurable _ j t).sub (constructedCouplingDriver_measurable _ j s))
      (c.2.2.1 j s t hst)
  · intro s t hst
    have h := indep_initialProductComplete m (Pdrv N) (ℱdrv N) s
      (fun ω (j : BrownianGTDriverIndex N) =>
        constructedBrownianDriver _ j t ω - constructedBrownianDriver _ j s ω)
      (Measurable.of_eval fun j =>
        (constructedCouplingDriver_measurable _ j t).sub (constructedCouplingDriver_measurable _ j s))
      (constructedBrownianDrivers_vector_increment_indep _ s t hst)
    simpa only [B, ℱ, μ, section6CanonicalDriver_apply m, section6CanonicalFiltration,
      section6CanonicalMeasure] using h

/-- Any measurable observation of the finite driver vector's increment,
in particular an adjacent pair or its two corners, is independent of the past. -/
theorem section6CanonicalIncrement_observation [IsProbabilityMeasure m]
    {E : Type*} [MeasurableSpace E]
    (f : (BrownianGTDriverIndex N → ℝ) → E) (hf : Measurable f)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => f (fun i =>
      section6CanonicalDriver m i.1.val i.2 t ω - section6CanonicalDriver m i.1.val i.2 s ω))
        inferInstance)
      (section6CanonicalFiltration m s) (section6CanonicalMeasure m) := by
  apply indep_of_indep_of_le_left ((section6CanonicalDriver_contract m).2.2.2 s t hst)
  rw [show (fun ω => f (fun i => section6CanonicalDriver m i.1.val i.2 t ω -
      section6CanonicalDriver m i.1.val i.2 s ω)) = f ∘ (fun ω (i : BrownianGTDriverIndex N) =>
        section6CanonicalDriver m i.1.val i.2 t ω - section6CanonicalDriver m i.1.val i.2 s ω) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- Initial measurability and law, joint independence of the driving paths
and the initial array, and null completeness on the chosen basis. -/
theorem section6CanonicalInitial_contract [IsProbabilityMeasure m] (z : ∀ n, GTInteriorRow I n) :
    let ℱ := section6CanonicalFiltration m
    let μ := section6CanonicalMeasure m
    let ξ := section6CanonicalInitial m z
    let B := section6CanonicalDriver m
    (∀ n, Measurable[ℱ 0] (ξ n)) ∧
    μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) = m ∧
    iIndepFun (fun (i : BrownianGTDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
    IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : BrownianGTDriverIndex N) t => B i.1.val i.2 t ω) μ ∧
    (∀ A : Set (Section6CanonicalSample m), μ A = 0 → MeasurableSet[ℱ 0] A) := by
  intro ℱ μ ξ B
  let ι := BrownianGTDriverIndex N
  let P := Pdrv N
  let Ω := Section6CanonicalSample m
  let D (i : ι) (ω : ConstructedBrownianDriverSpace ι) (t : ℝ≥0) :=
    constructedBrownianDriver ι i t ω
  have hD (i : ι) : Measurable (D i) :=
    Measurable.of_eval fun t => constructedCouplingDriver_measurable ι i t
  have hDV : Measurable (fun ω i => D i ω) := Measurable.of_eval hD
  have hCPath (i : ι) : (fun (p : Ω) t => B i.1.val i.2 t p) =
      D i ∘ (fun p : Ω => p.2) :=
    funext fun p => funext (section6CanonicalDriver_apply m i p)
  have hMap : MeasurePreserving (fun p : Ω => p.2) μ P :=
    (measurePreserving_snd (μ := m) (ν := P)).comp
      (completion_toRaw_measurePreserving (m.prod P))
  have hInd : iIndepFun (fun (i : ι) p t => B i.1.val i.2 t p) μ := by
    rw [show (fun (i : ι) p t => B i.1.val i.2 t p) =
      (fun i => D i ∘ (fun p : Ω => p.2)) from funext hCPath]
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hD i).comp hMap.measurable).aemeasurable)).2
    calc
      _ = P.map (fun ω i => D i ω) := by
        rw [show (fun (p : Ω) i => (D i ∘ (fun p : Ω => p.2)) p) =
          (fun ω i => D i ω) ∘ (fun p : Ω => p.2) from rfl,
          ← Measure.map_map hDV hMap.measurable, hMap.map_eq]
      _ = Measure.pi (fun i => P.map (D i)) :=
        (constructedBrownianDrivers_iIndepFun_paths ι).map_fun_eq_pi_map (fun i => (hD i).aemeasurable)
      _ = _ := by
        congr 1
        funext i
        rw [← Measure.map_map (hD i) hMap.measurable, hMap.map_eq]
  have hI : (fun p : Ω => (ξ N p, lowerRowsAt (fun n _ => ξ n) 0 N p)) = fun p : Ω => p.1 :=
    funext fun p => Prod.ext (section6InitialRow_top z N p.1)
      (section6InitialRow_lower z N (fun (q : Ω) => q.1) p)
  refine ⟨fun n => (measurable_section6InitialRow z N n).comp
    (initialProductCompleteFiltration_initial_measurable m P (ℱdrv N)), ?_, hInd, ?_,
    initialProductCompleteFiltration_null_initial m P (ℱdrv N)⟩
  · rw [hI]
    exact (initialProductCompleteFiltration_initial_hasLaw m P).map_eq
  · rw [hI]
    rw [show (fun p (i : ι) t => B i.1.val i.2 t p) =
      (fun ω i => D i ω) ∘ (fun p : Ω => p.2) from
        funext fun p => funext fun i => congrFun (hCPath i) p]
    exact (initialProductComplete_indep_projections m P).comp measurable_id hDV

end ExactSolIPS.Reuse
