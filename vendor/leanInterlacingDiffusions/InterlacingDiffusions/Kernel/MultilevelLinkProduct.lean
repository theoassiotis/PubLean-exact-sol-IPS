module

public import InterlacingDiffusions.Kernel.LinkedHistoryPosterior
public import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! The ordered link product and the posterior induction for (35)–(36). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

universe u

/-- Rows strictly below index `n`, listed from the highest to the lowest.
Index zero is the one-particle row. -/
def LowerRows (Row : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Row n × LowerRows Row n

instance lowerRowsMeasurableSpace (Row : ℕ → Type u) [∀ n, MeasurableSpace (Row n)] :
    ∀ n, MeasurableSpace (LowerRows Row n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace (Row n) (LowerRows Row n) _
      (lowerRowsMeasurableSpace Row n)

variable {Row : ℕ → Type u} [∀ n, MeasurableSpace (Row n)]

/-- The successive lower-row kernels, in the order of (35). -/
def lowerRowsLink (link : ∀ n, Kernel (Row (n+1)) (Row n)) :
    ∀ n, Kernel (Row n) (LowerRows Row n)
  | 0 => Kernel.const _ (Measure.dirac (PUnit.unit : LowerRows Row 0))
  | n + 1 => link n ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd

instance lowerRowsLink_markov (link : ∀ n, Kernel (Row (n+1)) (Row n))
    [∀ n, IsMarkovKernel (link n)] : ∀ n, IsMarkovKernel (lowerRowsLink link n)
  | 0 => inferInstanceAs (IsMarkovKernel (Kernel.const (Row 0) (Measure.dirac PUnit.unit)))
  | n + 1 => by
      let := lowerRowsLink_markov link n
      change IsMarkovKernel (link n ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd)
      infer_instance

/-- Forgetting the current top row of the initial law (35) leaves the
same link product from the marginal of the next row down. -/
theorem map_initial_lowerRows
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (n : ℕ) (ν : Measure (Row (n+1))) [IsProbabilityMeasure ν] :
    (ν ⊗ₘ lowerRowsLink link (n+1)).map Prod.snd =
      ((link n) ∘ₘ ν) ⊗ₘ lowerRowsLink link n := by
  let κ := lowerRowsLink link n
  let ξ : Kernel (Row (n+1) × Row n) (LowerRows Row n) :=
    κ.comap Prod.snd measurable_snd
  let m := ν ⊗ₘ link n
  have hAssoc : (m ⊗ₘ ξ).map MeasurableEquiv.prodAssoc = ν ⊗ₘ lowerRowsLink link (n+1) :=
    Measure.compProd_assoc'
  let drop : (Row (n+1) × Row n) × LowerRows Row n → Row n × LowerRows Row n :=
    Prod.map Prod.snd id
  have hDrop : Measurable drop := measurable_snd.prodMap measurable_id
  have hMap : (m ⊗ₘ ξ).map drop = (m.map Prod.snd) ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply hDrop hs, Measure.compProd_apply (hDrop hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    rfl
  rw [← hAssoc, Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.measurable]
  change (m ⊗ₘ ξ).map drop = _
  rw [hMap]
  have hSnd : m.map Prod.snd = link n ∘ₘ ν := Measure.snd_compProd ν (link n)
  rw [hSnd]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluate the rows below the selected top row. -/
def lowerRowsAt (X : ∀ n, ℝ≥0 → Ω → Row n) (t : ℝ≥0) :
    ∀ n, Ω → LowerRows Row n
  | 0 => fun _ => PUnit.unit
  | n + 1 => fun ω => (X n t ω, lowerRowsAt X t n ω)

theorem measurable_lowerRowsAt (X : ∀ n, ℝ≥0 → Ω → Row n)
    (hX : ∀ n t, Measurable (X n t)) (t : ℝ≥0) :
    ∀ n, Measurable (lowerRowsAt X t n)
  | 0 => measurable_const
  | n + 1 => (hX n t).prodMk (measurable_lowerRowsAt X hX t n)

/-- The marginal on any lower subarray of (35) has the same ordered
link product with the actual marginal of its top row. -/
theorem initial_lowerRows_law
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, Measurable (X n t))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (X N 0 ω, lowerRowsAt X 0 N ω)) = ν ⊗ₘ lowerRowsLink link N) :
    ∀ n ≤ N, μ.map (fun ω => (X n 0 ω, lowerRowsAt X 0 n ω)) =
      (μ.map (X n 0)) ⊗ₘ lowerRowsLink link n := by
  have hTop : ∀ n (ν : Measure (Row n)) [IsProbabilityMeasure ν],
      μ.map (fun ω => (X n 0 ω, lowerRowsAt X 0 n ω)) = ν ⊗ₘ lowerRowsLink link n →
        μ.map (X n 0) = ν := by
    intro n ν _ hn
    have hm := congrArg (Measure.map (Prod.fst : Row n × LowerRows Row n → Row n)) hn
    rw [Measure.map_map measurable_fst ((hX n 0).prodMk (measurable_lowerRowsAt X hX 0 n))] at hm
    exact hm.trans (Measure.fst_compProd ν _)
  induction N with
  | zero =>
      intro n hn
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      rw [hTop 0 ν hInit]
      exact hInit
  | succ m ih =>
      intro n hn
      obtain hnm | rfl := Nat.lt_or_eq_of_le hn
      · let νm := link m ∘ₘ ν
        have hLower := congrArg (Measure.map (Prod.snd : Row (m+1) × LowerRows Row (m+1) → _)) hInit
        have hm : μ.map (fun ω => (X m 0 ω, lowerRowsAt X 0 m ω)) =
            νm ⊗ₘ lowerRowsLink link m := by
          rw [Measure.map_map measurable_snd ((hX (m+1) 0).prodMk
            (measurable_lowerRowsAt X hX 0 (m+1))), map_initial_lowerRows] at hLower
          exact hLower
        exact ih νm hm n (Nat.le_of_lt_succ hnm)
      · rw [hTop (m+1) ν hInit]
        exact hInit

/-- The starting law of any adjacent pair is the appropriate link
above the actual lower initial condition. -/
theorem initial_adjacent_hasCondDistrib
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, Measurable (X n t))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (n : ℕ)
    (hInit : μ.map (fun ω => (X (n+1) 0 ω, lowerRowsAt X 0 (n+1) ω)) =
      (μ.map (X (n+1) 0)) ⊗ₘ lowerRowsLink link (n+1)) :
    HasCondDistrib (X n 0) (X (n+1) 0) (link n) μ := by
  let m : Measure (Row (n+1)) := μ.map (X (n+1) 0)
  have hP : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff (hX _ 0).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure m := hP
  let read : Row (n+1) × (Row n × LowerRows Row n) → Row (n+1) × Row n :=
    Prod.map id Prod.fst
  have hm : Measurable read := measurable_id.prodMap measurable_fst
  refine ⟨((hX (n+1) 0).prodMk (hX n 0)).aemeasurable,?_⟩
  have he := congrArg (Measure.map read) hInit
  have hS : Measurable (fun ω => (X (n+1) 0 ω, lowerRowsAt X 0 (n+1) ω)) :=
    (hX (n+1) 0).prodMk (measurable_lowerRowsAt X hX 0 (n+1))
  rw [Measure.map_map hm hS] at he
  change μ.map (fun ω => (X (n+1) 0 ω,X n 0 ω)) =
    ((m ⊗ₘ (link n ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd)).map read) at he
  rw [he]
  change _ = m ⊗ₘ link n
  rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_compProd]

/-- The literal history through a deterministic time, with the product
sigma algebra of its time coordinates. -/
def rowHistory (X : ∀ n, ℝ≥0 → Ω → Row n) (t : ℝ≥0) (n : ℕ)
    (ω : Ω) (s : Iic t) : Row n := X n s.val ω

theorem measurable_rowHistory (X : ∀ n, ℝ≥0 → Ω → Row n)
    (hX : ∀ n t, Measurable (X n t)) (t : ℝ≥0) (n : ℕ) :
    Measurable (rowHistory X t n) :=
  Measurable.of_eval fun s => hX n s

/-- At a fixed time the full lower-array posterior is the product of
the links. The second local input expresses the causal conditional
independence needed to lift an induction hypothesis. -/
theorem lowerRows_hasCondDistrib_of_adjacent
    (μ : Measure Ω) [SFinite μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, Measurable (X n t))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (N : ℕ)
    (hNext : ∀ n < N, HasCondDistrib (X n t) (rowHistory X t (n+1))
      ((link n).comap (fun p : Iic t → Row (n+1) => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ)
    (hExtend : ∀ n < N,
      HasCondDistrib (lowerRowsAt X t n) (rowHistory X t n)
        ((lowerRowsLink link n).comap (fun p : Iic t → Row n => p ⟨t,le_rfl⟩)
          (measurable_pi_apply _)) μ →
      HasCondDistrib (lowerRowsAt X t n)
        (fun ω => (rowHistory X t (n+1) ω,rowHistory X t n ω))
        ((lowerRowsLink link n).comap
          (fun p : (Iic t → Row (n+1)) × (Iic t → Row n) => p.2 ⟨t,le_rfl⟩)
          ((measurable_pi_apply _).comp
            (@measurable_snd (Iic t → Row (n+1)) (Iic t → Row n)
              inferInstance inferInstance))) μ) :
    HasCondDistrib (lowerRowsAt X t N) (rowHistory X t N)
      ((lowerRowsLink link N).comap (fun p : Iic t → Row N => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  induction N with
  | zero =>
      refine ⟨((measurable_rowHistory X hX t 0).prodMk measurable_const).aemeasurable,?_⟩
      change μ.map (fun ω => (rowHistory X t 0 ω, (PUnit.unit : LowerRows Row 0))) = _
      change μ.map (fun ω => (rowHistory X t 0 ω, (PUnit.unit : LowerRows Row 0))) =
        (μ.map (rowHistory X t 0)) ⊗ₘ Kernel.const _ (Measure.dirac PUnit.unit)
      rw [Measure.compProd_const, Measure.prod_dirac]
      exact (Measure.map_map (measurable_id.prodMk measurable_const)
        (measurable_rowHistory X hX t 0)).symm
  | succ n ih =>
      have hprev := ih (fun i hi => hNext i (Nat.lt_succ_of_lt hi))
        (fun i hi => hExtend i (Nat.lt_succ_of_lt hi))
      have htail := hExtend n (Nat.lt_succ_self _) hprev
      have h := linkedHistoryPosterior μ (rowHistory X t (n+1)) (rowHistory X t n)
        (fun p => p ⟨t,le_rfl⟩) (measurable_pi_apply _) (lowerRowsAt X t n)
        ((link n).comap (fun p : Iic t → Row (n+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _))
        (lowerRowsLink link n) (hNext n (Nat.lt_succ_self _)) htail
      let e : (Iic t → Row (n+1)) → Row (n+1) := fun p => p ⟨t,le_rfl⟩
      have he : Measurable e := measurable_pi_apply _
      have hK : (link n).comap e he ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd =
          (lowerRowsLink link (n+1)).comap e he := by
        ext a s hs
        change (((link n).comap e he ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd)
          a) s = ((link n ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd) (e a)) s
        rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs, Kernel.comap_apply]
        rfl
      rw [hK] at h
      exact h

/-- Dropping the top history keeps its time-`t` row and recovers
the fixed-time Gibbs array measure. -/
theorem map_array_eq_of_history_posterior
    (μ : Measure Ω) [SFinite μ] (X : ∀ n, ℝ≥0 → Ω → Row n)
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (n : ℕ)
    (hPosterior : HasCondDistrib (lowerRowsAt X t n) (rowHistory X t n)
      ((lowerRowsLink link n).comap (fun p : Iic t → Row n => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    μ.map (fun ω => (X n t ω,lowerRowsAt X t n ω)) =
      (μ.map (X n t)) ⊗ₘ lowerRowsLink link n := by
  have h : HasCondDistrib (lowerRowsAt X t n) (X n t) (lowerRowsLink link n) μ :=
    hPosterior.comp_right
  exact h.map_eq

/-- The fixed-time top displacement in (36) follows from the actual
row Markov property and its initial law. -/
theorem map_array_eq_of_history_posterior_and_top_markov
    [∀ n : ℕ, TopologicalSpace (Row n)] [∀ n : ℕ, MetrizableSpace (Row n)]
    [∀ n : ℕ, BorelSpace (Row n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n)
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (n : ℕ)
    (P : MarkovTransitionFamily (Row n)) (hX : ∀ s, StronglyMeasurable (X n s))
    (ν : Measure (Row n)) (h₀ : μ.map (X n 0) = ν)
    (hMarkov : HasNaturalMarkovProperty μ (X n) hX P)
    (hPosterior : HasCondDistrib (lowerRowsAt X t n) (rowHistory X t n)
      ((lowerRowsLink link n).comap (fun p : Iic t → Row n => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    μ.map (fun ω => (X n t ω,lowerRowsAt X t n ω)) =
      (P.kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link n := by
  rw [map_array_eq_of_history_posterior μ X link t n hPosterior]
  have ht := natural_markov_future_law μ P (X n) hX hMarkov
    0 t (zero_le : 0 ≤ t) univ MeasurableSet.univ
  rw [Measure.restrict_univ, h₀] at ht
  rw [ht]

end InterlacingDiffusions.Multilevel
