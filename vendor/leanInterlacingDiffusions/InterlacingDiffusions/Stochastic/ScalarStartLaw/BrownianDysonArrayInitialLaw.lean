module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayConstruction

/-! Exact initial support and top marginal on the canonical Brownian
product, for the deterministic closed-map comparison. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

local notation "GRow" => GTInteriorRow (univ : Set ℝ)

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The physical initial rows read back the full Gibbs product. -/
theorem brownianGTCanonicalInitial_law :
    (brownianGTCanonicalMeasure ν).map (fun p =>
      (brownianGTCanonicalInitial ν N p,
        lowerRowsAt (fun n _ => brownianGTCanonicalInitial ν n) 0 N p)) =
      ν ⊗ₘ lowerRowsLink brownianGTLink N := by
  rw [funext (brownianGTCanonicalInitial_readout ν)]
  exact (initialProductCompleteFiltration_initial_hasLaw (brownianGTInitialMeasure ν)
    (constructedBrownianDriverMeasure (BrownianGTDriverIndex N))).map_eq

/-- The top initial marginal is exactly the supplied probability. -/
theorem brownianGTCanonicalInitial_top_law :
    (brownianGTCanonicalMeasure ν).map (brownianGTCanonicalInitial ν N) = ν := by
  let ξ := brownianGTCanonicalInitial ν
  have hm (n : ℕ) : Measurable (ξ n) :=
    (brownianGTCanonicalInitial_measurable ν n).mono ((brownianGTCanonicalFiltration ν).le 0) le_rfl
  have hp := (hm N).prodMk (measurable_lowerRowsAt (fun n _ => ξ n) (fun n _ => hm n) 0 N)
  have h := congrArg (Measure.map (Prod.fst : BrownianGTInitialArray N → GRow N))
    (brownianGTCanonicalInitial_law ν)
  rw [Measure.map_map measurable_fst hp] at h
  change (brownianGTCanonicalMeasure ν).map (ξ N) = (ν ⊗ₘ lowerRowsLink brownianGTLink N).fst at h
  rwa [Measure.fst_compProd] at h

/-- Adjacent Gibbs rows weakly interlace simultaneously at initialization. -/
theorem brownianGTCanonicalInitial_interlaces :
    ∀ᵐ p ∂brownianGTCanonicalMeasure ν, ∀ n < N,
      unequalInterlaces (brownianGTCanonicalInitial ν (n+1) p).val
        (brownianGTCanonicalInitial ν n p).val := by
  let ξ := brownianGTCanonicalInitial ν
  let Q := brownianGTCanonicalMeasure ν
  let Z (j : ℕ) (_ : ℝ≥0) := ξ j
  have hm (n : ℕ) : Measurable (ξ n) :=
    (brownianGTCanonicalInitial_measurable ν n).mono ((brownianGTCanonicalFiltration ν).le 0) le_rfl
  have hPer (n : ℕ) : ∀ᵐ p ∂Q, n < N →
      unequalInterlaces (ξ (n+1) p).val (ξ n p).val := by
    by_cases hn : n < N
    · have hMarg := initial_lowerRows_law Q Z (fun j _ => hm j) brownianGTLink N ν
        (brownianGTCanonicalInitial_law ν) (n+1) (Nat.succ_le_of_lt hn)
      have hPair := initial_adjacent_hasCondDistrib Q Z (fun j _ => hm j) brownianGTLink n hMarg
      have hSet : MeasurableSet {q : GRow (n+1) × GRow n |
          unequalInterlaces q.1.val q.2.val} :=
        ((isClosed_unequalInterlacing (n+1)).measurableSet.preimage
          ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))
      have hLink (x : GRow (n+1)) : ∀ᵐ y ∂brownianGTLink n x, unequalInterlaces x.val y.val :=
        ae_gtLowerLink_weakInterlaces fullLineBrownianR (c := 0) (k := 1) (mem_univ 0)
          (measurable_fullLineBrownianWeight (n+1)) x
      have h := Measure.ae_compProd_of_ae_ae hSet (Eventually.of_forall hLink :
        ∀ᵐ x ∂Q.map (ξ (n+1)), ∀ᵐ y ∂brownianGTLink n x, unequalInterlaces x.val y.val)
      rw [← hPair.map_eq] at h
      exact ((ae_map_iff hPair.aemeasurable hSet).mp h).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  exact ae_all_iff.mpr hPer

omit [IsProbabilityMeasure ν] in
/-- Under a Dirac top law the top initial row is the given value almost surely. -/
theorem brownianGTCanonicalInitial_dirac (x : GRow N) :
    ∀ᵐ p ∂brownianGTCanonicalMeasure (Measure.dirac x),
      brownianGTCanonicalInitial (Measure.dirac x) N p = x := by
  have h : HasLaw (brownianGTCanonicalInitial (Measure.dirac x) N) (Measure.dirac x)
      (brownianGTCanonicalMeasure (Measure.dirac x)) :=
    ⟨((brownianGTCanonicalInitial_measurable _ _).mono
      ((brownianGTCanonicalFiltration _).le 0) le_rfl).aemeasurable,
      brownianGTCanonicalInitial_top_law _⟩
  exact h.ae_eq_of_dirac

private theorem bound_of_interlacing_to_top (y : ∀ n, GRow n) (N : ℕ) (c r : ℝ)
    (h : ∀ n < N, unequalInterlaces (y (n+1)).val (y n).val)
    (hTop : ∀ i, |(y N).val i - c| ≤ r) :
    ∀ n ≤ N, ∀ i, |(y n).val i - c| ≤ r := by
  induction N with
  | zero =>
    intro n hn
    have he : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact hTop
  | succ N ih =>
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn
    · exact hTop
    have hB (i : Fin (N+1)) : |(y N).val i - c| ≤ r := by
      obtain ⟨hl,hu⟩ := h N (Nat.lt_succ_self _) i
      exact abs_le.mpr ⟨((abs_le.mp (hTop i.castSucc)).1).trans (sub_le_sub_right hl c),
        (sub_le_sub_right hu c).trans ((abs_le.mp (hTop i.succ)).2)⟩
    exact ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _))) hB n (Nat.le_of_lt_succ hn)

omit [IsProbabilityMeasure ν] in
/-- A deterministic strict top row bounds every initialized coordinate
in the same interval about the specified centre. -/
theorem brownianGTCanonicalInitial_dirac_bound (x : GRow N) (c r : ℝ)
    (hBound : ∀ i, |x.val i - c| ≤ r) :
    ∀ᵐ p ∂brownianGTCanonicalMeasure (Measure.dirac x), ∀ n ≤ N, ∀ i,
      |(brownianGTCanonicalInitial (Measure.dirac x) n p).val i - c| ≤ r := by
  filter_upwards [brownianGTCanonicalInitial_interlaces (Measure.dirac x),
    brownianGTCanonicalInitial_dirac x] with p hInt hTop
  exact bound_of_interlacing_to_top (fun n => brownianGTCanonicalInitial (Measure.dirac x) n p) N c r
    hInt (fun i => by rw [hTop]; exact hBound i)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
