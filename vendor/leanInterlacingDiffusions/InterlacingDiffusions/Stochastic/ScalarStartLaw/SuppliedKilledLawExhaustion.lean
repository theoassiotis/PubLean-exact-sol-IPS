module

public import MatrixBougerol.JointInMeasureConvergence
public import Mathlib.MeasureTheory.Integral.Indicator

/-! Transfer exact finite-stage laws through a strict lifetime exhaustion. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open MatrixBougerol.JointInMeasureConvergence

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem identDistrib_of_eventually_eq_of_measurable
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : ℕ → Ω → E} {Y : ℕ → Ω' → E} {F : Ω → E} {G : Ω' → E}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hF : Measurable F) (hG : Measurable G)
    (hL : ∀ n, IdentDistrib (X n) (Y n) P Q)
    (hXF : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = F ω)
    (hYG : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, Y n ω = G ω) :
    IdentDistrib F G P Q := by
  refine ⟨hF.aemeasurable,hG.aemeasurable,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hF hA,Measure.map_apply hG hA]
  have hp := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    atTop (hF hA) (fun n => hX n hA) (hXF.mono fun ω h => h.mono fun n hn => by
      change X n ω ∈ A ↔ F ω ∈ A
      rw [hn])
  have hq := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    atTop (hG hA) (fun n => hY n hA) (hYG.mono fun ω h => h.mono fun n hn => by
      change Y n ω ∈ A ↔ G ω ∈ A
      rw [hn])
  have he (n : ℕ) : P (X n ⁻¹' A) = Q (Y n ⁻¹' A) := by
    rw [← Measure.map_apply (hX n) hA,← Measure.map_apply (hY n) hA,(hL n).map_eq]
  simp_rw [he] at hp
  exact tendsto_nhds_unique hp hq

/-- Coordinatewise almost-sure eventual equality transfers a whole joint law
on a product sigma-algebra. Each finite restriction uses its own cutoff. -/
theorem identDistrib_pi_of_eventually_coordinate_eq
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {X : ℕ → Ω → ∀ i, E i} {Y : ℕ → Ω' → ∀ i, E i}
    {F : Ω → ∀ i, E i} {G : Ω' → ∀ i, E i}
    (hF : AEMeasurable F P) (hG : AEMeasurable G Q)
    (hL : ∀ n, IdentDistrib (X n) (Y n) P Q)
    (hXF : ∀ i, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω i = F ω i)
    (hYG : ∀ i, ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, Y n ω i = G ω i) :
    IdentDistrib F G P Q := by
  apply identDistrib_of_finite_restrictions (fun i ω => F ω i) (fun i ω => G ω i) hF hG
  intro s
  have hR : Measurable (fun f : ∀ i, E i => s.restrict f) :=
    Measurable.of_eval fun i : s => measurable_pi_apply i.1
  have hs (n : ℕ) := (hL n).comp hR
  apply identDistrib_of_eventually_eq_of_measurable
    (fun n => (hs n).aemeasurable_fst.nullMeasurable.measurable_of_complete)
    (fun n => (hs n).aemeasurable_snd.nullMeasurable.measurable_of_complete)
    (hR.comp_aemeasurable hF).nullMeasurable.measurable_of_complete
    (hR.comp_aemeasurable hG).nullMeasurable.measurable_of_complete hs
  · filter_upwards [ae_all_iff.mpr (fun i : s => hXF i.1)] with ω hω
    exact (eventually_all.mpr hω).mono fun _ h => funext h
  · filter_upwards [ae_all_iff.mpr (fun i : s => hYG i.1)] with ω hω
    exact (eventually_all.mpr hω).mono fun _ h => funext h

/-- A clock and the actual stopped path law determine the strict killed path
at that stage. The cutoff itself is sent to the cemetery. -/
theorem killedStage_identDistrib_of_stoppedLaw
    {Ω Ω' A E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ω'}
    (W : Ω → A) (W' : Ω' → A) (X : ℝ≥0 → Ω → E) (Y : ℝ≥0 → Ω' → E)
    (τ : Ω → ℝ≥0) (υ : Ω' → ℝ≥0)
    (clock : A → ℝ≥0) (hm : Measurable clock)
    (hτ : ∀ᵐ ω ∂P, clock (W ω) = τ ω) (hυ : ∀ᵐ ω ∂Q, clock (W' ω) = υ ω)
    (h : IdentDistrib (fun ω => (W ω,fun t => X (min t (τ ω)) ω))
      (fun ω => (W' ω,fun t => Y (min t (υ ω)) ω)) P Q) :
    IdentDistrib
      (fun ω t => if t < τ ω then Sum.inr (X t ω) else (Sum.inl () : Unit ⊕ E))
      (fun ω t => if t < υ ω then Sum.inr (Y t ω) else (Sum.inl () : Unit ⊕ E)) P Q := by
  let read := fun p : A × (ℝ≥0 → E) => fun t =>
    if t < clock p.1 then Sum.inr (p.2 t) else (Sum.inl () : Unit ⊕ E)
  have hread : Measurable read := by
    apply Measurable.of_eval
    intro t
    exact Measurable.ite (measurableSet_lt measurable_const (hm.comp measurable_fst))
      (measurable_inr.comp ((measurable_pi_apply t).comp measurable_snd)) measurable_const
  have hh := h.comp hread
  have hP : (read ∘ fun ω => (W ω,fun t => X (min t (τ ω)) ω)) =ᵐ[P]
      (fun ω t => if t < τ ω then Sum.inr (X t ω) else (Sum.inl () : Unit ⊕ E)) := by
    filter_upwards [hτ] with ω hω
    funext t
    change (if t < clock (W ω) then Sum.inr (X (min t (τ ω)) ω) else Sum.inl ()) =
      if t < τ ω then Sum.inr (X t ω) else Sum.inl ()
    rw [hω]
    by_cases ht : t < τ ω
    · simp [ht, min_eq_left ht.le]
    · simp [ht]
  have hQ : (read ∘ fun ω => (W' ω,fun t => Y (min t (υ ω)) ω)) =ᵐ[Q]
      (fun ω t => if t < υ ω then Sum.inr (Y t ω) else (Sum.inl () : Unit ⊕ E)) := by
    filter_upwards [hυ] with ω hω
    funext t
    change (if t < clock (W' ω) then Sum.inr (Y (min t (υ ω)) ω) else Sum.inl ()) =
      if t < υ ω then Sum.inr (Y t ω) else Sum.inl ()
    rw [hω]
    by_cases ht : t < υ ω
    · simp [ht, min_eq_left ht.le]
    · simp [ht]
  exact (IdentDistrib.of_ae_eq hh.aemeasurable_fst hP).symm.trans
    (hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd hQ))

theorem strictSurvival_eventually_of_monotone_exhaustion
    (T : ℕ → ℝ≥0) (hT : Monotone T) (t : ℝ≥0) :
    ∀ᶠ n in atTop, t < T n ↔ (t : WithTop ℝ≥0) < ⨆ n, (T n : WithTop ℝ≥0) := by
  by_cases ht : (t : WithTop ℝ≥0) < ⨆ n, (T n : WithTop ℝ≥0)
  · obtain ⟨n,hn⟩ := lt_iSup_iff.mp ht
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨fun _ => ht,fun _ => (WithTop.coe_lt_coe.mp hn).trans_le (hT hm)⟩
  · apply Eventually.of_forall
    intro n
    exact ⟨fun hn => (ht ((WithTop.coe_lt_coe.mpr hn).trans_le
      (le_iSup (fun k => (T k : WithTop ℝ≥0)) n))).elim,fun h => (ht h).elim⟩

/-- Strict survival and consistent live prefixes give path-law agreement
at the exhausted lifetime, including immediate killing at equality. -/
theorem killedPath_identDistrib_of_compact_exhaustion
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    (X : ℝ≥0 → Ω → E) (Y : ℝ≥0 → Ω' → E)
    (Xn : ℕ → ℝ≥0 → Ω → E) (Yn : ℕ → ℝ≥0 → Ω' → E)
    (τ : Ω → WithTop ℝ≥0) (υ : Ω' → WithTop ℝ≥0)
    (τn : ℕ → Ω → ℝ≥0) (υn : ℕ → Ω' → ℝ≥0)
    (hX : AEMeasurable (fun ω (t : ℝ≥0) => if (t : WithTop ℝ≥0) < τ ω then Sum.inr (X t ω) else (Sum.inl () : Unit ⊕ E)) P)
    (hY : AEMeasurable (fun ω (t : ℝ≥0) => if (t : WithTop ℝ≥0) < υ ω then Sum.inr (Y t ω) else (Sum.inl () : Unit ⊕ E)) Q)
    (hL : ∀ n, IdentDistrib
      (fun ω (t : ℝ≥0) => if t < τn n ω then Sum.inr (Xn n t ω) else (Sum.inl () : Unit ⊕ E))
      (fun ω (t : ℝ≥0) => if t < υn n ω then Sum.inr (Yn n t ω) else (Sum.inl () : Unit ⊕ E)) P Q)
    (hτ : ∀ t, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t < τn n ω ↔ (t : WithTop ℝ≥0) < τ ω)
    (hυ : ∀ t, ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, t < υn n ω ↔ (t : WithTop ℝ≥0) < υ ω)
    (hXp : ∀ t, ∀ᵐ ω ∂P, ∀ n, t < τn n ω → Xn n t ω = X t ω)
    (hYp : ∀ t, ∀ᵐ ω ∂Q, ∀ n, t < υn n ω → Yn n t ω = Y t ω) :
    IdentDistrib
      (fun ω (t : ℝ≥0) => if (t : WithTop ℝ≥0) < τ ω then Sum.inr (X t ω) else (Sum.inl () : Unit ⊕ E))
      (fun ω (t : ℝ≥0) => if (t : WithTop ℝ≥0) < υ ω then Sum.inr (Y t ω) else (Sum.inl () : Unit ⊕ E)) P Q := by
  apply identDistrib_pi_of_eventually_coordinate_eq hX hY hL
  · intro t
    filter_upwards [hτ t,hXp t] with ω hτ hp
    filter_upwards [hτ] with n hn
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · rw [ite_eq_left ht,ite_eq_left (hn.mpr ht),hp n (hn.mpr ht)]
    · rw [ite_eq_right ht,ite_eq_right (mt hn.mp ht)]
  · intro t
    filter_upwards [hυ t,hYp t] with ω hυ hp
    filter_upwards [hυ] with n hn
    by_cases ht : (t : WithTop ℝ≥0) < υ ω
    · rw [ite_eq_left ht,ite_eq_left (hn.mpr ht),hp n (hn.mpr ht)]
    · rw [ite_eq_right ht,ite_eq_right (mt hn.mp ht)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
