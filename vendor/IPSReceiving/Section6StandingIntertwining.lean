import Section6StandingRows
import Section6RankOne
import Section6CanonicalEdge

/-! Proposition 6.5 of arXiv:2210.12450v2. The Gibbs projections
intertwine the actual noncolliding and one-sided reflected semigroups. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

/-- The uniform interlacing Gibbs law below the strict top, pushed to the
ascending or descending edge by (94) or (95). -/
def section6StandingEdgeLink (h : Standing I C (n+1)) (d : Direction) :
    Kernel (GTInteriorRow I.carrier n) (GTPhysicalRow n) :=
  section6EdgeLink (lowerRowsLink (section6StandingLinks h) n) d

instance (h : Standing I C (n+1)) (d : Direction) :
    IsMarkovKernel (section6StandingEdgeLink h d) := by
  unfold section6StandingEdgeLink
  infer_instance

theorem section6StandingEdgeLink_chamber (h : Standing I C (n+1)) (d : Direction)
    (x : GTInteriorRow I.carrier n) :
    ∀ᵐ w ∂section6StandingEdgeLink h d x, d.chamber I w :=
  section6EdgeLink_ae_chamber I n d x (section6StandingLinks h) (section6StandingLinks_apply h)

/-- Positive-lag rows of the reflected family are the literal transition
determinants (40) and (41), including every weakly ordered start. -/
def Section6ReflectedRows (h : Standing I C (n+1)) (d : Direction)
    (S : MarkovTransitionFamily (GTPhysicalRow n)) : Prop :=
  ∀ (s t : ℝ≥0), s < t → ∀ x, d.chamber I x →
    S.kernel s t x = (reflectedTransitionMeasure d I (n+1)).withDensity
      (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
        (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) x y))

set_option maxHeartbeats 1800000 in
/-- The fixed-top Gibbs construction proves (97)–(98) by comparing the
reflected Markov law (99)–(100) with the fixed-time Gibbs law (101). -/
theorem section6StandingReference_edge (h : Standing I C (n+1)) (hn : 0 < n)
    (d : Direction) (x : GTInteriorRow I.carrier n)
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (hS : Section6ReflectedRows h d S)
    (W : Section6StandingReference h (Measure.dirac x)) :
    HasMarkovFiniteDimensionalLaws
      (section6CanonicalMeasure (Measure.dirac x ⊗ₘ lowerRowsLink (section6StandingLinks h) n))
      (fun t ω => section6EdgeProjection d n (W.ref.raw n t ω, lowerRowsAt W.ref.raw t n ω))
      (section6StandingEdgeLink h d x) S ∧
    ∀ t, (section6StandingEdgeLink h d ∘ₖ (section6StandingDoobRows h n).kernel 0 t) x =
      (S.kernel 0 t ∘ₖ section6StandingEdgeLink h d) x := by
  have hCoeff := fun k (hk : k < n) => section6StandingCoeff_parameters h hk
  exact section6CanonicalReference_edge h hn d x (section6StandingDoobRows h)
    (section6StandingLinks h) (section6StandingLinks_apply h) W.z (section6StandingCoeff h)
    S hS W.noise W.ref W.equations W.gibbs
    (fun k hk => (hCoeff k hk).1) (fun k hk => (hCoeff k hk).2.2.2)
    (fun k hk => (hCoeff k hk).2.2.1) (fun i => (hCoeff i.val i.isLt).2.1.symm) W.bottom

set_option maxHeartbeats 1200000 in
/-- Proposition 6.5, simultaneously for every particle number and both
projections. The strict semigroup is `section6StandingDoobRows h n`, whose
literal density (24) is `section6StandingDoobRows_topDensity`. -/
theorem section6_proposition65_of_standing (h : Standing I C (n+1)) :
    ∃ S : Direction → MarkovTransitionFamily (GTPhysicalRow n),
      (∀ d s t, (S d).kernel s t = (S d).kernel 0 (t-s)) ∧
      (∀ d, Section6ReflectedRows h d (S d)) ∧
      ∀ d t, section6StandingEdgeLink h d ∘ₖ (section6StandingDoobRows h n).kernel 0 t =
        (S d).kernel 0 t ∘ₖ section6StandingEdgeLink h d := by
  classical
  choose S hElapsed hRows using fun d => section6_exists_elapsedReflectedMarkovFamily h d
  refine ⟨S, hElapsed, hRows, ?_⟩
  rcases eq_zero_or_pos n with rfl | hn
  · exact section6_proposition65_rankOne_of_rows h (section6StandingDoobRows h 0) S
      (section6StandingDoobRows_topDensity h) hRows
  · intro d t
    apply Kernel.ext
    intro x
    obtain ⟨W⟩ := section6_existsStandingReference h (Measure.dirac x)
    exact (section6StandingReference_edge h hn d x (S d) (hRows d) W).2 t

/-- The elapsed-time statement also gives intertwining between any two
chronologically ordered observation times. -/
theorem section6StandingIntertwining_twoTime (h : Standing I C (n+1)) (d : Direction)
    (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hS : ∀ s t, S.kernel s t = S.kernel 0 (t-s))
    (hL : ∀ t, section6StandingEdgeLink h d ∘ₖ (section6StandingDoobRows h n).kernel 0 t =
      S.kernel 0 t ∘ₖ section6StandingEdgeLink h d) (s t : ℝ≥0) :
    section6StandingEdgeLink h d ∘ₖ (section6StandingDoobRows h n).kernel s t =
      S.kernel s t ∘ₖ section6StandingEdgeLink h d := by
  rw [section6StandingDoobRows_elapsed h n s t, hS s t]
  exact hL (t-s)

end ExactSolIPS.Reuse
