module

public import ExactSolIPS.NoncollidingChainLaw

/-!
# Finite chronological laws from weak noncolliding starts

The first positive-time law is the entrance measure `Q(t₁,x)`.
Every later edge uses the existing strict-start Markov kernel. No density at a
colliding initial row or total-variation continuity theorem is assumed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The physical weakly ordered chamber is Borel. -/
theorem measurableSet_weakUpChamber (I : Interval) (N : ℕ) :
    MeasurableSet {x : Fin N → ℝ | Direction.up.chamber I x} := by
  have hI : MeasurableSet {x : Fin N → ℝ | ∀ i, x i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => I.measurableSet_carrier.preimage (measurable_pi_apply i))
  exact hI.inter isClosed_monotone.measurableSet

/-- A Markov extension preserving the transition rows at weak starts,
including the initial colliding row. -/
def NoncollidingSemigroup.entranceMarkovKernel {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) :
    Kernel (Fin N → ℝ) (Fin N → ℝ) := by
  classical
  refine ⟨fun z => if Direction.up.chamber I z then Q.transition t z else Measure.dirac z, ?_⟩
  exact (Measure.measurable_of_measurable_coe _ (Q.measurable t)).ite
    (measurableSet_weakUpChamber I N) Measure.measurable_dirac

@[simp]
theorem NoncollidingSemigroup.entranceMarkovKernel_apply
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) (z : Fin N → ℝ)
    (hz : Direction.up.chamber I z) : Q.entranceMarkovKernel t z = Q.transition t z := by
  classical
  change (if Direction.up.chamber I z then Q.transition t z else Measure.dirac z) = _
  simp only [hz,ite_true]

instance {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) : IsMarkovKernel (Q.entranceMarkovKernel t) := by
  classical
  constructor
  intro z
  change IsProbabilityMeasure (if Direction.up.chamber I z then Q.transition t z else Measure.dirac z)
  split_ifs with hz
  · exact Q.probability t z hz
  · infer_instance

/-- The process Markov identity is preserved by the weak-chamber
extension, including at time zero. -/
theorem HasTransitions.entranceMarkovKernel_of_ordered_path
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x) :
    HasTransitions P (fun t => Q.entranceMarkovKernel t) := by
  intro s t B hB
  refine (hP s t B hB).trans ?_
  filter_upwards [hPath] with ω hω
  have hs : Direction.up.chamber I (P.path s ω) := by
    by_cases hs : s = 0
    · simpa only [hs,hω.1] using hx
    · have hstrict := hω.2 s (pos_iff_ne_zero.mpr hs)
      exact ⟨hstrict.1,hstrict.2.monotone⟩
  rw [Q.entranceMarkovKernel_apply t _ hs]

theorem IsNoncolliding.hasTransitions_entranceMarkovKernel
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x) :
    HasTransitions P (fun t => Q.entranceMarkovKernel t) :=
  hP.2.2.entranceMarkovKernel_of_ordered_path hP.1 hx

/-- The first edge uses the actual weak-start entrance law. Subsequent edges
use only strict-start kernels, because all earlier observation times are positive. -/
def NoncollidingSemigroup.entranceHistoryStep {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) : (m : ℕ) → Kernel (ChainHistory N m) (Fin N → ℝ)
  | 0 => Kernel.const (ChainHistory N 0) (Q.transition (τ 1) x)
  | m+1 => (Q.markovKernel (τ (m+2)-τ (m+1))).comap
      (chainLast x (m+1)) (measurable_chainLast x (m+1))

theorem NoncollidingSemigroup.isMarkovKernel_entranceHistoryStep
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) (m : ℕ) : IsMarkovKernel (Q.entranceHistoryStep τ x m) := by
  cases m with
  | zero =>
    let : IsProbabilityMeasure (Q.transition (τ 1) x) := Q.probability (τ 1) x hx
    change IsMarkovKernel (Kernel.const (ChainHistory N 0) (Q.transition (τ 1) x))
    infer_instance
  | succ m =>
    change IsMarkovKernel ((Q.markovKernel (τ (m+2)-τ (m+1))).comap
      (chainLast x (m+1)) (measurable_chainLast x (m+1)))
    infer_instance

/-- The genuine finite chronological entrance law, on the existing history
carrier, with no real-density identification at a colliding start. -/
def NoncollidingSemigroup.entranceHistoryLaw {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) : (m : ℕ) → Measure (ChainHistory N m)
  | 0 => Measure.dirac ()
  | m+1 => (Q.entranceHistoryLaw τ x m) ⊗ₘ Q.entranceHistoryStep τ x m

/-- At every positive observation time the last history row is strict under
the actual process law, even when the initial row has collisions. -/
theorem Process.ae_strict_chainLast_of_ordered_path
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval}
    {x : Fin N → ℝ} (P : Process Ω N)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    ∀ᵐ h ∂Measure.map (P.chainObservation τ (m+1)) P.law,
      strictChamber I (chainLast x (m+1) h) := by
  have hm : Measurable (P.chainObservation τ (m+1)) :=
    (P.measurable_chainObservation τ hτ.monotone _).mono (P.filtration.le _) le_rfl
  apply (ae_map_iff hm.aemeasurable
    ((measurableSet_strictChamber I N).preimage (measurable_chainLast x (m+1)))).mpr
  filter_upwards [hPath] with ω hω
  exact hω.2 (τ (m+1)) (by rw [← hτ₀]; exact hτ (Nat.succ_pos m))

theorem IsNoncolliding.ae_strict_chainLast_observation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    ∀ᵐ h ∂Measure.map (P.chainObservation τ (m+1)) P.law,
      strictChamber I (chainLast x (m+1) h) :=
  P.ae_strict_chainLast_of_ordered_path hP.1 τ hτ hτ₀ m

/-- The actual next-history law uses the genuine entrance measure on the
first edge and the existing strict-start kernel on all later edges. -/
theorem HasTransitions.map_chainObservation_succ_entrance
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (P.chainObservation τ (m+1)) P.law =
      (Measure.map (P.chainObservation τ m) P.law) ⊗ₘ Q.entranceHistoryStep τ x m := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hStart : ∀ᵐ ω ∂P.law, P.path 0 ω = x := hPath.mono (fun _ h => h.1)
  rw [(hP.entranceMarkovKernel_of_ordered_path hPath hx).chainObservation_succ Q.entranceMarkovKernel
    τ hτ.monotone hτ₀ x hStart m]
  cases m with
  | zero =>
    congr 1
    ext h A hA
    change Q.entranceMarkovKernel (τ 1-τ 0) x A = Q.transition (τ 1) x A
    rw [hτ₀,tsub_zero,Q.entranceMarkovKernel_apply _ x hx]
  | succ m =>
    let : IsMarkovKernel (Q.entranceHistoryStep τ x (m+1)) :=
      Q.isMarkovKernel_entranceHistoryStep τ x hx (m+1)
    apply Measure.compProd_congr
    filter_upwards [P.ae_strict_chainLast_of_ordered_path hPath τ hτ hτ₀ m] with h hh
    change Q.entranceMarkovKernel _ (chainLast x (m+1) h) = Q.markovKernel _ (chainLast x (m+1) h)
    rw [Q.entranceMarkovKernel_apply _ _ ⟨hh.1,hh.2.monotone⟩,Q.markovKernel_apply _ _ hh]

theorem IsNoncolliding.map_chainObservation_succ_entrance
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (P.chainObservation τ (m+1)) P.law =
      (Measure.map (P.chainObservation τ m) P.law) ⊗ₘ Q.entranceHistoryStep τ x m :=
  hP.2.2.map_chainObservation_succ_entrance hP.1 hx τ hτ hτ₀ m

/-- Actual finite-dimensional entrance law for every physical weak start.
The chronological law is derived from the process assumptions, rather
than assumed as a finite-dimensional-law premise. -/
theorem HasTransitions.chainObservation_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (P.chainObservation τ m) P.law = Q.entranceHistoryLaw τ x m := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  induction m with
  | zero => simp [Process.chainObservation,NoncollidingSemigroup.entranceHistoryLaw,Measure.map_const]
  | succ m ih =>
    rw [hP.map_chainObservation_succ_entrance hPath hx τ hτ hτ₀ m,ih]
    rfl

theorem IsNoncolliding.chainObservation_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (P.chainObservation τ m) P.law = Q.entranceHistoryLaw τ x m :=
  hP.2.2.chainObservation_entranceLaw hP.1 hx τ hτ hτ₀ m

/-- Every finite entrance-history law is a probability measure. -/
theorem NoncollidingSemigroup.isProbabilityMeasure_entranceHistoryLaw
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) (m : ℕ) : IsProbabilityMeasure (Q.entranceHistoryLaw τ x m) := by
  induction m with
  | zero => change IsProbabilityMeasure (Measure.dirac () : Measure Unit); infer_instance
  | succ m ih =>
    let := ih
    let := Q.isMarkovKernel_entranceHistoryStep τ x hx m
    change IsProbabilityMeasure ((Q.entranceHistoryLaw τ x m) ⊗ₘ Q.entranceHistoryStep τ x m)
    infer_instance

/-- The first row of the history is exactly Q(t₁,x), including a colliding
initial x. The singleton factor records only the zero-row history. -/
theorem NoncollidingSemigroup.entranceHistoryLaw_one
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) :
    Q.entranceHistoryLaw τ x 1 = Measure.map (Prod.mk ()) (Q.transition (τ 1) x) := by
  let : IsProbabilityMeasure (Q.transition (τ 1) x) := Q.probability (τ 1) x hx
  change (Measure.dirac () ⊗ₘ Kernel.const Unit (Q.transition (τ 1) x)) = _
  exact Measure.dirac_unit_compProd_const _

/-- Every strict-start chronological law of the semigroup already has the
positive-time product density. The statement is about the specified kernels,
so it needs no separate path realization at the approximating starts. -/
theorem NoncollidingSemigroup.entranceHistoryLaw_strictDensity
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (x : Fin N → ℝ) (hx : strictChamber I x)
    (m : ℕ) :
    Q.entranceHistoryLaw τ x m =
      (chainHistoryMeasure I N m).withDensity (chronologicalWeight (p.doobTransitionWeight N) τ x m) := by
  have ht (k : ℕ) : 0 < τ (k+1) - τ k :=
    tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self _))
  have hq := fun k => p.measurable_doobTransitionWeight N _ (ht k)
  have hweight (k : ℕ) (z : Fin N → ℝ) (hz : strictChamber I z) :
      Q.transition (τ (k+1) - τ k) z =
        (orderedRowMeasure I N).withDensity (p.doobTransitionWeight N (τ (k+1) - τ k) z) := by
    rw [Q.strictStartDensity _ (ht k) z hz]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    exact (p.doobTransitionWeight_eq _ (ht k) z y hz hy).symm
  induction m with
  | zero => simp [NoncollidingSemigroup.entranceHistoryLaw, chainHistoryMeasure, chronologicalWeight]
  | succ m ih =>
    rw [NoncollidingSemigroup.entranceHistoryLaw, ih]
    let g (h : ChainHistory N m) (y : Fin N → ℝ) :=
      p.doobTransitionWeight N (τ (m+1) - τ m) (chainLast x m h) y
    change _ = ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)).withDensity
      (fun h => chronologicalWeight (p.doobTransitionWeight N) τ x m h.1 * g h.1 h.2)
    let := Q.isMarkovKernel_entranceHistoryStep τ x ⟨hx.1,hx.2.monotone⟩ m
    have harg : Measurable (fun h : ChainHistory N m × (Fin N → ℝ) =>
        (chainLast x m h.1, h.2)) :=
      ((measurable_chainLast x m).comp measurable_fst).prodMk measurable_snd
    have hg : Measurable (Function.uncurry g) := by
      have he : Function.uncurry g =
          Function.uncurry (p.doobTransitionWeight N (τ (m+1)-τ m)) ∘
            (fun h : ChainHistory N m × (Fin N → ℝ) => (chainLast x m h.1, h.2)) := by
        funext h
        rfl
      rw [he]
      exact (hq m).comp harg
    apply compProd_withDensity_formula (g := g)
      (measurable_chronologicalWeight _ τ x hq m) hg
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_chainLast_strictChamber I x hx m)] with h hh
    cases m with
    | zero =>
      change Q.transition (τ 1) x =
        (orderedRowMeasure I N).withDensity (p.doobTransitionWeight N (τ 1 - τ 0) x)
      simpa only [hτ₀, tsub_zero] using hweight 0 x hx
    | succ m =>
      change Q.markovKernel _ (chainLast x (m+1) h) =
        (orderedRowMeasure I N).withDensity (p.doobTransitionWeight N _ (chainLast x (m+1) h))
      rw [Q.markovKernel_apply _ _ hh]
      exact hweight (m+1) _ hh

/-- The actual one-time marginal at positive observation time is the entrance measure. -/

theorem IsNoncolliding.map_path_eq_entrance_transition
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) :
    Measure.map (P.path (τ 1)) P.law = Q.transition (τ 1) x := by
  have h := hP.chainObservation_entranceLaw hx τ hτ hτ₀ 1
  rw [Q.entranceHistoryLaw_one τ x hx] at h
  let sndRow : ChainHistory N 1 → (Fin N → ℝ) := fun h => h.2
  have hsnd : Measurable sndRow := measurable_snd
  have hm := congrArg (Measure.map sndRow) h
  rw [Measure.map_map hsnd
    ((P.measurable_chainObservation τ hτ.monotone 1).mono (P.filtration.le _) le_rfl)] at hm
  have hComp : sndRow ∘ P.chainObservation τ 1 = P.path (τ 1) := by
    funext ω
    rfl
  rw [hComp] at hm
  have hRight : Measure.map sndRow (Measure.map (Prod.mk ()) (Q.transition (τ 1) x)) =
      Q.transition (τ 1) x := by
    rw [Measure.map_map hsnd measurable_prodMk_left]
    exact Measure.map_id
  exact hm.trans hRight

/-- The chronological entrance measure in ordinary labelled row coordinates. -/
def NoncollidingSemigroup.entranceObservationLaw
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (m : ℕ) :
    Measure (Fin m → Fin N → ℝ) :=
  Measure.map (chainHistoryArrayEquiv N m) (Q.entranceHistoryLaw τ x m)

/-- Strict-start chronological determinant density, expressed directly as the
observation measure of the semigroup. -/
theorem NoncollidingSemigroup.entranceObservationLaw_strictDoobDensity
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (x : Fin N → ℝ) (hx : strictChamber I x) (m : ℕ) :
    Q.entranceObservationLaw τ x m =
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N).withDensity
        (fun y => ∏ i : Fin m, ENNReal.ofReal (doobDensity C p.density (τ (i.val+1)-τ i.val)
          (initialRows x y i.castSucc) (y i))) := by
  rw [NoncollidingSemigroup.entranceObservationLaw, Q.entranceHistoryLaw_strictDensity τ hτ hτ₀ x hx,
    map_withDensity_measurableEquiv _ _ _
      (measurable_chronologicalWeight _ τ x
        (fun k => p.measurable_doobTransitionWeight N _ (tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self k)))) m),
    (measurePreserving_chainHistoryArrayEquiv I N m).map_eq]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N m] with y hy
  rw [chronologicalWeight_eq_prod]
  simp only [chainRows, MeasurableEquiv.apply_symm_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact p.doobTransitionWeight_eq _ (tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self i.val)))
    _ _ (strictChamber_cons x y hx hy i.castSucc) (hy i) |>.trans (by
      rw [NNReal.coe_sub (hτ.monotone (Nat.le_succ i.val))])

/-- Source factorisation (73) for the actual semigroup observation law on a
strict start, retaining the pointwise sign of the killed Doob rows. -/
theorem NoncollidingSemigroup.entranceObservationLaw_strictNewtonDensity
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (x : Fin N → ℝ) (hx : strictChamber I x) (m : ℕ)
    (hNonnegative : ∀ (k : ℕ) (z w : Fin N → ℝ), strictChamber I z → strictChamber I w →
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w) :
    Q.entranceObservationLaw τ x (m+1) =
      (Measure.pi fun _ : Fin (m+1) => orderedRowMeasure I N).withDensity
        (fun y => ENNReal.ofReal (newtonFactorizedArrayDensity C p.density τ x y)) := by
  rw [Q.entranceObservationLaw_strictDoobDensity τ hτ hτ₀ x hx]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N (m+1)] with y hy
  rw [← chronologicalDoobDensity_eq_newtonFactorizedArrayDensity C p.density τ x y hx.2
    (fun i => (hy i).2)]
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    hNonnegative i.val _ _ (strictChamber_cons x y hx hy i.castSucc) (hy i))).symm

/-- The weak-start joint observation law on the ordinary finite row array. -/
theorem HasTransitions.observationArray_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) P.law =
      Q.entranceObservationLaw τ x m := by
  have hObs : (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) =
      (chainHistoryArrayEquiv N m) ∘ (P.chainObservation τ m) := by
    funext ω
    exact (P.chainHistoryArrayEquiv_chainObservation τ m ω).symm
  rw [hObs,← Measure.map_map (chainHistoryArrayEquiv N m).measurable
    ((P.measurable_chainObservation τ hτ.monotone m).mono (P.filtration.le _) le_rfl),
    hP.chainObservation_entranceLaw hPath hx τ hτ hτ₀ m]
  rfl

theorem IsNoncolliding.observationArray_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) P.law =
      Q.entranceObservationLaw τ x m :=
  hP.2.2.observationArray_entranceLaw hP.1 hx τ hτ hτ₀ m

/-- The chronological entrance-law statement at a finite prescribed set of
positive increasing times. No infinite schedule is an input. -/
theorem HasTransitions.finiteObservationArray_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    Measure.map (fun ω => fun i : Fin M => P.path (times i) ω) P.law =
      Q.entranceObservationLaw (finiteObservationSchedule times) x M := by
  simpa only [finiteObservationSchedule_observation] using
    hP.observationArray_entranceLaw hPath hx (finiteObservationSchedule times)
      (strictMono_finiteObservationSchedule times ht hpos) (finiteObservationSchedule_zero times) M

theorem IsNoncolliding.finiteObservationArray_entranceLaw
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    Measure.map (fun ω => fun i : Fin M => P.path (times i) ω) P.law =
      Q.entranceObservationLaw (finiteObservationSchedule times) x M :=
  hP.2.2.finiteObservationArray_entranceLaw hP.1 hx times ht hpos

/-- One-time entrance identification at any prescribed positive time. -/
theorem IsNoncolliding.map_path_eq_transition_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (t : ℝ≥0) (ht : 0 < t) : Measure.map (P.path t) P.law = Q.transition t x := by
  let times : Fin 1 → ℝ≥0 := fun _ => t
  have hm : StrictMono times := by
    intro i j hij
    exact False.elim ((ne_of_lt hij) (Subsingleton.elim i j))
  have h := hP.map_path_eq_entrance_transition hx (finiteObservationSchedule times)
    (strictMono_finiteObservationSchedule times hm (fun _ => ht)) (finiteObservationSchedule_zero times)
  have htime : finiteObservationSchedule times 1 = t :=
    finiteObservationSchedule_observation times (0 : Fin 1)
  rwa [htime] at h

/-- Every observed row of the actual entrance grid is strict almost surely,
although the initial row may have arbitrary coincidences. -/
theorem IsNoncolliding.ae_strict_entranceObservationLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : Direction.up.chamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    ∀ᵐ y ∂Q.entranceObservationLaw τ x m, ∀ i, strictChamber I (y i) := by
  rw [← hP.observationArray_entranceLaw hx τ hτ hτ₀ m]
  have hm : Measurable (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) :=
    Measurable.of_eval (fun i => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl))
  have hs : MeasurableSet {y : Fin m → Fin N → ℝ | ∀ i, strictChamber I (y i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurableSet_strictChamber I N).preimage (measurable_pi_apply i))
  apply (ae_map_iff hm.aemeasurable hs).mpr
  filter_upwards [hP.1] with ω hω
  intro i
  exact hω.2 (τ (i.val+1)) (by rw [← hτ₀]; exact hτ (Nat.succ_pos i.val))

end
end ExactSolIPS
