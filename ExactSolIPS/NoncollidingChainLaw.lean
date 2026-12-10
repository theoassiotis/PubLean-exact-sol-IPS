module

public import ExactSolIPS.ScalarDensityComposition
public import ExactSolIPS.Statements
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Chronological finite-dimensional laws of the strict-start process

The transition identification is an explicit law premise. The Markov property
then determines the chronological joint law, rather than assuming the joint
law as an input. All measures below use the ordered chamber reference measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An indicator conditional law identifies the joint distribution with any
past-measurable observation, including the full finite observation history. -/
theorem map_pair_eq_compProd_of_condExp_indicator
    {Ω H S : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    [MeasurableSpace H] [MeasurableSpace S] {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {X : Ω → H} (hX : Measurable[m] X)
    {Y : Ω → S} (hY : Measurable[mΩ] Y) (κ : Kernel H S) [IsMarkovKernel κ]
    (hEvent : ∀ B : Set S, MeasurableSet B →
      condExp m μ ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) =ᵐ[μ]
        (fun ω => (κ (X ω) B).toReal)) :
    @Measure.map Ω (H × S) mΩ _ (fun ω => (X ω, Y ω)) μ =
      (@Measure.map Ω H mΩ _ X μ) ⊗ₘ κ := by
  have hXm : Measurable[mΩ] X := hX.mono hm le_rfl
  apply Measure.ext_prod
  intro A B hA hB
  have h := map_restrict_eq_kernel_of_condExp_indicator (mΩ := mΩ) (m := m)
    (μ := μ) hm hY
    (κ.comap X hX) hEvent (hX hA)
  change @Measure.map Ω S mΩ _ Y (μ.restrict (X ⁻¹' A)) =
    @Measure.bind Ω S m _ ((μ.restrict (X ⁻¹' A)).trim hm) (fun ω => κ (X ω)) at h
  rw [← Measure.bind_map hX.aemeasurable κ.measurable.aemeasurable,
    map_trim_of_measurable (mΩ := mΩ) (m := m) (μ := μ.restrict (X ⁻¹' A)) hm hX] at h
  rw [← Measure.restrict_map hXm hA] at h
  have he := congrArg (fun ν : Measure S => ν B) h
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
    Measure.bind_apply hB κ.measurable.aemeasurable] at he
  rw [Measure.map_apply (hXm.prodMk hY) (hA.prod hB),
    Measure.compProd_apply_prod hA hB]
  have hset : (fun ω => (X ω, Y ω)) ⁻¹' (A ×ˢ B) = (Y ⁻¹' B) ∩ (X ⁻¹' A) := by
    ext ω
    exact and_comm
  rw [hset]
  exact he

/-- Density of a chronological extension, with the fiber identification required
only almost everywhere under the actual earlier law. -/
theorem compProd_withDensity_formula {H S : Type*}
    [MeasurableSpace H] [MeasurableSpace S]
    {μ : Measure H} {ν : Measure S} [SFinite μ] [SFinite ν]
    {f : H → ℝ≥0∞} {g : H → S → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable (Function.uncurry g)) (κ : Kernel H S) [IsSFiniteKernel κ]
    (hκ : ∀ᵐ h ∂μ.withDensity f, κ h = ν.withDensity (g h)) :
    (μ.withDensity f) ⊗ₘ κ = (μ.prod ν).withDensity (fun z => f z.1 * g z.1 z.2) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [Measure.lintegral_compProd hφ]
  calc
    _ = ∫⁻ h, ∫⁻ y, g h y * φ (h,y) ∂ν ∂μ.withDensity f := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with h hh
      rw [hh]
      exact lintegral_withDensity_eq_lintegral_mul ν
        (show Measurable (g h) from hg.comp (measurable_const.prodMk measurable_id))
        (hφ.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ h, f h * ∫⁻ y, g h y * φ (h,y) ∂ν ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hf (by fun_prop)
    _ = ∫⁻ h, ∫⁻ y, (f h * g h y) * φ (h,y) ∂ν ∂μ := by
      congr with h
      rw [← lintegral_const_mul _ (by fun_prop)]
      simp only [mul_assoc]
    _ = ∫⁻ z, (f z.1 * g z.1 z.2) * φ z ∂μ.prod ν :=
      (lintegral_prod (fun z : H × S => (f z.1 * g z.1 z.2) * φ z) (by fun_prop)).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul (μ.prod ν) (by fun_prop) hφ).symm

/-- The actual chronological observations, excluding the deterministic initial
row, on the same recursive product carrier used by continuous chain contraction. -/
def Process.chainObservation {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (τ : ℕ → ℝ≥0) : (m : ℕ) → Ω → ChainHistory N m
  | 0 => fun _ => ()
  | m+1 => fun ω => (P.chainObservation τ m ω, P.path (τ (m+1)) ω)

/-- The row from which the next transition starts. -/
def chainLast {N : ℕ} (x : Fin N → ℝ) : (m : ℕ) → ChainHistory N m → (Fin N → ℝ)
  | 0 => fun _ => x
  | _+1 => Prod.snd

theorem measurable_chainLast {N : ℕ} (x : Fin N → ℝ) (m : ℕ) :
    Measurable (chainLast x m) := by
  cases m with
  | zero => exact measurable_const
  | succ m => exact measurable_snd

theorem Process.measurable_chainObservation {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (m : ℕ) :
    Measurable[P.filtration (τ m)] (P.chainObservation τ m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (ih.mono (P.filtration.mono (hτ (Nat.le_succ m))) le_rfl).prodMk
      (P.adapted (τ (m+1))).measurable

theorem Process.chainLast_chainObservation {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (τ : ℕ → ℝ≥0) (hτ₀ : τ 0 = 0) (x : Fin N → ℝ)
    (hStart : ∀ᵐ ω ∂P.law, P.path 0 ω = x) (m : ℕ) :
    (fun ω => chainLast x m (P.chainObservation τ m ω)) =ᵐ[P.law] P.path (τ m) := by
  cases m with
  | zero =>
    filter_upwards [hStart] with ω hω
    simpa only [hτ₀, chainLast] using hω.symm
  | succ m => exact ae_of_all _ (fun _ => rfl)

/-- Conditional transition indicators give the exact next-history law. -/
theorem HasTransitions.chainObservation_succ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Process Ω N} (K : ℝ≥0 → Kernel (Fin N → ℝ) (Fin N → ℝ))
    [∀ t, IsMarkovKernel (K t)] (hP : HasTransitions P (fun t => K t))
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (hτ₀ : τ 0 = 0) (x : Fin N → ℝ)
    (hStart : ∀ᵐ ω ∂P.law, P.path 0 ω = x) (m : ℕ) :
    Measure.map (P.chainObservation τ (m+1)) P.law =
      (Measure.map (P.chainObservation τ m) P.law) ⊗ₘ
        ((K (τ (m+1)-τ m)).comap (chainLast x m) (measurable_chainLast x m)) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  apply map_pair_eq_compProd_of_condExp_indicator (P.filtration.le (τ m))
    (P.measurable_chainObservation τ hτ m)
    ((P.adapted (τ (m+1))).measurable.mono (P.filtration.le _) le_rfl)
  intro B hB
  have ht : τ m + (τ (m+1)-τ m) = τ (m+1) :=
    add_tsub_cancel_of_le (hτ (Nat.le_succ m))
  have h := hP (τ m) (τ (m+1)-τ m) B hB
  rw [ht] at h
  have heq : (fun ω => B.indicator (fun _ => (1:ℝ)) (P.path (τ (m+1)) ω)) =
      ((P.path (τ (m+1))) ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
    classical
    funext ω
    by_cases hb : P.path (τ (m+1)) ω ∈ B <;> simp [Set.indicator, hb]
  rw [heq] at h
  refine h.trans ?_
  filter_upwards [P.chainLast_chainObservation τ hτ₀ x hStart m] with ω hω
  change ((K _ (P.path _ ω)) B).toReal = ((K _ (chainLast x m _)) B).toReal
  rw [hω]

/-- Product of transition weights along the entire chronological history. -/
def chronologicalWeight {N : ℕ} (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) : (m : ℕ) → ChainHistory N m → ℝ≥0∞
  | 0 => fun _ => 1
  | m+1 => fun h => chronologicalWeight q τ x m h.1 *
      q (τ (m+1)-τ m) (chainLast x m h.1) h.2

theorem measurable_chronologicalWeight {N : ℕ}
    (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (hq : ∀ m, Measurable (Function.uncurry (q (τ (m+1)-τ m)))) (m : ℕ) :
    Measurable (chronologicalWeight q τ x m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (ih.comp measurable_fst).mul ((hq m).comp
      (((measurable_chainLast x m).comp measurable_fst).prodMk measurable_snd))

/-- The last reference row lies in the strict chamber. -/
theorem ae_chainLast_strictChamber {N : ℕ} (I : Interval) (x : Fin N → ℝ)
    (hx : strictChamber I x) (m : ℕ) :
    ∀ᵐ h ∂chainHistoryMeasure I N m, strictChamber I (chainLast x m h) := by
  cases m with
  | zero => exact ae_of_all _ (fun _ => hx)
  | succ m =>
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_strictChamber I N).preimage measurable_snd)).mpr
    exact ae_of_all _ (fun _ => ae_restrict_mem (measurableSet_strictChamber I N))

/-- The actual finite-dimensional law has the chronological product density.
Only the strict-start one-step density identification is an input; the joint
law itself is derived from `HasTransitions` by induction. -/
theorem HasTransitions.chainObservation_density {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Process Ω N} (I : Interval)
    (K : ℝ≥0 → Kernel (Fin N → ℝ) (Fin N → ℝ)) [∀ t, IsMarkovKernel (K t)]
    (hP : HasTransitions P (fun t => K t))
    (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (hτ₀ : τ 0 = 0)
    (x : Fin N → ℝ) (hx : strictChamber I x)
    (hStart : ∀ᵐ ω ∂P.law, P.path 0 ω = x)
    (hq : ∀ m, Measurable (Function.uncurry (q (τ (m+1)-τ m))))
    (hDensity : ∀ m z, strictChamber I z → K (τ (m+1)-τ m) z =
      (orderedRowMeasure I N).withDensity (q (τ (m+1)-τ m) z)) (m : ℕ) :
    Measure.map (P.chainObservation τ m) P.law =
      (chainHistoryMeasure I N m).withDensity (chronologicalWeight q τ x m) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  induction m with
  | zero =>
    simp [Process.chainObservation, chainHistoryMeasure, chronologicalWeight, Measure.map_const]
  | succ m ih =>
    rw [hP.chainObservation_succ K τ hτ hτ₀ x hStart m, ih]
    change ((chainHistoryMeasure I N m).withDensity (chronologicalWeight q τ x m)) ⊗ₘ
      ((K (τ (m+1)-τ m)).comap (chainLast x m) (measurable_chainLast x m)) =
      ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)).withDensity
        (fun h => chronologicalWeight q τ x m h.1 * q (τ (m+1)-τ m) (chainLast x m h.1) h.2)
    apply compProd_withDensity_formula (g := fun h y => q (τ (m+1)-τ m) (chainLast x m h) y)
      (measurable_chronologicalWeight q τ x hq m)
      ((hq m).comp (((measurable_chainLast x m).comp measurable_fst).prodMk measurable_snd))
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_chainLast_strictChamber I x hx m)] with h hh
    exact hDensity m (chainLast x m h) hh

/-- A measurable representative of the scalar density. It agrees with
that density on the physical interval and changes no chamber measure. -/
def ScalarTransitions.measurableDensity {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) : ScalarDensity :=
  fun t x y => (p.interiorDensity t x y).toReal

theorem ScalarTransitions.measurable_measurableDensity {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) :
    Measurable (Function.uncurry (p.measurableDensity t)) :=
  (p.measurable_interiorDensity t ht).ennreal_toReal

theorem ScalarTransitions.measurableDensity_eq {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x y : ℝ)
    (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    p.measurableDensity t x y = p.density t x y := by
  rw [ScalarTransitions.measurableDensity, p.interiorDensity_eq t x y hx hy,
    ENNReal.toReal_ofReal (p.nonnegative t ht x hx y hy)]

/-- The measurable Doob weight used to construct a chronological density. -/
def ScalarTransitions.doobTransitionWeight {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (N : ℕ) (t : ℝ≥0) (x y : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (doobDensity C p.measurableDensity t x y)

theorem ScalarTransitions.measurable_doobTransitionWeight {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (Function.uncurry (p.doobTransitionWeight N t)) := by
  classical
  have hp := p.measurable_measurableDensity t (by exact_mod_cast ht)
  unfold ScalarTransitions.doobTransitionWeight doobDensity vandermonde Function.uncurry
  simp only [Matrix.det_apply']
  fun_prop

theorem ScalarTransitions.doobTransitionWeight_eq {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {N : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x y : Fin N → ℝ) (hx : strictChamber I x) (hy : strictChamber I y) :
    p.doobTransitionWeight N t x y = ENNReal.ofReal (doobDensity C p.density t x y) := by
  unfold ScalarTransitions.doobTransitionWeight doobDensity
  congr 2
  congr 1
  funext i j
  exact p.measurableDensity_eq t (by exact_mod_cast ht) (x i) (y j) (hx.1 i) (hy.1 j)

/-- The ambient Markov kernel associated with the strict-start
noncolliding transition laws. Exterior rows are immaterial Dirac extensions. -/
def NoncollidingSemigroup.markovKernel {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) :
    Kernel (Fin N → ℝ) (Fin N → ℝ) := by
  classical
  refine ⟨fun z => if strictChamber I z then Q.transition t z else Measure.dirac z, ?_⟩
  exact (Measure.measurable_of_measurable_coe _ (Q.measurable t)).ite
    (measurableSet_strictChamber I N) Measure.measurable_dirac

@[simp]
theorem NoncollidingSemigroup.markovKernel_apply {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0)
    (z : Fin N → ℝ) (hz : strictChamber I z) : Q.markovKernel t z = Q.transition t z := by
  classical
  change (if strictChamber I z then Q.transition t z else Measure.dirac z) = _
  simp only [hz, ite_true]

instance {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) : IsMarkovKernel (Q.markovKernel t) := by
  classical
  constructor
  intro z
  change IsProbabilityMeasure (if strictChamber I z then Q.transition t z else Measure.dirac z)
  split_ifs with hz
  · exact Q.probability t z ⟨hz.1, hz.2.monotone⟩
  · infer_instance

theorem IsNoncolliding.hasTransitions_markovKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x) :
    HasTransitions P (fun t => Q.markovKernel t) := by
  intro s t B hB
  refine (hP.2.2 s t B hB).trans ?_
  filter_upwards [hP.1] with ω hω
  have hs : strictChamber I (P.path s ω) := by
    by_cases h : s = 0
    · simpa only [h, hω.1] using hx
    · exact hω.2 s (pos_iff_ne_zero.mpr h)
  rw [Q.markovKernel_apply t _ hs]

/-- The noncolliding process has the genuine chronological
finite-dimensional density from §5, relative to the actual ordered product
Lebesgue measure. No joint-law or chain-density conclusion is assumed. -/
theorem IsNoncolliding.chainObservation_density {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (P.chainObservation τ m) P.law =
      (chainHistoryMeasure I N m).withDensity
        (chronologicalWeight (p.doobTransitionWeight N) τ x m) := by
  have hStart : ∀ᵐ ω ∂P.law, P.path 0 ω = x := hP.1.mono (fun _ h => h.1)
  have ht (m : ℕ) : 0 < τ (m+1)-τ m := tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self m))
  apply HasTransitions.chainObservation_density I Q.markovKernel
    (hP.hasTransitions_markovKernel hx) (p.doobTransitionWeight N) τ hτ.monotone hτ₀
    x hx hStart (fun m => p.measurable_doobTransitionWeight N _ (ht m))
  intro k z hz
  rw [Q.markovKernel_apply _ z hz, Q.strictStartDensity _ (ht k) z hz]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
    (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
  exact (p.doobTransitionWeight_eq _ (ht k) z y hz hy).symm

/-- Chronological conversion from the existing iterated product carrier to
ordinary labelled row arrays. The last history row is the last array row. -/
def chainHistoryArrayEquiv (N : ℕ) : (m : ℕ) → ChainHistory N m ≃ᵐ (Fin m → Fin N → ℝ)
  | 0 => by
      change Unit ≃ᵐ (Fin 0 → Fin N → ℝ)
      exact MeasurableEquiv.ofUniqueOfUnique _ _
  | m+1 =>
      ((((chainHistoryArrayEquiv N m).prodCongr (MeasurableEquiv.refl (Fin N → ℝ))).trans
        MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin N → ℝ) (Fin.last m)).symm)

@[simp]
theorem chainHistoryArrayEquiv_succ {N m : ℕ} (h : ChainHistory N m) (y : Fin N → ℝ) :
    chainHistoryArrayEquiv N (m+1) (h,y) = Fin.snoc (chainHistoryArrayEquiv N m h) y := by
  change (Fin.insertNthEquiv (fun _ : Fin (m+1) => Fin N → ℝ) (Fin.last m))
    (y, chainHistoryArrayEquiv N m h) = _
  exact Fin.insertNth_last' _ _

/-- The reference measure becomes exactly one ordered-chamber measure per
observation, with no factorial introduced by the carrier conversion. -/
theorem measurePreserving_chainHistoryArrayEquiv (I : Interval) (N m : ℕ) :
    MeasurePreserving (chainHistoryArrayEquiv N m) (chainHistoryMeasure I N m)
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N) := by
  induction m with
  | zero =>
    refine ⟨(chainHistoryArrayEquiv N 0).measurable, ?_⟩
    change Measure.map (chainHistoryArrayEquiv N 0) (Measure.dirac ()) = _
    rw [Measure.map_dirac' (chainHistoryArrayEquiv N 0).measurable]
    exact (Measure.pi_of_empty _ _).symm
  | succ m ih =>
    have hp := ih.prod (MeasurePreserving.id (orderedRowMeasure I N))
    have hc := Measure.measurePreserving_swap
      (μ := Measure.pi fun _ : Fin m => orderedRowMeasure I N) (ν := orderedRowMeasure I N)
    have hs := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m+1) => orderedRowMeasure I N) (Fin.last m)).symm
    exact hs.comp (hc.comp hp)

@[simp]
theorem Process.chainHistoryArrayEquiv_chainObservation {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Process Ω N) (τ : ℕ → ℝ≥0) (m : ℕ) (ω : Ω) :
    chainHistoryArrayEquiv N m (P.chainObservation τ m ω) =
      (fun i : Fin m => P.path (τ (i.val+1)) ω) := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    change chainHistoryArrayEquiv N (m+1) (P.chainObservation τ m ω, P.path (τ (m+1)) ω) = _
    rw [chainHistoryArrayEquiv_succ, ih]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

/-- Pushforward of a density through a measurable equivalence. -/
theorem map_withDensity_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) = (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  calc
    _ = ∫⁻ a, φ (e a) ∂μ.withDensity f := lintegral_map hφ e.measurable
    _ = ∫⁻ a, f a * φ (e a) ∂μ := lintegral_withDensity_eq_lintegral_mul μ hf
      (show Measurable (fun a => φ (e a)) from hφ.comp e.measurable)
    _ = ∫⁻ b, f (e.symm b) * φ b ∂Measure.map e μ := by
      rw [lintegral_map (by fun_prop) e.measurable]
      simp only [e.symm_apply_apply]
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ (hf.comp e.symm.measurable) hφ).symm

/-- The actual process law on ordinary labelled observation arrays. -/
theorem IsNoncolliding.observationArray_density {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) P.law =
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N).withDensity
        (fun y => chronologicalWeight (p.doobTransitionWeight N) τ x m
          ((chainHistoryArrayEquiv N m).symm y)) := by
  have hObs : (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) =
      (chainHistoryArrayEquiv N m) ∘ (P.chainObservation τ m) := by
    funext ω
    exact (P.chainHistoryArrayEquiv_chainObservation τ m ω).symm
  rw [hObs, ← Measure.map_map (chainHistoryArrayEquiv N m).measurable
    ((P.measurable_chainObservation τ hτ.monotone m).mono (P.filtration.le _) le_rfl),
    hP.chainObservation_density hx τ hτ hτ₀ m,
    map_withDensity_measurableEquiv _ _ _
      (measurable_chronologicalWeight _ τ x
        (fun k => p.measurable_doobTransitionWeight N _
          (tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self k)))) m),
    (measurePreserving_chainHistoryArrayEquiv I N m).map_eq]

/-- Adjoin the deterministic initial row to an ordinary observation array. -/
def initialRows {N m : ℕ} (x : Fin N → ℝ) (y : Fin m → Fin N → ℝ) :
    Fin (m+1) → Fin N → ℝ := Fin.cons x y

/-- Initial row followed by all observation rows, in chronological order. -/
def chainRows {N : ℕ} (x : Fin N → ℝ) (m : ℕ) (h : ChainHistory N m) :
    Fin (m+1) → Fin N → ℝ := Fin.cons x (chainHistoryArrayEquiv N m h)

theorem chainRows_last {N : ℕ} (x : Fin N → ℝ) (m : ℕ) (h : ChainHistory N m) :
    chainRows x m h (Fin.last m) = chainLast x m h := by
  cases m with
  | zero => simp [chainRows, chainLast]
  | succ m =>
    rcases h with ⟨h,y⟩
    simp [chainRows, chainHistoryArrayEquiv_succ, chainLast]

/-- The recursive density is literally the product over chronological edges. -/
theorem chronologicalWeight_eq_prod {N : ℕ}
    (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (m : ℕ) (h : ChainHistory N m) :
    chronologicalWeight q τ x m h =
      ∏ i : Fin m, q (τ (i.val+1)-τ i.val)
        (chainRows x m h i.castSucc) (chainHistoryArrayEquiv N m h i) := by
  induction m with
  | zero => simp [chronologicalWeight]
  | succ m ih =>
    rcases h with ⟨h,y⟩
    change chronologicalWeight q τ x m h * q (τ (m+1)-τ m) (chainLast x m h) y = _
    rw [Fin.prod_univ_castSucc, ih h]
    simp only [chainRows, chainHistoryArrayEquiv_succ, Fin.cons_snoc_eq_snoc_cons,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← chainRows, chainRows_last]

/-- Every reference observation row lies in the strict chamber almost everywhere. -/
theorem ae_observationArray_strictChamber (I : Interval) (N m : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin m => orderedRowMeasure I N), ∀ i, strictChamber I (y i) := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => orderedRowMeasure I N) (i := i) (ae_restrict_mem (measurableSet_strictChamber I N))

theorem strictChamber_cons {N m : ℕ} {I : Interval} (x : Fin N → ℝ)
    (y : Fin m → Fin N → ℝ) (hx : strictChamber I x) (hy : ∀ i, strictChamber I (y i)) :
    ∀ i, strictChamber I (initialRows x y i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx
  · exact hy j

/-- Literal chronological product of the one-step densities, in
ordinary labelled observation coordinates. Each factor is a nonnegative
measure density, expressed by `ENNReal.ofReal` as in the definition. -/
theorem IsNoncolliding.observationArray_doobDensity {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    Measure.map (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) P.law =
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N).withDensity
        (fun y => ∏ i : Fin m, ENNReal.ofReal (doobDensity C p.density (τ (i.val+1)-τ i.val)
          (initialRows x y i.castSucc) (y i))) := by
  rw [hP.observationArray_density hx τ hτ hτ₀ m]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N m] with y hy
  rw [chronologicalWeight_eq_prod]
  simp only [chainRows, MeasurableEquiv.apply_symm_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact p.doobTransitionWeight_eq _ (tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self i.val)))
    _ _ (strictChamber_cons x y hx hy i.castSucc) (hy i) |>.trans (by
      rw [NNReal.coe_sub (hτ.monotone (Nat.le_succ i.val))])

/-- The real chronological product in §5. Its nonnegativity is retained as a
separate input when it is used as a real, rather than ENNReal, density. -/
def chronologicalDoobDensity {N m : ℕ} (C : Coefficients) (p : ScalarDensity)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (y : Fin m → Fin N → ℝ) : ℝ :=
  ∏ i : Fin m, doobDensity C p (τ (i.val+1)-τ i.val) (initialRows x y i.castSucc) (y i)

/-- The real product density follows once positivity of the one-step Doob
rows has been proved; positivity is not inferred from `ofReal` in the one-step measure statement. -/

theorem IsNoncolliding.observationArray_realDoobDensity {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ)
    (hNonnegative : ∀ (k : ℕ) (z w : Fin N → ℝ), strictChamber I z → strictChamber I w →
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w) :
    Measure.map (fun ω => fun i : Fin m => P.path (τ (i.val+1)) ω) P.law =
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N).withDensity
        (fun y => ENNReal.ofReal (chronologicalDoobDensity C p.density τ x y)) := by
  rw [hP.observationArray_doobDensity hx τ hτ hτ₀ m]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N m] with y hy
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    hNonnegative i.val _ _ (strictChamber_cons x y hx hy i.castSucc) (hy i))).symm

/-- The precise Newton initial determinant, scalar links, and backward Newton
terminal determinant in (73)/(78), on the ordinary observation array. -/
def newtonFactorizedArrayDensity {N M : ℕ} (C : Coefficients) (p : ScalarDensity)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ) : ℝ :=
  (newtonDividedDifferenceRows x
    (Matrix.of (fun i j => p ((τ 1 : ℝ)-(τ 0 : ℝ)) (x i) (y 0 j)))).det *
  (∏ i : Fin M, scalarTransitionDeterminant p ((τ (i.val+2) : ℝ)-(τ (i.val+1) : ℝ))
    (y i.castSucc) (y i.succ)) *
  (Matrix.of (fun i j => realPolynomialFlow C (-((τ (M+1) : ℝ)-(τ 0 : ℝ)))
    (realNewtonTerminalPolynomial x j) (y (Fin.last M) i))).det

/-- The literal chronological real density is the checked §5 Newton
factorization, with all time differences and all N-dependent factors retained. -/
theorem chronologicalDoobDensity_eq_newtonFactorizedArrayDensity {N M : ℕ}
    (C : Coefficients) (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ)
    (hx : StrictMono x) (hy : ∀ i, StrictMono (y i)) :
    chronologicalDoobDensity C p τ x y = newtonFactorizedArrayDensity C p τ x y := by
  have hrows : ∀ i, StrictMono (initialRows x y i) := by
    intro i
    refine Fin.cases hx (fun j => hy j) i
  have h := strict_multitime_density_factorization C p
    (fun i : Fin (M+2) => (τ i.val : ℝ)) (initialRows x y) hrows
  simpa [chronologicalDoobDensity, newtonFactorizedArrayDensity, initialRows,
    Fin.castSucc_succ, Fin.cons_last, Nat.add_assoc] using h

/-- The actual process finite-dimensional law has the §5 determinantal
factorization once the independently required nonnegativity of the real Doob
rows is available. -/
theorem IsNoncolliding.observationArray_newtonDensity {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (M : ℕ)
    (hNonnegative : ∀ (k : ℕ) (z w : Fin N → ℝ),
      strictChamber I z → strictChamber I w →
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w) :
    Measure.map (fun ω => fun i : Fin (M+1) => P.path (τ (i.val+1)) ω) P.law =
      (Measure.pi fun _ : Fin (M+1) => orderedRowMeasure I N).withDensity
        (fun y => ENNReal.ofReal (newtonFactorizedArrayDensity C p.density τ x y)) := by
  rw [hP.observationArray_realDoobDensity hx τ hτ hτ₀ (M+1) hNonnegative]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N (M+1)] with y hy
  rw [chronologicalDoobDensity_eq_newtonFactorizedArrayDensity C p.density τ x y hx.2
    (fun i => (hy i).2)]

/-- Extend any finite full schedule by unit increments after its final time.
This is only a coordinate convenience for finite-dimensional laws. -/
def extendFullObservationTimes {m : ℕ} (t : Fin (m+1) → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  if h : n ≤ m then t ⟨n, Nat.lt_succ_of_le h⟩ else t (Fin.last m) + ((n-m : ℕ) : ℝ≥0)

@[simp]
theorem extendFullObservationTimes_apply {m : ℕ} (t : Fin (m+1) → ℝ≥0) (i : Fin (m+1)) :
    extendFullObservationTimes t i.val = t i := by
  simp [extendFullObservationTimes, Nat.le_of_lt_succ i.isLt]

theorem strictMono_extendFullObservationTimes {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ht : StrictMono t) : StrictMono (extendFullObservationTimes t) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n < m
  · simp only [extendFullObservationTimes, dite_eq_left (by omega : n ≤ m),
      dite_eq_left (by omega : n+1 ≤ m)]
    apply ht
    exact Nat.lt_succ_self n
  · by_cases he : n = m
    · subst n
      simp only [extendFullObservationTimes, dite_eq_left (le_refl m),
        dite_eq_right (by omega : ¬m+1 ≤ m), Nat.add_sub_cancel_left, Nat.cast_one]
      change t (Fin.last m) < t (Fin.last m) + 1
      exact lt_add_one _
    · have hmn : m < n := by omega
      simp only [extendFullObservationTimes, dite_eq_right (by omega : ¬n ≤ m),
        dite_eq_right (by omega : ¬n+1 ≤ m)]
      apply add_lt_add_right
      exact_mod_cast (by omega : n-m < n+1-m)

/-- A finite list of positive observation times, preceded by the actual initial
time zero and extended harmlessly beyond the finite observation horizon. -/
def finiteObservationSchedule {m : ℕ} (times : Fin m → ℝ≥0) : ℕ → ℝ≥0 :=
  extendFullObservationTimes (Fin.cons 0 times)

@[simp]
theorem finiteObservationSchedule_zero {m : ℕ} (times : Fin m → ℝ≥0) :
    finiteObservationSchedule times 0 = 0 := by
  exact extendFullObservationTimes_apply (Fin.cons 0 times) 0

@[simp]
theorem finiteObservationSchedule_observation {m : ℕ} (times : Fin m → ℝ≥0) (i : Fin m) :
    finiteObservationSchedule times (i.val+1) = times i := by
  exact extendFullObservationTimes_apply (Fin.cons 0 times) i.succ

theorem strictMono_finiteObservationSchedule {m : ℕ} (times : Fin m → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    StrictMono (finiteObservationSchedule times) :=
  strictMono_extendFullObservationTimes _ (Fin.strictMono_cons.mpr ⟨hpos,ht⟩)

/-- Finite-time version of the actual chronological product-density law, with
no infinite observation schedule among its premises. -/
theorem IsNoncolliding.finiteObservationArray_doobDensity
    {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : strictChamber I x)
    (times : Fin m → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    Measure.map (fun ω => fun i : Fin m => P.path (times i) ω) P.law =
      (Measure.pi fun _ : Fin m => orderedRowMeasure I N).withDensity
        (fun y => ∏ i : Fin m, ENNReal.ofReal (doobDensity C p.density
          ((times i : ℝ)-(finiteObservationSchedule times i.val : ℝ))
          (initialRows x y i.castSucc) (y i))) := by
  simpa only [finiteObservationSchedule_observation] using
    hP.observationArray_doobDensity hx (finiteObservationSchedule times)
      (strictMono_finiteObservationSchedule times ht hpos) (finiteObservationSchedule_zero times) m

end
end ExactSolIPS
