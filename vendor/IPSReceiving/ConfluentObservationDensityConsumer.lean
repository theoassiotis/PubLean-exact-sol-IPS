import ExactSolIPS.MixedEntranceEstimates
import ExactSolIPS.NewtonEntranceCorrelation
import CanonicalScalarDerivativeConsumer
import IntrinsicPaperEndpointsConsumer
import LabelledChainConsumer
import Mathlib.Analysis.Matrix.MeasurableSpace

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem entranceDensity_eq_transition
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} {N : ℕ}
    (Q : NoncollidingSemigroup I C N p) {x : Fin N → ℝ}
    (hx : Direction.up.chamber I x) {t : ℝ≥0} (ht : 0 < t)
    (hMoment : PolynomialDensityAgreement I C p)
    (hSign : ∀ z, strictChamber I z → 0 ≤ᵐ[chamberLebesgue I N] doobDensity C p.density t z)
    {d : (Fin N → ℝ) → ℝ} (hd : Integrable d (chamberLebesgue I N))
    (hPos : 0 ≤ᵐ[chamberLebesgue I N] d)
    [IsProbabilityMeasure ((chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (d y)))]
    (hL1 : Tendsto (fun z => ∫ y, ‖doobDensity C p.density t z y - d y‖ ∂chamberLebesgue I N)
      (𝓝[{z | strictChamber I z}] x) (𝓝 0)) :
    Q.transition t x = (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (d y)) := by
  let ν := (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (d y))
  let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
  let : (𝓝[{z | strictChamber I z}] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  ext A hA
  let f := A.indicator (fun _ : Fin N → ℝ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have hBound (y : Fin N → ℝ) : ‖f y‖ ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [f, hy]
  have hDensity := tendsto_integral_withDensity_ofReal_of_L1 hd hPos
    ((show ∀ᶠ z in 𝓝[{z | strictChamber I z}] x, strictChamber I z from self_mem_nhdsWithin).mono
      fun z hz => ⟨(doobDensity_normalization_of_polynomialDensityAgreement I C p t
        (by exact_mod_cast ht) z hz hMoment).1, hSign z hz⟩)
    hL1 f hf zero_le_one hBound
  have hConv : Tendsto (fun z => ∫ y, f y ∂Q.transition t z)
      (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y, f y ∂ν)) := by
    apply hDensity.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Q.strictStartDensity t ht z hz]
  have hEq := tendsto_nhds_unique (Q.entranceLimit_boundedBorel t ht x hx f hf 1 hBound) hConv
  simp [f, integral_indicator hA, measureReal_def] at hEq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq

/-- The chronological density with a specified first-row density and the
actual Doob density on each subsequent observation interval. -/
private def entranceWeight {N : ℕ} (f : (Fin N → ℝ) → ℝ≥0∞)
    (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞)
    (τ : ℕ → ℝ≥0) : (m : ℕ) → ChainHistory N m → ℝ≥0∞
  | 0 => fun _ => 1
  | 1 => fun h => f h.2
  | m+2 => fun h => entranceWeight f q τ (m+1) h.1 * q (τ (m+2) - τ (m+1)) h.1.2 h.2

private theorem measurable_entranceWeight {N : ℕ} {f : (Fin N → ℝ) → ℝ≥0∞}
    {q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞} {τ : ℕ → ℝ≥0}
    (hf : Measurable f) (hq : ∀ m, Measurable (Function.uncurry (q (τ (m+2)-τ (m+1))))) (m : ℕ) :
    Measurable (entranceWeight f q τ (m+1)) := by
  induction m with
  | zero => exact hf.comp measurable_snd
  | succ m ih =>
    exact (ih.comp measurable_fst).mul ((hq m).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private theorem entranceHistoryLaw_with_first_density
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} {N : ℕ}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    {f : (Fin N → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hFirst : Q.transition (τ 1) x = (orderedRowMeasure I N).withDensity f) (m : ℕ) :
    Q.entranceHistoryLaw τ x (m+1) = (chainHistoryMeasure I N (m+1)).withDensity
      (entranceWeight f (p.doobTransitionWeight N) τ (m+1)) := by
  let q := p.doobTransitionWeight N
  have hLag (k : ℕ) : 0 < τ (k+2)-τ (k+1) := tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self _))
  have hq (k : ℕ) : Measurable (Function.uncurry (q (τ (k+2)-τ (k+1)))) :=
    p.measurable_doobTransitionWeight N _ (hLag k)
  induction m with
  | zero =>
    let κ := Q.entranceHistoryStep τ x 0
    let : IsMarkovKernel κ := Q.isMarkovKernel_entranceHistoryStep τ x hx 0
    change Measure.dirac () ⊗ₘ κ =
      ((Measure.dirac (() : ChainHistory N 0)).prod (orderedRowMeasure I N)).withDensity
        (fun z => f z.2)
    have hFiber (u : ChainHistory N 0) : κ u =
        (orderedRowMeasure I N).withDensity f := hFirst
    have h := compProd_withDensity_formula (μ := Measure.dirac (() : ChainHistory N 0))
      (f := 1) (g := fun _ y => f y) measurable_const (hf.comp measurable_snd)
      κ (Eventually.of_forall hFiber)
    simpa only [withDensity_one, Pi.one_apply, one_mul] using h
  | succ m ih =>
    rw [NoncollidingSemigroup.entranceHistoryLaw, ih]
    let κ := Q.entranceHistoryStep τ x (m+1)
    let : IsMarkovKernel κ := Q.isMarkovKernel_entranceHistoryStep τ x hx (m+1)
    let g (h : ChainHistory N (m+1)) (y : Fin N → ℝ) :=
      q (τ (m+2)-τ (m+1)) (chainLast x (m+1) h) y
    let w := entranceWeight f q τ (m+1)
    change ((chainHistoryMeasure I N (m+1)).withDensity w) ⊗ₘ κ =
      ((chainHistoryMeasure I N (m+1)).prod (orderedRowMeasure I N)).withDensity
        (fun z => w z.1 * g z.1 z.2)
    have harg : Measurable (fun z : ChainHistory N (m+1) × (Fin N → ℝ) =>
        (chainLast x (m+1) z.1, z.2)) :=
      ((measurable_chainLast x (m+1)).comp measurable_fst).prodMk measurable_snd
    have hg : Measurable (Function.uncurry g) := by
      have he : Function.uncurry g = Function.uncurry (q (τ (m+2)-τ (m+1))) ∘
          (fun z : ChainHistory N (m+1) × (Fin N → ℝ) => (chainLast x (m+1) z.1, z.2)) := rfl
      rw [he]
      exact (hq m).comp harg
    have hw : Measurable w := measurable_entranceWeight hf hq m
    refine compProd_withDensity_formula (f := w) (g := g) hw hg κ ?_
    have hStrict : ∀ᵐ h ∂chainHistoryMeasure I N (m+1), strictChamber I (chainLast x (m+1) h) := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_strictChamber I N).preimage measurable_snd)).mpr
      exact Eventually.of_forall fun _ => ae_restrict_mem (measurableSet_strictChamber I N)
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hStrict] with h hh
    change Q.markovKernel _ (chainLast x (m+1) h) = _
    rw [Q.markovKernel_apply _ _ hh, Q.strictStartDensity _ (hLag m) _ hh]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    exact (p.doobTransitionWeight_eq _ (hLag m) _ y hh hy).symm

private theorem entranceWeight_eq_prod {N : ℕ} (f : (Fin N → ℝ) → ℝ≥0∞)
    (q : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞) (τ : ℕ → ℝ≥0)
    (m : ℕ) (h : ChainHistory N (m+1)) :
    let y := chainHistoryArrayEquiv N (m+1) h
    entranceWeight f q τ (m+1) h = f (y 0) * ∏ i : Fin m,
      q (τ (i.val+2)-τ (i.val+1)) (y i.castSucc) (y i.succ) := by
  induction m with
  | zero =>
    rcases h with ⟨_, y⟩
    simp only [entranceWeight, chainHistoryArrayEquiv_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    congr 1
  | succ m ih =>
    rcases h with ⟨h, y⟩
    dsimp only
    rw [chainHistoryArrayEquiv_succ, Fin.prod_univ_castSucc]
    have hcast (i : Fin m) : i.castSucc.succ = i.succ.castSucc := rfl
    rcases h with ⟨h,z⟩
    simp only [entranceWeight, ih (h,z), hcast, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last, ← Fin.castSucc_zero, chainHistoryArrayEquiv_succ, mul_assoc,
      Fin.succ_last]

/-- The three determinants in (73), with continuous Newton rows at the
first observation. The last determinant already contains the exponential
Doob normalization. -/
def confluentNewtonArrayDensity {N m : ℕ} (C : Coefficients) (p : ScalarDensity)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (F : Fin N → ℝ → ℝ) (y : Fin (m+1) → Fin N → ℝ) : ℝ :=
  (Matrix.of (fun i j => F i (y 0 j))).det *
    (∏ i : Fin m, scalarTransitionDeterminant p ((τ (i.val+2) : ℝ)-(τ (i.val+1) : ℝ))
      (y i.castSucc) (y i.succ)) *
    (Matrix.of (fun i j => realPolynomialFlow C (-(τ (m+1) : ℝ))
      (realNewtonTerminalPolynomial x j) (y (Fin.last m) i))).det

private theorem confluentNewtonArrayDensity_eq_prod {N m : ℕ} (C : Coefficients) (p : ScalarDensity)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (F : Fin N → ℝ → ℝ) (y : Fin (m+1) → Fin N → ℝ)
    (hy : ∀ i, StrictMono (y i)) :
    confluentNewtonArrayDensity C p τ x F y = newtonEntranceDensity C (τ 1) F (y 0) *
      ∏ i : Fin m, doobDensity C p ((τ (i.val+2) : ℝ)-(τ (i.val+1) : ℝ)) (y i.castSucc) (y i.succ) := by
  unfold confluentNewtonArrayDensity newtonEntranceDensity
  rw [det_backwardFlow_newtonTerminalPolynomial_real]
  cases m with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    simp only [hlast, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    ring
  | succ m =>
    have hProd := prod_doobDensity_telescoping C p (fun i : Fin (m+2) => (τ (i.val+1) : ℝ)) y
      (fun i => (hy i).injective)
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero] at hProd
    rw [hProd]
    have hΔ := vandermonde_ne_zero_of_injective _ (hy 0).injective
    have hexp : Real.exp (-(τ (m+2) : ℝ) * vandermondeEigenvalue C N) =
        Real.exp (-(τ 1 : ℝ) * vandermondeEigenvalue C N) *
          Real.exp (-((τ (m+2) : ℝ)-(τ 1 : ℝ)) * vandermondeEigenvalue C N) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp

/-- The actual finite observation law of (73) at every interior weak start.
Only the first kernel uses the confluent extension. All later transitions
are between strict rows and use the ordinary scalar determinants. -/
theorem NoncollidingSemigroup.exists_entranceObservationLaw_confluentNewtonDensity
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} {N : ℕ}
    (Q : NoncollidingSemigroup I C N p) (hN : 0 < N)
    (hL1 : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ F : Fin N → ℝ → ℝ,
      (∀ i, ContinuousOn (F i) I.carrier ∧ ∀ y ∈ I.carrier,
        Tendsto (fun z => newtonDividedDifferenceDensity p.density (τ 1) z i y)
          (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y))) ∧
      ∀ m, Q.entranceObservationLaw τ x (m+1) =
        (Measure.pi fun _ : Fin (m+1) => orderedRowMeasure I N).withDensity
          (fun y => ENNReal.ofReal (confluentNewtonArrayDensity C p.density τ x F y)) := by
  classical
  have ht : 0 < τ 1 := by rw [← hτ₀]; exact hτ (by decide)
  have ht' : (0 : ℝ) < τ 1 := by exact_mod_cast ht
  obtain ⟨F, hF, hInt, hPos, _, hProb, hConv⟩ :=
    hL1.exists_probability_newtonEntranceDensity hMoment ht' hN (hKM _ ht') x hx
  let d := newtonEntranceDensity C (τ 1) F
  have hSign {s : ℝ} (hs : 0 < s) {z w : Fin N → ℝ}
      (hz : strictChamber I z) (hw : strictChamber I w)
      (hdet : 0 ≤ scalarTransitionDeterminant p.density s z w) : 0 ≤ doobDensity C p.density s z w :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hw.2).le)
      (vandermonde_pos_of_strictMono hz.2).le) hdet
  have hFirst := entranceDensity_eq_transition Q hx ht hMoment (fun z hz => by
    filter_upwards [hKM _ ht' z hz, ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with w hdet hw
    exact hSign ht' hz hw hdet) (d := d) hInt hPos hConv
  let F' (i : Fin N) := I.carrier.piecewise (F i) (fun _ => 0)
  have hF' (i : Fin N) : Measurable (F' i) :=
    (hF i).1.measurable_piecewise continuousOn_const I.measurableSet_carrier
  let f (y : Fin N → ℝ) := ENNReal.ofReal (newtonEntranceDensity C (τ 1) F' y)
  have hf : Measurable f := by
    have hV : Measurable (vandermonde (N := N)) := by unfold vandermonde; fun_prop
    have hM : Measurable (fun y : Fin N → ℝ => Matrix.of (fun i j => F' i (y j))) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => (hF' i).comp (measurable_pi_apply j)
    have hD : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.det) := continuous_id.matrix_det
    exact ((measurable_const.mul hV).mul (hD.measurable.comp hM)).ennreal_ofReal
  have hfEq (y : Fin N → ℝ) (hy : strictChamber I y) : f y = ENNReal.ofReal (d y) := by
    simp only [f, d, newtonEntranceDensity, F', Set.piecewise_eq_of_mem _ _ _ (hy.1 _)]
  have hν : Q.transition (τ 1) x = (orderedRowMeasure I N).withDensity f := by
    rw [hFirst]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    exact (hfEq y hy).symm
  refine ⟨F, hF, fun m => ?_⟩
  have hLag (i : ℕ) : 0 < τ (i+2) - τ (i+1) := tsub_pos_iff_lt.mpr (hτ (Nat.lt_succ_self _))
  rw [NoncollidingSemigroup.entranceObservationLaw,
    entranceHistoryLaw_with_first_density Q τ hτ x hx hf hν m,
    map_withDensity_measurableEquiv _ _ _
      (measurable_entranceWeight hf (fun i => p.measurable_doobTransitionWeight N _ (hLag i)) m),
    (measurePreserving_chainHistoryArrayEquiv I N (m+1)).map_eq]
  apply withDensity_congr_ae
  filter_upwards [ae_observationArray_strictChamber I N (m+1),
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (m+1) => orderedRowMeasure I N)
      (i := 0) hPos] with y hy hpy
  rw [entranceWeight_eq_prod]
  simp only [MeasurableEquiv.apply_symm_apply]
  rw [hfEq _ (hy 0), confluentNewtonArrayDensity_eq_prod C p.density τ x F y (fun i => (hy i).2),
    ENNReal.ofReal_mul hpy]
  have hNonneg (i : Fin m) :
      0 ≤ doobDensity C p.density ((τ (i.val+2) : ℝ)-(τ (i.val+1) : ℝ)) (y i.castSucc) (y i.succ) := by
    have hl : (0 : ℝ) < (τ (i.val+2) : ℝ)-(τ (i.val+1) : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self (i.val+1)))
    exact hSign hl (hy _) (hy _) (scalarTransitionDeterminant_nonnegative_of_ae p _ hl
      (y i.castSucc) (hy i.castSucc).1 (hKM _ hl _ (hy i.castSucc)) (y i.succ) (hy i.succ))
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hNonneg i)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [p.doobTransitionWeight_eq _ (hLag i) _ _ (hy _) (hy _),
    NNReal.coe_sub (hτ.monotone (Nat.le_succ _))]

private theorem confluentDensity_scalarInputs_atLevel
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) (i : Fin (n+1))
    (p : ScalarTransitions I (C.atLevel (n+1) (i.val+1))) :
    ScalarStartDerivativeLocalL1 p ∧ PolynomialDensityAgreement I (C.atLevel (n+1) (i.val+1)) p ∧
      ∀ (t : ℝ), 0 < t → ∀ z : Fin (n+1) → ℝ, strictChamber I z →
        0 ≤ᵐ[chamberLebesgue I (n+1)] scalarTransitionDeterminant p.density t z := by
  let : IsProbabilityMeasure (constructedBrownianDriverMeasure (Fin (n+1))) :=
    constructedBrownianDriverMeasure_probability (Fin (n+1))
  let D := ipsEdgeSourceData_of_standing h
  let H := constructedRankFamily D i
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  have hLaw (t : ℝ≥0) (_ : 0 < t) (z : I.carrier) : p.coordinateKernel t z.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) :=
    p.coordinateKernel_eq_actual_of_intrinsicLaw h i H hNull D.anchor_mem one_pos t z
  have hInputs := canonicalScalar_newtonInputs_of_coordinateLaw (N := n+1)
    h i p H hNull D.anchor_mem one_pos hLaw
  exact ⟨canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull D.anchor_mem one_pos hLaw,
    hInputs.2.1, hInputs.1⟩

/-- Proposition 5.3 at arbitrary interior weak starts, for the actual
positive-time observation law and with all scalar inputs discharged by Standing. -/
theorem IsNoncolliding.exists_finiteObservationArray_confluentNewtonDensity_of_standing
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {n m : ℕ}
    (h : Standing I C (n+1)) {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C (n+1) p}
    {x : Fin (n+1) → ℝ} (hx : Direction.up.chamber I x)
    {P : Process Ω (n+1)} (hP : IsNoncolliding Q x P)
    (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    ∃ F : Fin (n+1) → ℝ → ℝ,
      (∀ i, ContinuousOn (F i) I.carrier ∧ ∀ y ∈ I.carrier,
        Tendsto (fun z => newtonDividedDifferenceDensity p.density (times 0) z i y)
          (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y))) ∧
      Measure.map (fun ω => fun i : Fin (m+1) => P.path (times i) ω) P.law =
        (Measure.pi fun _ : Fin (m+1) => orderedRowMeasure I (n+1)).withDensity
          (fun y => ENNReal.ofReal (confluentNewtonArrayDensity C p.density
            (finiteObservationSchedule times) x F y)) := by
  let i := Fin.last n
  have hTop : C.atLevel (n+1) (i.val+1) = C := by cases C; simp [i, Coefficients.atLevel]
  have hInputs := confluentDensity_scalarInputs_atLevel h i
  rw [hTop] at hInputs
  obtain ⟨hL1, hMoment, hKM⟩ := hInputs p
  obtain ⟨F, hF, hDensity⟩ := Q.exists_entranceObservationLaw_confluentNewtonDensity
    (Nat.succ_pos n) hL1 hMoment hKM (finiteObservationSchedule times)
    (strictMono_finiteObservationSchedule times ht hpos) (finiteObservationSchedule_zero times) x hx
  refine ⟨F, ?_, (hP.finiteObservationArray_entranceLaw hx times ht hpos).trans (hDensity m)⟩
  have hFirstTime : finiteObservationSchedule times 1 = times 0 :=
    finiteObservationSchedule_observation times (0 : Fin (m+1))
  rw [hFirstTime] at hF
  exact hF

#print axioms IsNoncolliding.exists_finiteObservationArray_confluentNewtonDensity_of_standing

end
end ExactSolIPS
