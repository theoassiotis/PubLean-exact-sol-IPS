module

public import InfiniteDyson.DysonCutoffSolution
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Deterministic coherence and gluing of finite Dyson cutoff solutions.
These are localization prerequisites for the finite existence/noncollision
input (1.1) used in Assiotis–Li, arXiv:2609.26386v1, §8.3 (external context
AGZ [2]). Global collision avoidance is a separate mathematical input. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Same-driver cutoff solutions coincide on a horizon on which their
drifts agree along the second path. No differentiability of the common noise
is needed: it cancels before applying vector Grönwall uniqueness. -/
theorem dysonCutoff_paths_unique_on {ι : Type*} [Fintype ι]
    (β δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β ε (Y r.toNNReal) i)
    (T : Time)
    (hagree : ∀ s ≤ T, dysonCutoffDrift β ε (Y s) = dysonCutoffDrift β δ (Y s)) :
    ∀ s ≤ T, X s = Y s := by
  let b := dysonCutoffDrift (ι := ι) β δ
  let c := dysonCutoffDrift (ι := ι) β ε
  let d := fun r : ℝ => b (X r.toNNReal) - c (Y r.toNNReal)
  let D := fun r : ℝ => fun i => ∫ u in (0 : ℝ)..r, d u i
  have hb := dysonCutoffDrift_vector_lipschitz (ι := ι) β δ hδ
  have hc := dysonCutoffDrift_vector_lipschitz (ι := ι) β ε hε
  have hbc (i : ι) : Continuous (fun r : ℝ => b (X r.toNNReal) i) := by
    convert! (continuous_apply i).comp ((hb.continuous.comp hXc).comp continuous_real_toNNReal) using 1
  have hcc (i : ι) : Continuous (fun r : ℝ => c (Y r.toNNReal) i) := by
    convert! (continuous_apply i).comp ((hc.continuous.comp hYc).comp continuous_real_toNNReal) using 1
  have hdc : Continuous d :=
    ((hb.continuous.comp hXc).comp continuous_real_toNNReal).sub
      ((hc.continuous.comp hYc).comp continuous_real_toNNReal)
  have hD (r : ℝ) : HasDerivAt D (d r) r := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := (continuous_apply i).comp hdc
    exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hdiff (r : ℝ) (hr : 0 ≤ r) : D r = X r.toNNReal - Y r.toNNReal := by
    funext i
    dsimp only [D, d, Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      ((hbc i).intervalIntegrable _ _) ((hcc i).intervalIntegrable _ _)]
    have hx := hXe r.toNNReal i
    have hy := hYe r.toNNReal i
    rw [Real.coe_toNNReal r hr] at hx hy
    change X r.toNNReal i = x i + B r.toNNReal i + ∫ u in (0 : ℝ)..r, b (X u.toNNReal) i at hx
    change Y r.toNNReal i = x i + B r.toNNReal i + ∫ u in (0 : ℝ)..r, c (Y u.toNNReal) i at hy
    linarith
  have hzero : D 0 = 0 := by ext i; simp [D]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := D) (f' := d) (K := (Real.toNNReal (3 * |β| * (Fintype.card ι : ℝ) / δ ^ 2) : ℝ))
    (a := 0) (b := (T : ℝ))
    (fun r _ => (hD r).continuousAt.continuousWithinAt)
    (fun r _ => (hD r).hasDerivWithinAt) hzero
    (fun r hr => by
      have hs : r.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
        exact hr.2.le
      rw [hdiff r hr.1]
      change ‖b (X r.toNNReal) - c (Y r.toNNReal)‖ ≤ _
      rw [show c (Y r.toNNReal) = b (Y r.toNNReal) from hagree r.toNNReal hs]
      simpa only [dist_eq_norm] using hb.dist_le_mul (X r.toNNReal) (Y r.toNNReal))
  intro s hs
  have he := hz (s : ℝ) ⟨s.coe_nonneg, hs⟩
  rw [hdiff s s.coe_nonneg, Real.toNNReal_coe] at he
  exact sub_eq_zero.mp he

/-- Nested cutoff solutions agree whenever the finer path stays in the
common separated region. This is the deterministic local coherence step. -/
theorem dysonCutoff_paths_coherent {ι : Type*} [Fintype ι]
    (β δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β ε (Y r.toNNReal) i)
    (T : Time) (hgap : ∀ s ≤ T, ∀ i j, i ≠ j → δ ≤ |Y s i - Y s j|) :
    ∀ s ≤ T, X s = Y s := by
  apply dysonCutoff_paths_unique_on β δ ε hδ hε x B X Y hXc hYc hXe hYe T
  intro s hs
  funext i
  rw [dysonCutoffDrift_eq_reciprocal_sum β ε hε (Y s)
    (fun i j hij => hεδ.trans (hgap s hs i j hij)),
    dysonCutoffDrift_eq_reciprocal_sum β δ hδ (Y s) (hgap s hs)]

/-- Coherence can be checked on the coarser path alone. This form permits
localization by that path's exit time, with no prior control of the finer path. -/
theorem dysonCutoff_paths_coherent_of_coarse_gap {ι : Type*} [Fintype ι]
    (β δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β ε (Y r.toNNReal) i)
    (T : Time) (hgap : ∀ s ≤ T, ∀ i j, i ≠ j → δ ≤ |X s i - X s j|) :
    ∀ s ≤ T, X s = Y s := by
  have h := dysonCutoff_paths_unique_on β ε δ hε hδ x B Y X hYc hXc hYe hXe T
    (fun s hs => by
      ext i
      rw [dysonCutoffDrift_eq_reciprocal_sum β δ hδ (X s) (hgap s hs),
        dysonCutoffDrift_eq_reciprocal_sum β ε hε (X s)
          (fun i j hij => hεδ.trans (hgap s hs i j hij))])
  exact fun s hs => (h s hs).symm

/-- The finite compact-domain boundary: a radius exit or a pair-distance
exit. Strict inequalities describe the interior safe region. -/
def dysonCutoffUnsafe {ι : Type*} [Fintype ι] (δ R : ℝ) (z : ι → ℝ) : Prop :=
  R ≤ ‖z‖ ∨ ∃ i j, i ≠ j ∧ |z i - z j| ≤ δ

/-- The deterministic first compact-domain exit, with `⊤` when no exit
occurs. No stopping-time or completed-filtration hypothesis enters this definition. -/
def dysonCutoffExit {ι : Type*} [Fintype ι] (δ R : ℝ) (X : Time → ι → ℝ) : WithTop Time :=
  sInf ((fun t : Time => (t : WithTop Time)) '' {t | dysonCutoffUnsafe δ R (X t)})

/-- Every pre-exit position satisfies the exact radius and separation
bounds that define the localization region. -/
theorem dysonCutoffExit_controls {ι : Type*} [Fintype ι]
    (δ R : ℝ) (X : Time → ι → ℝ) (t : Time)
    (ht : (t : WithTop Time) < dysonCutoffExit δ R X) :
    ‖X t‖ < R ∧ ∀ i j, i ≠ j → δ < |X t i - X t j| := by
  have hsafe : ¬ dysonCutoffUnsafe δ R (X t) := by
    intro hbad
    exact (not_le_of_gt ht) (sInf_le (show (t : WithTop Time) ∈
      (fun t : Time => (t : WithTop Time)) '' {t | dysonCutoffUnsafe δ R (X t)} from
        ⟨t, hbad, rfl⟩))
  constructor
  · exact lt_of_not_ge (fun h => hsafe (Or.inl h))
  · intro i j hij
    exact lt_of_not_ge (fun h => hsafe (Or.inr ⟨i, j, hij, h⟩))

/-- A cutoff path agrees with every finer cutoff path strictly before its
own compact-domain exit. The common noise remains entirely arbitrary. -/
theorem dysonCutoff_paths_coherent_before_exit {ι : Type*} [Fintype ι]
    (β δ ε R : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β ε (Y r.toNNReal) i)
    (t : Time) (ht : (t : WithTop Time) < dysonCutoffExit δ R X) : X t = Y t := by
  apply dysonCutoff_paths_coherent_of_coarse_gap β δ ε hδ hε hεδ x B X Y hXc hYc hXe hYe t
    (fun s hs i j hij => (dysonCutoffExit_controls δ R X s
      (lt_of_le_of_lt (by exact_mod_cast hs) ht)).2 i j hij |>.le) t le_rfl

/-- Decreasing reciprocal cutoffs and increasing radius bounds produce
nested exit times. This is proved from pre-exit uniqueness, not assumed. -/
theorem dysonCutoffExit_mono {ι : Type*} [Fintype ι]
    (β δ ε R S : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ) (hRS : R ≤ S)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β ε (Y r.toNNReal) i) :
    dysonCutoffExit δ R X ≤ dysonCutoffExit ε S Y := by
  apply le_sInf
  rintro _ ⟨t, hbad, rfl⟩
  by_contra ht
  have hlt : (t : WithTop Time) < dysonCutoffExit δ R X := lt_of_not_ge ht
  have he := dysonCutoff_paths_coherent_before_exit β δ ε R hδ hε hεδ x B X Y
    hXc hYc hXe hYe t hlt
  have hc := dysonCutoffExit_controls δ R X t hlt
  change dysonCutoffUnsafe ε S (Y t) at hbad
  rw [← he] at hbad
  rcases hbad with hr | ⟨i, j, hij, hg⟩
  · exact (not_lt_of_ge hr) (hc.1.trans_le hRS)
  · exact (not_lt_of_ge hg) (hεδ.trans_lt (hc.2 i j hij))

/-- An explicit finite-horizon displacement bound for each globally
regularized trajectory. The estimate uses only the bounded cutoff drift. -/
theorem dysonCutoff_displacement_bound {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) (x : ι → ℝ) (B X : Time → ι → ℝ)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i)
    (T : Time) (i : ι) :
    ‖X T i - x i - B T i‖ ≤ (|β| / 2 * (Fintype.card ι : ℝ) / δ) * (T : ℝ) := by
  have he : X T i - x i - B T i =
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal) i := by
    rw [hXe T i]
    ring
  rw [he]
  simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (T : ℝ))
      (fun r _ => dysonCutoffDrift_coordinate_bound β δ hδ (X r.toNNReal) i)

/-- Continuous distinct coordinates cannot change their initial ordering. -/
theorem strictMonoOn_of_continuous_no_collision (I : Finset ℤ)
    (X : ℤ → Time → ℝ) (hXc : ∀ i ∈ I, Continuous (X i))
    (hX0 : StrictMonoOn (fun i => X i 0) (↑I : Set ℤ))
    (hne : ∀ t i j, i ∈ I → j ∈ I → i ≠ j → X i t ≠ X j t) :
    ∀ t, StrictMonoOn (fun i => X i t) (↑I : Set ℤ) := by
  intro t i hi j hj hij
  by_contra ht
  have hc : Continuous (fun s => X i s - X j s) := (hXc i hi).sub (hXc j hj)
  have hv := intermediate_value_Icc (show (0 : Time) ≤ t from bot_le) hc.continuousOn
  have hm : (0 : ℝ) ∈ Icc (X i 0 - X j 0) (X i t - X j t) :=
    ⟨(sub_neg.mpr (hX0 hi hj hij)).le, sub_nonneg.mpr (le_of_not_gt ht)⟩
  obtain ⟨s, _hs, he⟩ := hv hm
  exact hne s i j hi hj (ne_of_lt hij) (sub_eq_zero.mp he)

/-- The measurable cutoff glue is the sequential limit, with the standard
`limUnder` fallback away from convergence. Its adaptedness holds everywhere,
so no completion is needed to discard exceptional paths. -/
def dysonCutoffGlue {Ω : Type*} (Z : ℕ → Particles Ω) : Particles Ω :=
  fun i t ω => limUnder atTop (fun n => Z n i t ω)

/-- Actual strong adaptation of the glue holds independently of any
probability-one stabilization argument. -/
theorem dysonCutoffGlue_stronglyAdapted {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (Z : ℕ → Particles Ω)
    (hZa : ∀ n i, StronglyAdapted F (Z n i)) (i : ℤ) :
    StronglyAdapted F (dysonCutoffGlue Z i) := by
  intro t
  let : MeasurableSpace Ω := F t
  exact StronglyMeasurable.limUnder (fun n => hZa n i t)

/-- The same everywhere-measurable limit preserves the exact `StrongFor`
property for the driving Brownian past. -/
theorem dysonCutoffGlue_strongFor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Particles Ω) (Z : ℕ → Particles Ω)
    (hZs : ∀ n, StrongFor P B (Z n)) : StrongFor P B (dysonCutoffGlue Z) := by
  intro i t
  let : MeasurableSpace Ω := augmentedBrownianPast P B t
  exact (StronglyMeasurable.limUnder (fun n => (hZs n i t).stronglyMeasurable)).measurable

/-- Local eventual stabilization identifies the actual measurable glue
with any chosen cutoff on the whole supplied horizon. -/
theorem dysonCutoffGlue_eq_of_eventually {Ω : Type*} (Z : ℕ → Particles Ω)
    (ω : Ω) (n : ℕ) (T : Time)
    (he : ∀ m ≥ n, ∀ i, ∀ s ≤ T, Z m i s ω = Z n i s ω) :
    ∀ i, ∀ s ≤ T, dysonCutoffGlue Z i s ω = Z n i s ω := by
  intro i s hs
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm => (he m hm i s hs).symm⟩)

/-- A family of actual strong cutoff solutions, retaining only the data
needed for deterministic localization and adapted gluing. -/
structure DysonCutoffFamily {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (B : Particles Ω)
    (I : Finset ℤ) (β : ℝ) (x : ℤ → ℝ) (δ : ℕ → ℝ)
    (Z : ℕ → Particles Ω) : Prop where
  strong : ∀ n, StrongFor P B (Z n)
  adapted : ∀ n i, StronglyAdapted F (Z n i)
  padded : ∀ n i, i ∉ I → ∀ t ω, Z n i t ω = x i
  continuous : ∀ᵐ ω ∂P, ∀ n i, Continuous (fun t => Z n i t ω)
  equation : ∀ᵐ ω ∂P, ∀ n (i : I) T, Z n i T ω = x i + B i T ω +
    ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β (δ n)
      (fun j : I => Z n j r.toNNReal ω) i

/-- The actual global Picard construction supplies a whole countable
family of strong cutoff solutions for any positive cutoff sequence. -/
theorem exists_dysonCutoffFamily {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {B : Particles Ω}
    (hB : BrownianFamily P F B) (I : Finset ℤ) (β : ℝ) (x : ℤ → ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ Z : ℕ → Particles Ω, DysonCutoffFamily P F B I β x δ Z := by
  have hex (n : ℕ) := exists_dysonCutoff_strong hB I β (δ n) (hδ n) x
  choose Z hs ha _h2 hp hc _hi he using hex
  exact ⟨Z, ⟨hs, ha, hp, ae_all_iff.mpr hc, ae_all_iff.mpr he⟩⟩

/-- Exit exhaustion is the precise remaining noncollision/nonexplosion
premise in the cutoff gluing construction. Under it, the actual measurable
glue is an unchanged `FiniteDysonSolution`, and is strong for the supplied
noises. Neither a completed filtration nor an already-supplied limit is assumed. -/
theorem DysonCutoffFamily.finiteDysonSolution_of_exit_exhaustion
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : DysonCutoffFamily P F B I β x δ Z)
    (hB : BrownianFamily P F B) (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (R : ℕ → ℝ)
    (hexit : ∀ᵐ ω ∂P, ∀ T : Time, ∃ n,
      (T : WithTop Time) < dysonCutoffExit (δ n) (R n) (fun t (i : I) => Z n i t ω)) :
    StrongFor P B (dysonCutoffGlue Z) ∧
      FiniteDysonSolution P F B β I x (dysonCutoffGlue Z) := by
  classical
  refine ⟨dysonCutoffGlue_strongFor P B Z hZ.strong, ?_⟩
  refine ⟨fun i _ => (dysonCutoffGlue_stronglyAdapted F Z hZ.adapted i).adapted, ?_⟩
  filter_upwards [hZ.continuous, hZ.equation, hexit,
    ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)]
    with ω hc he hex hz
  let X := dysonCutoffGlue Z
  have hlocal (T : Time) : ∃ n,
      (T : WithTop Time) < dysonCutoffExit (δ n) (R n) (fun t (i : I) => Z n i t ω) ∧
      ∀ i, ∀ s ≤ T, X i s ω = Z n i s ω := by
    obtain ⟨n, hn⟩ := hex T
    refine ⟨n, hn, dysonCutoffGlue_eq_of_eventually Z ω n T ?_⟩
    intro k hnk i s hs
    by_cases hi : i ∈ I
    · have hcoh := dysonCutoff_paths_coherent_before_exit β (δ n) (δ k) (R n)
        (hδ n) (hδ k) (hδmono hnk) (fun j : I => x j) (fun t (j : I) => B j t ω)
        (fun t (j : I) => Z n j t ω) (fun t (j : I) => Z k j t ω)
        (continuous_pi fun j => hc n j) (continuous_pi fun j => hc k j)
        (fun t j => he n j t) (fun t j => he k j t) s
        (lt_of_le_of_lt (by exact_mod_cast hs) hn)
      exact (congrFun hcoh ⟨i, hi⟩).symm
    · rw [hZ.padded k i hi, hZ.padded n i hi]
  have hXc (i : ℤ) : Continuous (fun t => X i t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, _hn, heq⟩ := hlocal (t + 1)
    apply (hc n i).continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < t + 1 by simp)] with s hs
    exact heq i s hs.le
  have hX0 (i : ℤ) (hi : i ∈ I) : X i 0 ω = x i := by
    obtain ⟨n, _hn, heq⟩ := hlocal 0
    rw [heq i 0 le_rfl, he n ⟨i, hi⟩ 0]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, hz, add_zero]
  have hne (t : Time) (i j : ℤ) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
      X i t ω ≠ X j t ω := by
    obtain ⟨n, hn, heq⟩ := hlocal t
    have hg := (dysonCutoffExit_controls (δ n) (R n)
      (fun t (i : I) => Z n i t ω) t hn).2 ⟨i, hi⟩ ⟨j, hj⟩
      (fun hh => hij (congrArg Subtype.val hh))
    rw [← heq i t le_rfl, ← heq j t le_rfl] at hg
    intro hh
    rw [hh, sub_self, abs_zero] at hg
    linarith [hδ n]
  have hXo := strictMonoOn_of_continuous_no_collision I (fun i t => X i t ω)
    (fun i _ => hXc i) (by
      intro i hi j hj hij
      change X i 0 ω < X j 0 ω
      rw [hX0 i hi, hX0 j hj]
      exact hx hi hj hij) hne
  refine ⟨fun i _ => hXc i, fun t i j hi hj hij => hXo t hi hj hij, ?_⟩
  intro i hi T
  have hdc := continuous_finiteDrift I (fun t j => X j t ω)
    (fun j _ => hXc j) (fun t j k hj hk hjk => hXo t hj hk hjk) hi
  have hdr : Continuous (fun r : ℝ => finiteDrift I (fun j => X j r.toNNReal ω) i) :=
    hdc.comp continuous_real_toNNReal
  refine ⟨hdr.intervalIntegrable _ _, ?_⟩
  obtain ⟨n, hn, heq⟩ := hlocal T
  have hid : (∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β (δ n)
      (fun j : I => Z n j r.toNNReal ω) ⟨i, hi⟩) =
      ∫ r in (0 : ℝ)..(T : ℝ), β / 2 * finiteDrift I (fun j => X j r.toNNReal ω) i := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have hs : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
      exact hr.2
    have hg := (dysonCutoffExit_controls (δ n) (R n)
      (fun t (i : I) => Z n i t ω) r.toNNReal
      (lt_of_le_of_lt (by exact_mod_cast hs) hn)).2
    simp_rw [← heq _ _ hs]
    exact dysonCutoffDrift_eq_finiteDrift I β (δ n) (hδ n)
      (fun j => X j r.toNNReal ω)
      (fun j hj k hk hjk => by
        simpa only [heq _ _ hs] using
          (hg ⟨j, hj⟩ ⟨k, hk⟩ (fun hh => hjk (congrArg Subtype.val hh))).le) ⟨i, hi⟩
  change X i T ω = x i + B i T ω + β / 2 *
    ∫ r in (0 : ℝ)..(T : ℝ), finiteDrift I (fun j => X j r.toNNReal ω) i
  rw [heq i T le_rfl, he n ⟨i, hi⟩ T, hid, intervalIntegral.integral_const_mul]

/-- The actual cutoff family has nested deterministic exits almost surely
when the localization regions expand. This property is derived from the
same-noise equations and is not part of `DysonCutoffFamily`. -/
theorem DysonCutoffFamily.exit_mono
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : DysonCutoffFamily P F B I β x δ Z)
    (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ) (R : ℕ → ℝ) (hR : Monotone R) :
    ∀ᵐ ω ∂P, Monotone (fun n => dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => Z n i t ω)) := by
  filter_upwards [hZ.continuous, hZ.equation] with ω hc he
  intro n k hnk
  exact dysonCutoffExit_mono β (δ n) (δ k) (R n) (R k)
    (hδ n) (hδ k) (hδmono hnk) (hR hnk) (fun j : I => x j)
    (fun t (j : I) => B j t ω)
    (fun t (j : I) => Z n j t ω) (fun t (j : I) => Z k j t ω)
    (continuous_pi fun j => hc n j) (continuous_pi fun j => hc k j)
    (fun t j => he n j t) (fun t j => he k j t)

/-- Standard maximal-lifetime version of the gluing reduction: proving
that the supremum of the compact-domain exits is infinite is sufficient to
obtain a global noncolliding strong finite Dyson solution. -/
theorem DysonCutoffFamily.finiteDysonSolution_of_exit_sup_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : DysonCutoffFamily P F B I β x δ Z)
    (hB : BrownianFamily P F B) (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (R : ℕ → ℝ)
    (hsup : ∀ᵐ ω ∂P, (⨆ n, dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => Z n i t ω)) = ⊤) :
    StrongFor P B (dysonCutoffGlue Z) ∧
      FiniteDysonSolution P F B β I x (dysonCutoffGlue Z) := by
  apply hZ.finiteDysonSolution_of_exit_exhaustion hB hδ hδmono hx R
  filter_upwards [hsup] with ω hs
  intro T
  by_contra hn
  have hb : ∀ n, dysonCutoffExit (δ n) (R n) (fun t (i : I) => Z n i t ω) ≤
      (T : WithTop Time) := fun n => le_of_not_gt (fun h => hn ⟨n, h⟩)
  have htop : (⊤ : WithTop Time) ≤ (T : WithTop Time) := by
    rw [← hs]
    exact iSup_le hb
  exact not_le_of_gt (WithTop.coe_lt_top T) htop

/-- The compact-domain boundary is closed in a finite configuration space. -/
theorem isClosed_dysonCutoffUnsafe {ι : Type*} [Fintype ι] (δ R : ℝ) :
    IsClosed {z : ι → ℝ | dysonCutoffUnsafe δ R z} := by
  have he : {z : ι → ℝ | dysonCutoffUnsafe δ R z} =
      {z | R ≤ ‖z‖} ∪ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {z | |z i - z j| ≤ δ} := by
    ext z
    simp only [dysonCutoffUnsafe, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact (isClosed_le continuous_const continuous_norm).union
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ =>
        isClosed_le (((continuous_apply i).sub (continuous_apply j)).abs) continuous_const)

/-- A continuous cutoff trajectory attains a finite first exit on the
closed boundary. This is a pathwise statement and asserts no stopping-time
measurability for exceptional discontinuous sample paths. -/
theorem dysonCutoffExit_mem_boundary {ι : Type*} [Fintype ι]
    (δ R : ℝ) (X : Time → ι → ℝ) (hXc : Continuous X) (τ : Time)
    (hτ : dysonCutoffExit δ R X = (τ : WithTop Time)) :
    dysonCutoffUnsafe δ R (X τ) := by
  let A : Set Time := {t | dysonCutoffUnsafe δ R (X t)}
  have hA : A.Nonempty := by
    by_contra hn
    have hempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have ht : dysonCutoffExit δ R X = ⊤ := by
      change sInf ((fun t : Time => (t : WithTop Time)) '' A) = ⊤
      rw [hempty, image_empty, sInf_empty]
    exact WithTop.coe_ne_top (hτ.symm.trans ht)
  have hi : sInf A = τ := WithTop.coe_injective
    ((WithTop.coe_sInf' hA (OrderBot.bddBelow A)).trans hτ)
  have hc : IsClosed A := (isClosed_dysonCutoffUnsafe δ R).preimage hXc
  have hm := hc.csInf_mem hA (OrderBot.bddBelow A)
  rw [hi] at hm
  exact hm

/-- A continuous path starting strictly inside its localization region has
a strictly positive first exit. -/
theorem dysonCutoffExit_pos {ι : Type*} [Fintype ι]
    (δ R : ℝ) (X : Time → ι → ℝ) (hXc : Continuous X)
    (hzero : ¬ dysonCutoffUnsafe δ R (X 0)) :
    (0 : WithTop Time) < dysonCutoffExit δ R X := by
  by_contra h
  have he : dysonCutoffExit δ R X = ((0 : Time) : WithTop Time) :=
    le_antisymm (le_of_not_gt h) bot_le
  exact hzero (dysonCutoffExit_mem_boundary δ R X hXc 0 he)

end
end InfiniteDyson
