module

public import InfiniteDyson.DysonLogBarrier
public import InfiniteDyson.TheoremBAssembly

/-! Actual finite strong Dyson existence for β≥1. Globally Lipschitz cutoff
solutions are constructed by the pinned Picard theorem on the actual Brownian
natural filtration. The proved radial/log exit estimates force exhaustion,
and the checked adapted glue solves the unchanged finite equation (1.1).
This discharges the finite AGZ [2] input used in Assiotis–Li §8.3. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Expanding finite configuration radii. -/
def finiteExistenceRadius (b : ℝ) (n : ℕ) : ℝ := max 1 b + (n : ℝ) + 1

/-- Exponents chosen to dominate the explicit collision-bound numerator. -/
def finiteExistenceExponent (N : ℕ) (κ b : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) +
    |(1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ| + 1) + |Real.log κ| + 1

/-- Positive decreasing reciprocal cutoffs, with quantitative log decay. -/
def finiteExistenceCutoff (N : ℕ) (κ b : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-finiteExistenceExponent N κ b n)

/-- Elementary positivity, containment and monotonicity of the radii. -/
theorem finiteExistenceRadius_properties (b : ℝ) :
    (∀ n, 1 ≤ finiteExistenceRadius b n ∧ b ≤ finiteExistenceRadius b n) ∧
    Monotone (finiteExistenceRadius b) ∧ Tendsto (finiteExistenceRadius b) atTop atTop := by
  refine ⟨fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [finiteExistenceRadius]
    linarith [le_max_left (1 : ℝ) b, Nat.cast_nonneg (α := ℝ) n]
  · dsimp [finiteExistenceRadius]
    linarith [le_max_right (1 : ℝ) b, Nat.cast_nonneg (α := ℝ) n]
  · intro n k hnk
    dsimp [finiteExistenceRadius]
    have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
    linarith
  · apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    dsimp [finiteExistenceRadius]
    linarith [le_max_left (1 : ℝ) b]


/-- The chosen exponent is positive and monotone. -/
theorem finiteExistenceExponent_properties (N : ℕ) (κ b : ℝ) :
    (∀ n, 0 < finiteExistenceExponent N κ b n) ∧ Monotone (finiteExistenceExponent N κ b) := by
  have hR := finiteExistenceRadius_properties b
  have hbase (n : ℕ) : 0 ≤ (N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) :=
    mul_nonneg (sq_nonneg _) (by linarith [(hR.1 n).1])
  constructor
  · intro n
    have hb := hbase n
    dsimp [finiteExistenceExponent]
    positivity
  · intro n k hnk
    have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
    have hr := hR.2.1 hnk
    have hb : (N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) ≤
        (N : ℝ) ^ 2 * (2 * finiteExistenceRadius b k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num)) (sq_nonneg _)
    have hbn := hbase n
    dsimp [finiteExistenceExponent]
    gcongr

/-- All reciprocal-cutoff properties needed by gluing and the collision
estimate hold without a subsequence choice. -/
theorem finiteExistenceCutoff_properties (N : ℕ) (κ b : ℝ) (hκ : 0 < κ) :
    (∀ n, 0 < finiteExistenceCutoff N κ b n ∧
      finiteExistenceCutoff N κ b n < 1 ∧ finiteExistenceCutoff N κ b n ≤ κ) ∧
    Antitone (finiteExistenceCutoff N κ b) := by
  have hA := finiteExistenceExponent_properties N κ b
  constructor
  · intro n
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hA.1 n)), ?_⟩
    have hR := (finiteExistenceRadius_properties b).1 n
    have hRpos : 0 ≤ finiteExistenceRadius b n := by linarith [hR.1]
    have hbase : 0 ≤ ((n : ℝ) + 1) * ((N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) +
        |(1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ| + 1) := by positivity
    have hneg : -finiteExistenceExponent N κ b n ≤ Real.log κ := by
      dsimp [finiteExistenceExponent]
      linarith [neg_abs_le (Real.log κ)]
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log hκ)
  · intro n k hnk
    exact Real.exp_le_exp.mpr (neg_le_neg (hA.2 hnk))

/-- The collision numerator divided by the chosen negative log is at most
`1/(n+1)`, directly from the exponent construction. -/
theorem finiteExistence_collision_rate (N : ℕ) (κ b : ℝ) (n : ℕ) :
    ((N : ℝ) ^ 2 * Real.log (2 * finiteExistenceRadius b n) -
      (1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ) /
      (-Real.log (finiteExistenceCutoff N κ b n)) ≤ 1 / ((n : ℝ) + 1) := by
  have hR := (finiteExistenceRadius_properties b).1 n
  have hA := (finiteExistenceExponent_properties N κ b).1 n
  rw [finiteExistenceCutoff, Real.log_exp, neg_neg]
  apply (div_le_div_iff₀ hA (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 * finiteExistenceRadius b n by linarith)
  have hb : (N : ℝ) ^ 2 * Real.log (2 * finiteExistenceRadius b n) ≤
      (N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hc := neg_le_abs ((1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ)
  have hm := mul_le_mul_of_nonneg_right (by linarith [hb, hc] :
      (N : ℝ) ^ 2 * Real.log (2 * finiteExistenceRadius b n) -
        (1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ ≤
      (N : ℝ) ^ 2 * (2 * finiteExistenceRadius b n) +
        |(1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ|) (by positivity : 0 ≤ (n : ℝ) + 1)
  dsimp [finiteExistenceExponent]
  nlinarith [abs_nonneg (Real.log κ)]

/-- Finite relabelling preserves the configuration sup norm. -/
theorem norm_comp_finite_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (z : κ → ℝ) : ‖fun i => z (e i)‖ = ‖z‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (e i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    simpa only [Equiv.apply_symm_apply] using norm_le_pi_norm (fun i => z (e i)) (e.symm k)

/-- Compact-domain boundary membership is invariant under finite relabelling. -/
theorem dysonCutoffUnsafe_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (δ R : ℝ) (z : κ → ℝ) :
    dysonCutoffUnsafe δ R (fun i => z (e i)) ↔ dysonCutoffUnsafe δ R z := by
  unfold dysonCutoffUnsafe
  rw [norm_comp_finite_equiv]
  constructor
  · rintro (hr | ⟨i, j, hij, hg⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨e i, e j, fun he => hij (e.injective he), hg⟩
  · rintro (hr | ⟨i, j, hij, hg⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨e.symm i, e.symm j, fun he => hij (e.symm.injective he), by simpa only [Equiv.apply_symm_apply] using hg⟩

/-- Pad a finite Picard state by the deterministic inactive coordinates. -/
def finiteCutoffPad {Ω : Type*} (I : Finset ℤ) (x : ℤ → ℝ)
    (Z : Time → Ω → Fin I.card → ℝ) : Particles Ω := by
  classical
  exact fun i t ω => if hi : i ∈ I then Z t ω (I.equivFin ⟨i, hi⟩) else x i

theorem finiteCutoffPad_active {Ω : Type*} (I : Finset ℤ) (x : ℤ → ℝ)
    (Z : Time → Ω → Fin I.card → ℝ) (i : I) (t : Time) (ω : Ω) :
    finiteCutoffPad I x Z i t ω = Z t ω (I.equivFin i) := by
  classical
  simp only [finiteCutoffPad, dite_eq_left i.property]

/-- The padded active state has exactly the finite-vector first exit. -/
theorem finiteCutoffPad_exit {Ω : Type*} (I : Finset ℤ) (x : ℤ → ℝ)
    (Z : Time → Ω → Fin I.card → ℝ) (δ R : ℝ) (ω : Ω) :
    dysonCutoffExit δ R (fun t (i : I) => finiteCutoffPad I x Z i t ω) =
      dysonCutoffExit δ R (fun t => Z t ω) := by
  have hs : {t : Time | dysonCutoffUnsafe δ R (fun i : I => finiteCutoffPad I x Z i t ω)} =
      {t : Time | dysonCutoffUnsafe δ R (Z t ω)} := by
    ext t
    change dysonCutoffUnsafe δ R (fun i : I => finiteCutoffPad I x Z i t ω) ↔
      dysonCutoffUnsafe δ R (Z t ω)
    simp_rw [finiteCutoffPad_active]
    exact dysonCutoffUnsafe_equiv I.equivFin δ R (Z t ω)
  unfold dysonCutoffExit
  rw [hs]

/-- Retain the actual vector Picard moment outputs while constructing a
strong padded cutoff family on the Brownian natural filtration. -/
theorem exists_moment_controlled_cutoff_family
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β : ℝ) (x : ℤ → ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ Z : ℕ → Time → Ω → Fin I.card → ℝ,
      DysonCutoffFamily P F B I β x δ (fun n => finiteCutoffPad I x (Z n)) ∧
      (∀ n, StronglyAdapted F (Z n)) ∧
      (∀ n, ∀ᵐ ω ∂P, Continuous (fun t => Z n t ω)) ∧
      (∀ n t, MemLp (Z n t) 2 P) ∧
      (∀ n T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Z n t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ T i, Z n T ω i = x (I.equivFin.symm i) + B (I.equivFin.symm i) T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β (δ n) (Z n r.toNNReal ω) i) := by
  classical
  let e := I.equivFin
  let G := hB.jointNaturalFiltration
  have hBG := hB.on_jointNaturalFiltration
  have hex (n : ℕ) := exists_dysonCutoff_fin I.card β (δ n) (hδ n)
    (fun k => B (e.symm k)) (fun k => (hB.1 (e.symm k)).1) G
    (fun k => hBG.stronglyAdapted (e.symm k)) (fun k => hBG.increment_indep_past (e.symm k))
    (fun k => x (e.symm k))
  choose Z hZa hZc hZ2 hcap _hZi hZe using hex
  have hZaF (n : ℕ) : StronglyAdapted F (Z n) := fun t =>
    (hZa n t).mono (hB.jointNaturalFiltration_le t)
  refine ⟨Z, ?_, hZaF, hZc, hZ2, hcap, hZe⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n i t
    by_cases hi : i ∈ I
    · have hm := (continuous_apply (e ⟨i, hi⟩)).comp_stronglyMeasurable (hZa n t)
      have hh := hm.measurable.mono (hB.jointNaturalFiltration_le_augmentedBrownianPast t) le_rfl
      have heq : finiteCutoffPad I x (Z n) i t = (fun ω => Z n t ω (e ⟨i, hi⟩)) :=
        funext fun ω => finiteCutoffPad_active I x (Z n) ⟨i, hi⟩ t ω
      rw [heq]
      exact hh
    · have heq : finiteCutoffPad I x (Z n) i t = (fun _ => x i) := by
        funext ω
        simp only [finiteCutoffPad, dite_eq_right hi]
      rw [heq]
      exact (measurable_const : @Measurable Ω ℝ (augmentedBrownianPast P B t) _ (fun _ => x i))
  · intro n i t
    by_cases hi : i ∈ I
    · have heq : finiteCutoffPad I x (Z n) i t = (fun ω => Z n t ω (e ⟨i, hi⟩)) :=
        funext fun ω => finiteCutoffPad_active I x (Z n) ⟨i, hi⟩ t ω
      rw [heq]
      exact (continuous_apply (e ⟨i, hi⟩)).comp_stronglyMeasurable (hZaF n t)
    · have heq : finiteCutoffPad I x (Z n) i t = (fun _ => x i) := by
        funext ω
        simp only [finiteCutoffPad, dite_eq_right hi]
      rw [heq]
      exact (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => x i))
  · intro n i hi t ω
    simp only [finiteCutoffPad, dite_eq_right hi]
  · filter_upwards [ae_all_iff.mpr hZc] with ω hc
    intro n i
    by_cases hi : i ∈ I
    · simpa only [finiteCutoffPad, dite_eq_left hi, Function.comp_def] using
        (continuous_apply (e ⟨i, hi⟩)).comp (hc n)
    · simpa only [finiteCutoffPad, dite_eq_right hi] using (continuous_const : Continuous (fun _ : Time => x i))
  · filter_upwards [ae_all_iff.mpr hZe] with ω he
    intro n i T
    simp only [finiteCutoffPad_active]
    simp_rw [dysonCutoffDrift_equiv]
    have hh := he n T (e i)
    simp only [e, Equiv.symm_apply_apply] at hh
    convert! hh using 1

/-- A finite injective configuration has a strictly positive uniform pair
separation; the pinned minimum-gap sensor also handles rows of size zero or one. -/
theorem exists_finite_pair_separation (N : ℕ) (x : Fin N → ℝ) (hx : Function.Injective x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i j, i ≠ j → κ ≤ |x i - x j| := by
  let κ := LaguerreGeneral.Internal.jacobiGapSensor N 0 x
  have hκ : 0 < κ := (LaguerreGeneral.Internal.jacobiGapSensor_pos_iff N 0 x).mpr
    (fun i j hij => abs_pos.mpr (sub_ne_zero.mpr (fun he => hij (hx he))))
  refine ⟨κ, hκ, fun i j hij => ?_⟩
  have hh := Finset.inf'_le (s := Finset.univ) (f := fun p : Option (Fin N × Fin N) =>
    match p with
    | none => (1 : ℝ)
    | some (i,j) => if i = j then 1 else |x i - x j| - 0)
    (Finset.mem_univ (some (i, j)))
  simp only [ite_eq_right hij, sub_zero] at hh
  convert! hh using 1
  simp only [κ, LaguerreGeneral.Internal.jacobiGapSensor, sub_zero]
  rfl

/-- Global strong existence for the unchanged finite Dyson equation with
any finite active labels and an ordered deterministic initial configuration.
No collision, explosion, moment, stopping, or complete-filtration premise is
left: the proved radial/logarithmic bounds force the cutoff exits to exhaust. -/
theorem exists_finite_strong_dyson
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β : ℝ) (hβ : 1 ≤ β) (x : ℤ → ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) :
    ∃ X : Particles Ω, FiniteDysonSolution P F B β I x X ∧ StrongFor P B X := by
  classical
  let e := I.equivFin
  let x₀ := fun k : Fin I.card => x (e.symm k)
  have hx₀ : Function.Injective x₀ := by
    intro i j he
    apply e.symm.injective
    apply Subtype.ext
    exact hx.injOn (e.symm i).property (e.symm j).property he
  obtain ⟨κ, hκ, hgap⟩ := exists_finite_pair_separation I.card x₀ hx₀
  let δ := finiteExistenceCutoff I.card κ ‖x₀‖
  let R := finiteExistenceRadius ‖x₀‖
  have hδ := finiteExistenceCutoff_properties I.card κ ‖x₀‖ hκ
  have hR := finiteExistenceRadius_properties ‖x₀‖
  obtain ⟨Z, hFam, hZa, hZc, hZ2, hcap, hZe⟩ :=
    exists_moment_controlled_cutoff_family hB I β x δ (fun n => (hδ.1 n).1)
  have hprob (k : ℕ) : Tendsto (fun n => P.real {ω | dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => finiteCutoffPad I x (Z n) i t ω) ≤ ((k : Time) : WithTop Time)}) atTop (𝓝 0) := by
    simp only [finiteCutoffPad_exit]
    let A := dysonRadius x₀ + ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (k : ℝ)
    have hb (n : ℕ) : P.real {ω | dysonCutoffExit (δ n) (R n) (fun t => Z n t ω) ≤
        ((k : Time) : WithTop Time)} ≤ A / (R n) ^ 2 + 1 / ((n : ℝ) + 1) := by
      have hh := dysonCutoff_exit_probability_bound hB I β (δ n) (R n) κ hβ (hδ.1 n).1
        (hδ.1 n).2.1 (hR.1 n).1 hκ (hδ.1 n).2.2 (Z n) (hZa n) (hZc n)
        (hZ2 n) (hcap n) x₀ ⟨(hR.1 n).2, hgap⟩ (hZe n) (k : Time)
      have hrate := finiteExistence_collision_rate I.card κ ‖x₀‖ n
      apply hh.trans
      convert! add_le_add (le_refl (A / (R n) ^ 2)) hrate using 1
    apply squeeze_zero (fun _ => measureReal_nonneg) hb
    have hrad : Tendsto (fun n => A / (R n) ^ 2) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hR.2.2)
    simpa only [zero_add] using hrad.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hStrong, hSol⟩ := hFam.finiteDysonSolution_of_exit_probability hB
    (fun n => (hδ.1 n).1) hδ.2 hx R hprob
  exact ⟨dysonCutoffGlue (fun n => finiteCutoffPad I x (Z n)), hSol, hStrong⟩

universe u

/-- The exact finite strong existence input of the Theorem B
assembly is a checked theorem, discharged by actual Picard construction,
radial/log exit estimates and original-filtration strong gluing. -/
theorem finiteStrongDysonExistenceInput : FiniteStrongDysonExistenceInput.{u} := by
  intro Ω m P hP F B β a hβ hB
  exact exists_finite_strong_dyson hB a.labels β hβ a.positions
    (by simpa only [FiniteRow.labels, Finset.coe_Icc] using a.ordered)

/-- The Theorem B with the remaining regular infinite-system
and gap-approximation inputs explicit. -/
theorem theoremB_of_regular_gap_limit_and_tsai_uniqueness
    (hGap : RegularGapLimitInput.{u}) (hTsai : TsaiRegularDysonUniquenessInput.{u}) : TheoremB.{u} :=
  theoremB_of_finite_strong_existence_gap_limit_and_tsai_uniqueness finiteStrongDysonExistenceInput hGap hTsai

end
end InfiniteDyson
