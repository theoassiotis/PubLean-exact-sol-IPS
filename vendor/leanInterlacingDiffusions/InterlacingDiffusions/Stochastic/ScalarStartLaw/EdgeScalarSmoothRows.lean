module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarTimeDerivatives
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! Arbitrary spatial regularity of each actual scalar density row.
The positive-time operator derivatives provide a sequence of classical
one-dimensional elliptic equations, which can be bootstrapped together. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ContDiff InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem contDiffOn_of_scalarGenerator_chain
    {I : Set ℝ} (hI : IsOpen I) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (ha₀ : ∀ z ∈ I, a z ≠ 0)
    (u : ℕ → ℝ → ℝ) (hC : ∀ j, ContDiffOn ℝ 2 (u j) I)
    (hJ : ∀ j, EqOn (scalarDiffusionGenerator a b (u j)) (u (j+1)) I) :
    ∀ j, ContDiffOn ℝ ∞ (u j) I := by
  have hSteps (n : ℕ) : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (u j) I := by
    induction n with
    | zero =>
        intro j
        exact (hC j).of_le (by norm_num)
    | succ n ih =>
        intro j
        have hn : ContDiffOn ℝ (n+1 : ℕ) (u j) I := ih j
        have hnn : ContDiffOn ℝ n (deriv (u j)) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
            (show ContDiffOn ℝ ((n : ℕ∞ω)+1) (u j) I from by exact_mod_cast hn) |>.2.2
        have hSecond : ContDiffOn ℝ n (deriv (deriv (u j))) I := by
          have hr : ContDiffOn ℝ n (fun z => (u (j+1) z - b z * deriv (u j) z) / a z) I :=
            (((ih (j+1)).of_le (by exact_mod_cast (Nat.le_succ n))).sub
              ((hb.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).mul hnn)).div
              (ha.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) ha₀
          apply hr.congr
          intro z hz
          apply (eq_div_iff (ha₀ z hz)).mpr
          have he := hJ j hz
          change a z * deriv (deriv (u j)) z + b z * deriv (u j) z = u (j+1) z at he
          linear_combination he
        have hPrev := (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
          (show ContDiffOn ℝ (1 + 1) (u j) I from hC j)
        have hNext : ContDiffOn ℝ ((n : ℕ∞ω)+1) (deriv (u j)) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
            ⟨hPrev.2.2.differentiableOn one_ne_zero, by simp, hSecond⟩
        have hAll : ContDiffOn ℝ (((n : ℕ∞ω)+1)+1) (u j) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr ⟨hPrev.1,by simp,hNext⟩
        exact_mod_cast hAll
  intro j
  apply contDiffOn_infty.mpr
  intro n
  exact (hSteps n j).of_le (by exact_mod_cast (Nat.le_succ n))

theorem contDiffOn_speedDensity_of_smooth
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {anchor scale : ℝ} (hanchor : anchor ∈ I) (hscale : 0 < scale) :
    ContDiffOn ℝ ∞ (scalarSpeedDensity a b anchor scale) I := by
  let m := scalarSpeedDensity a b anchor scale
  have hc : ContDiffOn ℝ ∞ (fun z => -((deriv a z-b z)/a z)) I := by
    have hd : ContDiffOn ℝ ∞ (deriv a) I :=
      (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mp
        (show ContDiffOn ℝ (∞ + 1) a I from ha) |>.2.2
    exact ((hd.sub hb).div ha (fun z hz => (R.positive z hz).ne')).neg
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
      exact contDiffOn_zero.mpr (R.speedDensity_continuousOn hanchor hscale)
  | succ n ih =>
      have hd : DifferentiableOn ℝ m I := fun z hz =>
        (R.hasDerivAt_speedDensity hanchor hz hscale).differentiableAt.differentiableWithinAt
      have hm' : ContDiffOn ℝ n (deriv m) I := by
        apply ((hc.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).mul ih).congr
        intro z hz
        exact (R.hasDerivAt_speedDensity hanchor hz hscale).deriv
      have he : ContDiffOn ℝ ((n : ℕ∞ω)+1) m I :=
        (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mpr ⟨hd, by simp,hm'⟩
      exact_mod_cast he

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "ν" => scalarSpeedMeasure a b I anchor scale
local notation "H" => Lp ℂ 2 ν
local notation "T" => (fun t : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN)
  hanchor hscale (Real.toNNReal t))
local notation "A" => actualKernelL2Action F R hNull hanchor hscale
local notation "q" => actualKernelL2Riesz F R hNull hanchor hscale
local notation "p" => actualLifetimeRegularDensity F R hNull hanchor hscale
local notation "m" => scalarSpeedDensity a b anchor scale

theorem actualKernelL2Action_deriv_iterated_operator
    {s : ℝ≥0} (hs : 0 < s) {v : ℝ} (hv : 0 < v) (j : ℕ) (x : ℝ) (g : H) :
    deriv (fun r => A r x (iteratedDeriv j T v g)) (s : ℝ) =
      A (s : ℝ) x (iteratedDeriv (j+1) T v g) := by
  let r := s/2
  have hr : 0 < r := div_pos hs (by norm_num)
  have hrs : (r : ℝ) < (s : ℝ) := by
    dsimp [r]
    linarith only [NNReal.coe_pos.mpr hs]
  have hSub : 0 < (s : ℝ)-(r : ℝ) := sub_pos.mpr hrs
  have hJ : deriv T ((s : ℝ)-(r : ℝ)) * iteratedDeriv j T v =
      T ((s : ℝ)-(r : ℝ)) * iteratedDeriv (j+1) T v := by
    have hA := actualLifetimeL2Operator_iteratedDeriv_add F R (fun N _ hN => hNull N hN)
      hanchor hscale 1 j hSub hv
    have hB := actualLifetimeL2Operator_iteratedDeriv_add F R (fun N _ hN => hNull N hN)
      hanchor hscale 0 (j+1) hSub hv
    rw [Nat.one_add, iteratedDeriv_one] at hA
    rw [Nat.zero_add, iteratedDeriv_zero] at hB
    exact hA.symm.trans hB
  rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hanchor hscale hr hrs,
    actualKernelL2Action_eq_fixed_anchor F R hNull hanchor hscale hr hrs.le]
  change A r x ((deriv T ((s : ℝ)-(r : ℝ)) * iteratedDeriv j T v) g) =
    A r x ((T ((s : ℝ)-(r : ℝ)) * iteratedDeriv (j+1) T v) g)
  rw [hJ]

/-- At arbitrary positive time a genuine speed-L² evaluation applied to
its remaining positive-time semigroup is spatially smooth when the scalar
coefficients are smooth. -/
theorem actualKernelL2Action_contDiffOn_of_smooth_coefficients
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {s : ℝ≥0} (hs : 0 < s) {v : ℝ} (hv : 0 < v) (g : H) :
    ContDiffOn ℝ ∞ (fun x => (A s x (T v g)).re) I := by
  let u (j : ℕ) (x : ℝ) := (A s x (iteratedDeriv j T v g)).re
  have hC (j : ℕ) := actualKernelL2Action_backward F R hNull hanchor hscale
    (iteratedDeriv j T v g) (NNReal.coe_pos.mpr hs)
  have hJ (j : ℕ) : EqOn (scalarDiffusionGenerator a b (u j)) (u (j+1)) I := by
    intro x hx
    exact ((hC j).2 hx).trans (congrArg Complex.re
      (actualKernelL2Action_deriv_iterated_operator F R hNull hanchor hscale hs hv j x g))
  simpa only [u,iteratedDeriv_zero] using
    contDiffOn_of_scalarGenerator_chain R.isOpen ha hb (fun z hz => (R.positive z hz).ne')
      u (fun j => (hC j).1) hJ 0

/-- Fixed-time source-coordinate rows of the actual canonical density
are smooth for smooth scalar coefficients, at every interior terminal point. -/
theorem actualLifetimeRegularDensity_contDiffOn_start_of_smooth
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {t : ℝ≥0} (ht : 0 < t) (y : I) : ContDiffOn ℝ ∞ (fun x => p t x y.val) I := by
  let s := t/4
  have hs : 0 < s := div_pos ht (by norm_num)
  have hst : 2*(s : ℝ) < (t : ℝ) := by
    dsimp [s]
    linarith only [NNReal.coe_pos.mpr ht]
  have he := actualKernelL2Action_contDiffOn_of_smooth_coefficients F R hNull hanchor hscale ha hb
    hs (sub_pos.mpr hst) (q s y)
  apply (contDiffOn_const.mul he).congr
  intro x hx
  change p t x y.val = m y.val * (A s x (T ((t : ℝ)-2*(s : ℝ)) (q s y))).re
  rw [actualKernelL2Action, dite_eq_left hx, Real.toNNReal_coe]
  simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using
    actualLifetimeRegularDensityReal_eq_anchor F R hNull hanchor hscale hs hst.le ⟨x,hx⟩ y

/-- The terminal-coordinate row is smooth as well, by pointwise speed
symmetry and the genuine smooth speed density. -/
theorem actualLifetimeRegularDensity_contDiffOn_terminal_of_smooth
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    {t : ℝ≥0} (ht : 0 < t) (x : I) : ContDiffOn ℝ ∞ (p t x.val) I := by
  have hm := contDiffOn_speedDensity_of_smooth R ha hb hanchor hscale
  have hS := actualLifetimeRegularDensity_contDiffOn_start_of_smooth F R hNull
    hanchor hscale ha hb ht x
  apply ((hm.mul hS).div contDiffOn_const
    (fun _ _ => (R.speedDensity_pos hscale x.prop).ne')).congr
  intro y hy
  apply (eq_div_iff (R.speedDensity_pos hscale x.prop).ne').mpr
  have he := (actualLifetimeRegularDensity_properties F R hNull hanchor hscale ht).2.2.2 x ⟨y,hy⟩
  linear_combination he

end InterlacingDiffusions.Stochastic.ScalarStartLaw
