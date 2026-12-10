module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelOperatorRegularity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! All positive-time norm derivatives of the actual speed-L² semigroup.
The semigroup law propagates the checked first derivative to every order. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Semigroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {T : ℝ → A}
  (hAdd : ∀ {s t : ℝ}, 0 < s → 0 < t → T (s + t) = T s * T t)
  (hDiff : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ T t)

include hAdd hDiff in
private theorem semigroup_iteratedDeriv_properties (n : ℕ) :
    (∀ t > 0, DifferentiableAt ℝ (iteratedDeriv n T) t) ∧
    (∀ s > 0, ∀ t > 0, iteratedDeriv n T (s + t) = T s * iteratedDeriv n T t) ∧
    (∀ s > 0, ∀ t > 0, iteratedDeriv n T (s + t) = iteratedDeriv n T s * T t) := by
  induction n with
  | zero =>
      simpa only [iteratedDeriv_zero] using
        (show (∀ t > 0, DifferentiableAt ℝ T t) ∧
          (∀ s > 0, ∀ t > 0, T (s+t) = T s*T t) ∧
          (∀ s > 0, ∀ t > 0, T (s+t) = T s*T t) from
          ⟨fun _ ht => hDiff ht,fun _ hs _ ht => hAdd hs ht,fun _ hs _ ht => hAdd hs ht⟩)
  | succ n ih =>
      obtain ⟨hn,hnL,hnR⟩ := ih
      have hsL (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
          iteratedDeriv (n + 1) T (s + t) = T s * iteratedDeriv (n + 1) T t := by
        rw [iteratedDeriv_succ]
        have hA : HasDerivAt (fun u : ℝ => s+u) 1 t := (hasDerivAt_id t).const_add s
        have hD := (hn (s+t) (add_pos hs ht)).hasDerivAt.scomp_of_eq t hA rfl
        have hR := (hn t ht).hasDerivAt.const_mul (T s)
        have he : (fun u => iteratedDeriv n T (s+u)) =ᶠ[𝓝 t]
            (fun u => T s * iteratedDeriv n T u) :=
          by
          filter_upwards [Ioi_mem_nhds ht] with u hu
          exact hnL s hs u hu
        simpa only [one_smul] using hD.unique (hR.congr_of_eventuallyEq he)
      have hsR (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
          iteratedDeriv (n + 1) T (s + t) = iteratedDeriv (n + 1) T s * T t := by
        rw [iteratedDeriv_succ]
        have hA : HasDerivAt (fun u : ℝ => u+t) 1 s := (hasDerivAt_id s).add_const t
        have hD := (hn (s+t) (add_pos hs ht)).hasDerivAt.scomp_of_eq s hA rfl
        have hR := (hn s hs).hasDerivAt.mul_const (T t)
        have he : (fun u => iteratedDeriv n T (u+t)) =ᶠ[𝓝 s]
            (fun u => iteratedDeriv n T u * T t) :=
          by
          filter_upwards [Ioi_mem_nhds hs] with u hu
          exact hnR u hu t ht
        simpa only [one_smul] using hD.unique (hR.congr_of_eventuallyEq he)
      refine ⟨?_,fun s hs t ht => hsL s t hs ht,fun s hs t ht => hsR s t hs ht⟩
      intro t ht
      let u := t/2
      have hu : 0 < u := half_pos ht
      have hut : u < t := half_lt_self ht
      have hSd : DifferentiableAt ℝ (fun r => T (r-u)) t :=
        (hDiff (sub_pos.mpr hut)).comp t ((hasDerivAt_id t).sub_const u).differentiableAt
      apply (hSd.mul_const (iteratedDeriv (n+1) T u)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hut] with r hr
      exact (congrArg (iteratedDeriv (n+1) T) (sub_add_cancel r u).symm).trans
        (hsL (r-u) u (sub_pos.mpr hr) hu)

include hAdd hDiff in
private theorem semigroup_iteratedDeriv_split (m n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    iteratedDeriv (m + n) T (s+t) = iteratedDeriv m T s * iteratedDeriv n T t := by
  induction m generalizing s with
  | zero =>
      simpa only [Nat.zero_add,iteratedDeriv_zero] using
        (semigroup_iteratedDeriv_properties hAdd hDiff n).2.1 s hs t ht
  | succ m ih =>
      rw [show m+1+n = m+n+1 by omega, iteratedDeriv_succ, iteratedDeriv_succ (n := m)]
      have hA : HasDerivAt (fun u : ℝ => u+t) 1 s := (hasDerivAt_id s).add_const t
      have hD := ((semigroup_iteratedDeriv_properties hAdd hDiff (m+n)).1 _
        (add_pos hs ht)).hasDerivAt.scomp_of_eq s hA rfl
      have hR := ((semigroup_iteratedDeriv_properties hAdd hDiff m).1 s hs).hasDerivAt.mul_const
        (iteratedDeriv n T t)
      have he : (fun u => iteratedDeriv (m+n) T (u+t)) =ᶠ[𝓝 s]
          (fun u => iteratedDeriv m T u * iteratedDeriv n T t) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        -- The induction hypothesis is pointwise in the positive summands.
        exact ih (s := u) hu
      simpa only [one_smul] using hD.unique (hR.congr_of_eventuallyEq he)

include hAdd hDiff in
private theorem semigroup_iteratedDeriv_eq_pow (n : ℕ) (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n T ((n : ℝ) * s) = deriv T s ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hzero : n = 0
      · subst n
        simp
      · have hn' : 0 < n := Nat.pos_of_ne_zero hzero
        have hns : 0 < (n : ℝ) * s := mul_pos (by exact_mod_cast hn') hs
        rw [Nat.cast_succ,add_mul,one_mul,
          semigroup_iteratedDeriv_split hAdd hDiff n 1 hns hs,iteratedDeriv_one,pow_succ,
          ih hn']

end Semigroup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "T" => (fun t : ℝ => actualLifetimeL2Operator F R hnull hanchor hscale (Real.toNNReal t))

/-- At all positive times the actual killed scalar operators admit
ordinary norm derivatives of every order. -/
theorem actualLifetimeL2Operator_iteratedDeriv_differentiableAt
    (n : ℕ) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (iteratedDeriv n T) t :=
  (semigroup_iteratedDeriv_properties
    (fun hs ht => actualLifetimeL2Operator_real_add F R hnull hanchor hscale hs.le ht.le)
    (fun ht => (actualLifetimeL2Operator_hasDerivAt F R hnull hanchor hscale ht).differentiableAt) n).1 t ht

/-- Splitting time splits any specified orders of the actual norm
derivative; neither time is required to approach zero. -/
theorem actualLifetimeL2Operator_iteratedDeriv_add
    (m n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    iteratedDeriv (m+n) T (s+t) = iteratedDeriv m T s * iteratedDeriv n T t :=
  semigroup_iteratedDeriv_split
    (fun hs ht => actualLifetimeL2Operator_real_add F R hnull hanchor hscale hs.le ht.le)
    (fun ht => (actualLifetimeL2Operator_hasDerivAt F R hnull hanchor hscale ht).differentiableAt)
    m n hs ht

/-- The explicit inverse-time envelope at every positive derivative order. -/
theorem actualLifetimeL2Operator_iteratedDeriv_norm_le
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv n T t‖ ≤ ((n : ℝ) / t) ^ n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let s := t/(n : ℝ)
  have hs : 0 < s := div_pos ht hnR
  have he : (n : ℝ)*s = t := by dsimp [s]; field_simp
  have hPow : iteratedDeriv n T ((n : ℝ) * s) = deriv T s ^ n :=
    semigroup_iteratedDeriv_eq_pow
    (fun hs ht => actualLifetimeL2Operator_real_add F R hnull hanchor hscale hs.le ht.le)
    (fun ht => (actualLifetimeL2Operator_hasDerivAt F R hnull hanchor hscale ht).differentiableAt)
    n hn hs
  have hP : iteratedDeriv n T t = deriv T s ^ n := by simpa only [he] using hPow
  rw [hP]
  have hOne : 1/s = (n : ℝ)/t := by dsimp [s]; field_simp
  exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _)
    (hOne ▸ actualLifetimeL2Operator_deriv_norm_le_one_div F R hnull hanchor hscale hs) _)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
