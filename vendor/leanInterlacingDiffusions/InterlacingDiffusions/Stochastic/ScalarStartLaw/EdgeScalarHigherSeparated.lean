module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherSpatialBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensitySmallTime
public import InterlacingDiffusions.Analysis.ScalarSeparatedEstimates
import Mathlib.Tactic

/-! Every finite terminal derivative of the actual scalar density has every
polynomial small-time order off the diagonal on compact interior charts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

lemma edgeHigher_contDiffOn_iteratedDeriv {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n f) I := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact (contDiffOn_infty_iff_deriv_of_isOpen hI).mp ih |>.2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

/-- Genuine all-order off-diagonal bounds for actual terminal derivatives.
The only additional analytic regularity is smoothness of the scalar
coefficients; no derivative-envelope or density-decay assumption is supplied. -/
theorem actualLifetimeRegularDensity_terminalDeriv_allOrders_separated_le_pow
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) :
    ∀ n : ℕ,∀ {l v w u ε : ℝ},l<v → v<w → w<u → Icc l u⊆I → 0<ε →
      ∃ C : ℕ → ℝ,(∀ j,0≤C j) ∧
        ∀j (t : ℝ≥0),0<t → t≤1 → ∀x y : I,x.val∈Icc v w → y.val∈Icc v w →
          ε≤|y.val-x.val| → |iteratedDeriv n (p t x.val) y.val|≤C j*(t:ℝ)^j := by
  intro n
  induction n with
  | zero =>
      intro l v w u ε hlv hvw hwu hJ hε
      obtain ⟨M,hM,C,hC,hbnd⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
        F R hNull hc hk hlv hvw.le hwu hJ hε
      refine ⟨C,hC,?_⟩
      intro j t ht ht1 x y hx hy hsep
      simpa only [iteratedDeriv_zero] using ((hbnd t ht ht1 x y hx hy).2.2 hsep j).1
  | succ n ih =>
      intro l v w u ε hlv hvw hwu hJ hε
      let A := (l+v)/2
      let Z := (w+u)/2
      have hlA : l<A := by dsimp [A]; linarith
      have hAv : A<v := by dsimp [A]; linarith
      have hwZ : w<Z := by dsimp [Z]; linarith
      have hZu : Z<u := by dsimp [Z]; linarith
      have hAZ : A<Z := hAv.trans (hvw.trans hwZ)
      have hsub : Icc v w⊆Icc A Z := Icc_subset_Icc hAv.le hwZ.le
      have hlarge : Icc A Z⊆I := (Icc_subset_Icc hlA.le hZu.le).trans hJ
      obtain ⟨C,hC,hDecay⟩ := ih hlA hAZ hZu hJ (half_pos hε)
      obtain ⟨B₀,hB₀,d,hSecond⟩ := actualLifetimeRegularDensity_terminalDeriv_local_invPower_bound
        F R hNull hc hk ha hb hlA hAZ hZu hJ (n+2)
      let X := {x : I // x.val∈Icc v w}
      let f (t : ℝ≥0) (x : X) (z : ℝ) := iteratedDeriv n (p t x.val.val) z
      have hsmooth (t : ℝ≥0) (ht : 0<t) (x : X) : ContDiffOn ℝ ∞ (f t x) I :=
        edgeHigher_contDiffOn_iteratedDeriv R.isOpen
          (actualLifetimeRegularDensity_contDiffOn_terminal_of_smooth F R hNull hc hk ha hb ht x.val) n
      have hCont (t : ℝ≥0) (ht : 0<t) (_ : t≤1) (x : X) : ContinuousOn (f t x) (Icc A Z) :=
        (hsmooth t ht x).continuousOn.mono hlarge
      have hDiff (t : ℝ≥0) (ht : 0<t) (_ : t≤1) (x : X) : DifferentiableOn ℝ (f t x) (Icc A Z) :=
        ((hsmooth t ht x).differentiableOn (by simp)).mono hlarge
      have hLip (t : ℝ≥0) (ht : 0<t) (ht1 : t≤1) (x : X) :
          ∀ y∈Icc A Z,∀ z∈Icc A Z,|deriv (f t x) z-deriv (f t x) y|≤(B₀/(t:ℝ)^d)*|z-y| := by
        intro y hy z hz
        have hD : ContDiffOn ℝ ∞ (deriv (f t x)) I :=
          (contDiffOn_infty_iff_deriv_of_isOpen R.isOpen).mp (hsmooth t ht x) |>.2
        have hd := (convex_Icc A Z).norm_image_sub_le_of_norm_deriv_le
          (fun q hq => (hD.contDiffAt (R.isOpen.mem_nhds (hlarge hq))).differentiableAt (by simp))
          (fun q hq => by
            have he : deriv (deriv (f t x)) q=iteratedDeriv (n+2) (p t x.val.val) q := by
              rw [show n+2=n+1+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ]
            rw [he,Real.norm_eq_abs]
            exact hSecond t ht ht1 x.val ⟨q,hlarge hq⟩ (hsub x.property) hq) hy hz
        simpa only [Real.norm_eq_abs] using hd
      let ρ := min (ε/4) ((Z-w)/2)
      have hρ : 0<ρ := lt_min (by positivity) (half_pos (sub_pos.mpr hwZ))
      have hρε : ρ≤ε/2 := (min_le_left _ _).trans (by linarith)
      have hwρ : w+ρ≤Z := by have hh := min_le_right (ε/4) ((Z-w)/2); change ρ≤(Z-w)/2 at hh; linarith
      obtain ⟨D,hD,hbnd⟩ := Analysis.separated_deriv_le_pow_of_values
        (fun x : X => x.val.val) f hAv.le hwρ hρ hρε hB₀ d C hC hCont hDiff hLip
        (fun j t ht ht1 x z hz hsep => hDecay j t ht ht1 x.val ⟨z,hlarge hz⟩ (hsub x.property) hz hsep)
      refine ⟨D,hD,?_⟩
      intro j t ht ht1 x y hx hy hsep
      have hh := hbnd j t ht ht1 ⟨x,hx⟩ y.val hy (by linarith : 2*(ε/2)≤|y.val-x.val|)
      simpa only [f,iteratedDeriv_succ] using hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
