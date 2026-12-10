module

public import InterlacingDiffusions.Analysis.ScalarGeneratorWeakVector
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarSmoothRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityLocalBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The Riesz rows of the actual scalar law have strong spatial derivatives.
Their split-time inner product gives joint smoothness of the density. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ProbabilityTheory Topology ContDiff InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hanchor hscale
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "A" => actualKernelL2Action F R hNull hanchor hscale
local notation "q" => actualKernelL2Riesz F R hNull hanchor hscale
local notation "p" => actualLifetimeRegularDensity F R hNull hanchor hscale
local notation "m" => scalarSpeedDensity a b anchor scale

/-- The real-start version of the actual Hilbert-space row. Its value
outside the open interval is irrelevant for interior derivatives. -/
theorem actualLifetimeRieszRow_contDiffOn_of_smooth
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) {t : ℝ≥0} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (actualLifetimeRieszRow F R hNull hanchor hscale t) I := by
  let hReal : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  letI : InnerProductSpace ℝ H := hReal
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  let U (j : ℕ) (x : ℝ) : H :=
    (iteratedDeriv j T (s : ℝ)).adjoint (actualLifetimeRieszRow F R hNull hanchor hscale s x)
  have hUs (j : ℕ) : ContinuousOn (U j) I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hC := (actualKernelL2Riesz_const_time_continuous F R hNull hanchor hscale s hs)
    have he := ((iteratedDeriv j T (s : ℝ)).adjoint.continuous.comp hC)
    apply he.congr
    intro x
    change (iteratedDeriv j T (s : ℝ)).adjoint (q s x) =
      (iteratedDeriv j T (s : ℝ)).adjoint
        (actualLifetimeRieszRow F R hNull hanchor hscale s x)
    rw [actualLifetimeRieszRow_apply_inside]
  have hP (L : H →L[ℝ] ℝ) (j : ℕ) :
      EqOn (fun x => L (U j x))
        (fun x => (A s x (iteratedDeriv j T (s : ℝ)
          ((InnerProductSpace.toDual ℝ H).symm L))).re) I := by
    let g := (InnerProductSpace.toDual ℝ H).symm L
    intro x hx
    change L (U j x) = (A s x (iteratedDeriv j T (s : ℝ) g)).re
    have hL (w : H) : L w = (inner ℂ w g).re := by
      have he := @InnerProductSpace.toDual_symm_apply ℝ H _ _ hReal _ w L
      change (inner ℂ g w).re = L w at he
      exact he.symm.trans (inner_re_symm (𝕜 := ℂ) g w)
    rw [hL]
    dsimp only [U]
    rw [actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale s ⟨x,hx⟩,
      ContinuousLinearMap.adjoint_inner_left, actualKernelL2Action,
      dite_eq_left hx,Real.toNNReal_coe,actualKernelL2Riesz_inner F R hNull hanchor hscale _ hs]
  have hReg (j : ℕ) : ContDiffOn ℝ 2 (U j) I ∧
      EqOn (fun z => a z • deriv (deriv (U j)) z + b z • deriv (U j) z) (U (j+1)) I := by
    apply contDiffOn_two_of_weak_scalarGenerator R hanchor (U j) (U (j+1)) (hUs (j+1))
    intro L
    let g := (InnerProductSpace.toDual ℝ H).symm L
    let v (j : ℕ) (x : ℝ) := (A s x (iteratedDeriv j T (s : ℝ) g)).re
    have he (j : ℕ) : EqOn (fun x => L (U j x)) (v j) I := hP L j
    have hp := actualKernelL2Action_backward F R hNull hanchor hscale
      (iteratedDeriv j T (s : ℝ) g) (NNReal.coe_pos.mpr hs)
    refine ⟨hp.1.congr (he j),?_⟩
    intro x hx
    have h₁ (y : ℝ) (hy : y ∈ I) : deriv (fun z => L (U j z)) y = deriv (v j) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [R.isOpen.mem_nhds hy] with z hz
      exact he j hz
    have h₂ : deriv (deriv (fun z => L (U j z))) x = deriv (deriv (v j)) x := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [R.isOpen.mem_nhds hx] with z hz
      exact h₁ z hz
    change a x * deriv (deriv (fun z => L (U j z))) x +
      b x * deriv (fun z => L (U j z)) x = L (U (j+1) x)
    have heR : L (U (j+1) x) = v (j+1) x := he (j+1) hx
    rw [h₂,h₁ x hx,heR]
    exact (hp.2 hx).trans (congrArg Complex.re
      (actualKernelL2Action_deriv_iterated_operator F R hNull hanchor hscale
        hs (NNReal.coe_pos.mpr hs) j x g))
  apply (contDiffOn_of_vectorGenerator_chain R.isOpen ha hb
    (fun z hz => (R.positive z hz).ne') U (fun j => (hReg j).1) (fun j => (hReg j).2) 0).congr
  intro x hx
  have hss : s+s = t := by
    apply NNReal.coe_injective
    dsimp [s]
    push_cast
    ring
  have he : (S s).adjoint = S s := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact actualLifetimeL2Operator_selfAdjoint F R (fun N _ hN => hNull N hN) hanchor hscale s
  change actualLifetimeRieszRow F R hNull hanchor hscale t x =
    (iteratedDeriv 0 T (s : ℝ)).adjoint (actualLifetimeRieszRow F R hNull hanchor hscale s x)
  rw [iteratedDeriv_zero,Real.toNNReal_coe,he,
    show actualLifetimeRieszRow F R hNull hanchor hscale t x = q t ⟨x,hx⟩ from
      actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale t ⟨x,hx⟩,
    show actualLifetimeRieszRow F R hNull hanchor hscale s x = q s ⟨x,hx⟩ from
      actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale s ⟨x,hx⟩,
    ← hss,actualKernelL2Riesz_add F R hNull hanchor hscale _ hs]

/-- At each positive time the actual Lebesgue density is jointly smooth
in the two interior spatial coordinates for smooth scalar coefficients. -/
theorem actualLifetimeRegularDensity_contDiffOn_pair_of_smooth
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) {t : ℝ≥0} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (uncurry (p t)) (I ×ˢ I) := by
  let Q := actualLifetimeRieszRow F R hNull hanchor hscale (t/2)
  have hQ := actualLifetimeRieszRow_contDiffOn_of_smooth F R hNull hanchor hscale ha hb
    (div_pos ht (by norm_num : (0 : ℝ≥0) < 2))
  have hQ₁ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Q z.1) (I ×ˢ I) :=
    hQ.comp contDiffOn_fst (fun _ hz => hz.1)
  have hQ₂ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Q z.2) (I ×ˢ I) :=
    hQ.comp contDiffOn_snd (fun _ hz => hz.2)
  have hM : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => m z.2) (I ×ˢ I) :=
    (contDiffOn_speedDensity_of_smooth R ha hb hanchor hscale).comp
      contDiffOn_snd (fun _ hz => hz.2)
  have hIP := (Complex.reCLM.contDiff.comp_contDiffOn (hQ₁.inner ℂ hQ₂))
  apply (hM.mul hIP).congr
  intro z hz
  change p t z.1 z.2 = m z.2 * (inner ℂ (Q z.1) (Q z.2)).re
  change p t z.1 z.2 = m z.2 * (inner ℂ
    (actualLifetimeRieszRow F R hNull hanchor hscale (t/2) z.1)
    (actualLifetimeRieszRow F R hNull hanchor hscale (t/2) z.2)).re
  rw [show actualLifetimeRieszRow F R hNull hanchor hscale (t/2) z.1 = q (t/2) ⟨z.1,hz.1⟩ from
      actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale _ ⟨z.1,hz.1⟩,
    show actualLifetimeRieszRow F R hNull hanchor hscale (t/2) z.2 = q (t/2) ⟨z.2,hz.2⟩ from
      actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale _ ⟨z.2,hz.2⟩]
  exact actualLifetimeRegularDensity_eq_half_time_inner F R hNull hanchor hscale t ⟨z.1,hz.1⟩ ⟨z.2,hz.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
