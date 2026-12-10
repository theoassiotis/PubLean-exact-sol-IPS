module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerBothReflectSiegmund

/-! Every nonregular endpoint has an inaccessible side in the primal-dual
pair. The actual full absorbed laws satisfy the source Siegmund identity in
all no-regular-wall configurations of Appendix 6. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

private theorem absorbedLaw_cast_drift
    {b₁ b₂ : ℝ → ℝ} (he : b₁ = b₂) (F : LifetimeScalarKernelFamily a b₁ E hB ℱ hBa hind)
    (x : I) (t : ℝ≥0) :
    (((he ▸ F : LifetimeScalarKernelFamily a b₂ E hB ℱ hBa hind).interior x).absorbedLaw t) =
      (F.interior x).absorbedLaw t := by
  cases he
  rfl

private theorem measureReal_Iic_add_Ici_eq_one_of_atom_zero
    (μ : Measure EReal) [IsProbabilityMeasure μ] (v : EReal) (hAtom : μ {v} = 0) :
    μ.real (Iic v) + μ.real (Ici v) = 1 := by
  have hm := measureReal_union_add_inter (μ := μ) (s := Iic v) (t := Ici v) measurableSet_Ici
  have hzero : μ.real ({v} : Set EReal) = 0 := by
    rw [measureReal_def, hAtom, ENNReal.toReal_zero]
  rw [Iic_union_Ici, inter_comm (Iic v) (Ici v), Ici_inter_Iic, Icc_self, hzero,
    add_zero, probReal_univ] at hm
  exact hm.symm

/-- The source Appendix 6 two-endpoint comparison for the actual laws,
when each physical endpoint is natural, entrance, or exit. The condition
at each endpoint is exactly `Σ=∞` or `N=∞`, excluding only regular
boundaries. All accessible-side absorption atoms belong to the full law. -/
theorem lifetime_absorbed_siegmund_of_nonregular_feller_ends
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hL : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q = ⊤ ∨ scalarFellerUpperN a b I c k q = ⊤)
    (x y : I) (t : ℝ≥0) :
    ((F.interior x).absorbedLaw t).real (Iic (y.val : EReal)) =
      ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
  by_cases ht : t = 0
  · subst t
    exact lifetime_absorbed_siegmund_zero F G x y
  have hPos := pos_iff_ne_zero.mpr ht
  have hInv : b = (fun z => deriv a z - (deriv a z - b z)) := by
    funext z
    ring
  let H : LifetimeScalarKernelFamily a (fun z => deriv a z - (deriv a z - b z)) E hB ℱ hBa hind := hInv ▸ F
  have hHLaw : (H.interior x).absorbedLaw t = (F.interior x).absorbedLaw t :=
    absorbedLaw_cast_drift hInv F x t
  have hkDual : 0 < 1 / (a c * k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hReverse :
      ((G.interior y).absorbedLaw t).real (Iic (x.val : EReal)) =
        ((H.interior x).absorbedLaw t).real (Ici (y.val : EReal)) →
      ((F.interior x).absorbedLaw t).real (Iic (y.val : EReal)) =
        ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
    intro hRev
    rw [hHLaw] at hRev
    let μ := (F.interior x).absorbedLaw t
    let ν := (G.interior y).absorbedLaw t
    let : IsProbabilityMeasure μ := (F.interior x).absorbedLaw_probability t
    let : IsProbabilityMeasure ν := (G.interior y).absorbedLaw_probability t
    have hμ := measureReal_Iic_add_Ici_eq_one_of_atom_zero μ (y.val : EReal)
      ((F.interior x).absorbedLaw_singleton_interior R hnull hPos y.property)
    have hν := measureReal_Iic_add_Ici_eq_one_of_atom_zero ν (x.val : EReal)
      ((G.interior y).absorbedLaw_singleton_interior R.dual hnull hPos x.property)
    change ν.real (Iic (x.val : EReal)) = μ.real (Ici (y.val : EReal)) at hRev
    change μ.real (Iic (y.val : EReal)) = ν.real (Ici (x.val : EReal))
    linarith only [hμ,hν,hRev]
  rcases hL with hL | hL
  · rcases hU with hU | hU
    · exact lifetime_absorbed_siegmund_of_primal_nonarrival F G R hc hnull x y
        ((F.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R hc hk hq hL hU) t
    · exact lifetime_absorbed_siegmund_of_lowerSigma_upperN_eq_top F G R hc hnull hk hq hL hU x y t
  · have hLDual := (R.dual_fellerLowerSigma_eq_lowerN hc hk hq).trans hL
    rcases hU with hU | hU
    · apply hReverse
      exact lifetime_absorbed_siegmund_of_lowerSigma_upperN_eq_top G H R.dual hc hnull hkDual hq
        hLDual ((R.dual_fellerUpperN_eq_upperSigma hc hk hq).trans hU) y x t
    · apply hReverse
      exact lifetime_absorbed_siegmund_of_primal_nonarrival G H R.dual hc hnull y x
        ((G.interior y).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R.dual hc hkDual hq hLDual
          ((R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans hU)) t

end InterlacingDiffusions.Stochastic.ScalarStartLaw
