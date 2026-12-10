module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallFellerSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDriftCongruence

/-! The orientation with an absorbing primal regular wall. The reflecting
dual uses its finite wall drift trace, and agrees with the literal
Siegmund drift throughout the original open interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x y : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {J : ScalarInteriorExhaustion I x}
  (X : ScalarInteriorFamily P B hB ℱ hBa hind a b J)
  (Y : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) d E (fun _ => y))

theorem regularAbsorbing_oneWall_siegmund_zero :
    (X.absorbedLaw 0).real (Iic (y : EReal)) = (Y.absorbedLaw 0).real (Ici (x : EReal)) := by
  have hY : Y.absorbedPath 0 = fun _ => (y : EReal) := funext Y.absorbedPath_zero
  have hX : X.absorbedPath 0 = fun _ => (x : EReal) := by
    funext ω
    have hPos : ((0 : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω := by
      simpa only [WithTop.coe_zero] using X.lifetime_pos ω
    rw [ScalarInteriorFamily.absorbedPath,ite_eq_left hPos,X.path_initial]
  rw [ScalarOneWallFamily.absorbedLaw,ScalarInteriorFamily.absorbedLaw,hX,hY,
    Measure.map_const,Measure.map_const,measure_univ,one_smul,one_smul,measureReal_def,measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases hxy : (x : EReal) ≤ (y : EReal)
  · rw [indicator_of_mem (show (x : EReal) ∈ Iic (y : EReal) from hxy),
      indicator_of_mem (show (y : EReal) ∈ Ici (x : EReal) from hxy)]
    rfl
  · rw [indicator_of_notMem (show (x : EReal) ∉ Iic (y : EReal) from hxy),
      indicator_of_notMem (show (y : EReal) ∉ Ici (x : EReal) from hxy)]

/-- Exact Appendix 6 comparison when the primal absorbs at its only
regular wall and the dual reflects there with its finite (BC+) drift. -/
theorem regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a d I wall)
    (hDual : EqOn d (fun z => deriv a z - b z) I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  by_cases ht : t = 0
  · subst t
    exact regularAbsorbing_oneWall_siegmund_zero X Y
  have hPos := pos_iff_ne_zero.mpr ht
  let k' := 1 / (a c * k)
  have hk' : 0 < k' := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let R' : ScalarDiffusionRegularOn a d I := { R.dual with drift := R.dual.drift.congr hDual }
  have hDouble : EqOn b (fun z => deriv a z - d z) I := by
    intro z hz
    change b z = deriv a z - d z
    rw [hDual hz,sub_sub_cancel]
  let X' := X.congrDrift hDouble
  have hEqLaw : X'.absorbedLaw t = X.absorbedLaw t := X.congrDrift_absorbedLaw hDouble t
  have hFeller := R'.fellerTests_eq_of_eqOn_drift hDual (k := k') hc hq
  have hEnd' : (if isLower then scalarFellerUpperSigma a d I c k' q = ⊤
      else scalarFellerLowerSigma a d I c k' q = ⊤) ∨
      (if isLower then scalarFellerUpperN a d I c k' q = ⊤ else scalarFellerLowerN a d I c k' q = ⊤) := by
    cases isLower
    · rcases hEnd with h | h
      · exact Or.inr (hFeller.2.2.1.trans ((R.dual_fellerLowerN_eq_lowerSigma hc hk hq).trans h))
      · exact Or.inl (hFeller.1.trans ((R.dual_fellerLowerSigma_eq_lowerN hc hk hq).trans h))
    · rcases hEnd with h | h
      · exact Or.inr (hFeller.2.2.2.trans ((R.dual_fellerUpperN_eq_upperSigma hc hk hq).trans h))
      · exact Or.inl (hFeller.2.1.trans ((R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans h))
  have hRev := regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW Y X' R' D hnull
    hc hk' hq hEnd' hy hx t
  rw [hEqLaw] at hRev
  let μ := X.absorbedLaw t
  let ν := Y.absorbedLaw t
  let : IsProbabilityMeasure μ := X.absorbedLaw_probability t
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff ((Measurable.of_uncurry_left (f := Y.absorbedPath)
      (x := t) Y.absorbedPath_jointlyMeasurable).aemeasurable)).mpr inferInstance
  have hμ := scalar_measureReal_Iic_add_Ici_of_no_atom μ (y : EReal) measurableSet_Ici
    (X.absorbedLaw_singleton_interior R hnull hPos hy)
  have hν := scalar_measureReal_Iic_add_Ici_of_no_atom ν (x : EReal) measurableSet_Ici
    (Y.absorbedLaw_singleton_of_mem R' D hPos (mem_insert_of_mem _ hx))
  change ν.real (Iic (x : EReal)) = μ.real (Ici (y : EReal)) at hRev
  change μ.real (Iic (y : EReal)) = ν.real (Ici (x : EReal))
  linarith only [hμ,hν,hRev]


/-- The original (BC+) data supply the dual reflecting extension and its
actual one-wall family. The extension's endpoint value comes from the limit,
and no value of the formal derivative at the excluded endpoint is assumed. -/
theorem exists_regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) :
    ∃ d : ℝ → ℝ, EqOn d (fun z => deriv a z - b z) I ∧ ScalarRegularEndpointLimits a d I wall ∧
      ∃ E : ScalarOneWallExhaustion I isLower wall,
        ∃ Y : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) d E (fun _ => y),
          ∀ t : ℝ≥0, (X.absorbedLaw t).real (Iic (y : EReal)) =
            (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  obtain ⟨d,hd,R',D'⟩ := D.exists_dual_extension R
  obtain ⟨E,⟨Y⟩⟩ := exists_scalarOneWallLifetime_of_bcPlus_noYW hB ℱ hBa hind hnull R' isLower D'
    hWall hSide (mem_insert_of_mem wall hy)
  exact ⟨d,hd,D',E,Y,fun t => regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW X Y R D'
    hd hnull hc hk hq hEnd hx hy t⟩


set_option linter.unusedVariables false in
theorem regularAbsorbing_oneWall_siegmund_of_opposite_nonregular
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a d I wall)
    (hDual : EqOn d (fun z => deriv a z - b z) I)
    (L : ℝ≥0) (hLd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) :=
  regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW X Y R D hDual hnull hc hk hq hEnd hx hy t


set_option linter.unusedVariables false in
theorem exists_regularAbsorbing_oneWall_siegmund_of_opposite_nonregular
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (L : ℝ≥0) (hL : LipschitzOnWith L (fun z => deriv a z - b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) :
    ∃ d : ℝ → ℝ, EqOn d (fun z => deriv a z - b z) I ∧ ScalarRegularEndpointLimits a d I wall ∧
      ∃ E : ScalarOneWallExhaustion I isLower wall,
        ∃ Y : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) d E (fun _ => y),
          ∀ t : ℝ≥0, (X.absorbedLaw t).real (Iic (y : EReal)) =
            (Y.absorbedLaw t).real (Ici (x : EReal)) :=
  exists_regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW X R D hWall hSide hnull hc hk hq hEnd hx hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
