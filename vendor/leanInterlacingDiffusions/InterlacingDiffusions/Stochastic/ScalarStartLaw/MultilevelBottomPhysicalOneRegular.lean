module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalFamily
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale

/-! A single regular reflected scalar law as an actual fixed-start
input to (34), with the other regulator absent. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}

/-- The original fixed-wall equation supplies the physical wall on its
specified side. On the opposite side the auxiliary wall is strict,
so its Stieltjes contact contributes no mass. -/
theorem OneWallPrefixEquation.exists_physicalBottomPrefix {side : Bool} {T : ℝ≥0}
    (S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b side
      (scalarConstantWall wall) (fun _ => T)) (hWall : wall ∉ I)
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = X t ω) :
    ∃ (lo hi : Ω → C(ℝ≥0,ℝ))
      (U : ReflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b lo hi (fun _ => T)),
      (∀ᵐ ω ∂P, ∀ t ≤ T, U.path t ω = X t ω) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(U.lowerPush ω).measure.restrict (Iic T), U.path t ω ∉ I) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(U.upperPush ω).measure.restrict (Iic T), U.path t ω ∉ I) := by
  let lo (ω : Ω) := (ywDummyWalls S.path S.path ω).1
  let hi (ω : Ω) := (ywDummyWalls S.path S.path ω).2
  have hStrict (ω : Ω) (hc : Continuous (fun t => S.path t ω)) (t : ℝ≥0) :
      lo ω t < S.path t ω ∧ S.path t ω < hi ω t := by
    simp only [lo,hi,ywDummyWalls,dite_eq_left (show _ ∧ _ from ⟨hc,hc⟩),
      ContinuousMap.coe_mk,min_self,max_self]
    constructor <;> linarith
  have hLo : ∀ᵐ ω ∂P, ∀ t, t ≤ T → lo ω t ≤ S.path t ω :=
    S.continuous_path.mono fun ω hc t _ => (hStrict ω hc t).1.le
  have hHi : ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω ≤ hi ω t :=
    S.continuous_path.mono fun ω hc t _ => (hStrict ω hc t).2.le
  let U := S.toTwoWall lo hi hLo hHi
  have hPath : U.path = S.path := S.toTwoWall_path lo hi hLo hHi
  refine ⟨_,_,U,?_,?_,?_⟩
  · simpa only [hPath] using hX
  · filter_upwards [U.lower_contact,S.continuous_path] with ω hc hC
    filter_upwards [hc] with t ht
    rw [hPath] at ht ⊢
    change S.path t ω = (if side then scalarConstantWall wall else lo) ω t at ht
    cases side
    · have h := (hStrict ω hC t).1
      exact (h.ne ht.symm).elim
    · change S.path t ω = wall at ht
      exact ht.symm ▸ hWall
  · filter_upwards [U.upper_contact,S.continuous_path] with ω hc hC
    filter_upwards [hc] with t ht
    rw [hPath] at ht ⊢
    change S.path t ω = (if side then hi else scalarConstantWall wall) ω t at ht
    cases side
    · change S.path t ω = wall at ht
      exact ht.symm ▸ hWall
    · have h := (hStrict ω hC t).2
      exact (h.ne ht).elim

/-- The physical one-wall transition observed in the one-particle
interior chamber. A fixed fallback is used only on a null set at
any deterministic time, under the actual interior support. -/
def oneRegularPhysicalBottomTransitions (hI : IsOpen I) (z₀ : I)
    (M : MarkovTransitionFamily (↑(insert wall I : Set ℝ)))
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude (subset_insert wall I) x), y.val ∈ I) :
    MarkovTransitionFamily (GTInteriorRow I 0) :=
  physicalBottomInteriorTransitions hI (subset_insert wall I) z₀ M hAt

/-- Read the actual one-wall original scalar family, preserving its
true wall contacts and its chronological finite-dimensional laws. -/
theorem exists_gtPhysicalScalarFamily_oneRegular_of_restart
    (hI : IsOpen I) (z₀ : I) (hWall : wall ∉ I) (side : Bool)
    (M : MarkovTransitionFamily (↑(insert wall I : Set ℝ)))
    (hTime : ∀ s t, s ≤ t → M.kernel s t = M.kernel 0 (t-s))
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude (subset_insert wall I) x), y.val ∈ I)
    (X : I → ℝ≥0 → Ω → ↑(insert wall I : Set ℝ)) (hXa : ∀ x t, Measurable[ℱ t] (X x t))
    (hXc : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t => (X x t ω).val))
    (hInit : ∀ x, X x 0 =ᵐ[P] fun _ => physicalBottomInclude (subset_insert wall I) (scalarBottomRowEquiv I x))
    (hRestart : ∀ x s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map (X x t) = M.kernel s t ∘ₘ (P.restrict A).map (X x s))
    (hEq : ∀ x T, ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b side
      (scalarConstantWall wall) (fun _ => T), ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = (X x t ω).val) :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
      (oneRegularPhysicalBottomTransitions hI z₀ M hAt)) := by
  apply exists_gtPhysicalScalarFamily_of_restart hI (subset_insert wall I) z₀ M hTime hAt
    X hXa hXc hInit hRestart
  intro x T
  obtain ⟨S,hS⟩ := hEq x T
  exact OneWallPrefixEquation.exists_physicalBottomPrefix S hWall _ hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw
