module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeNonpositiveJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitiveBackward
public import InterlacingDiffusions.Analysis.EdgeBackwardDeterminantIntegral
import Mathlib.Tactic

/-! The literal Section 4 rank kernels have backward jets, and a compact
terminal test keeps both their backward equation and reflecting faces. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory ContDiff BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor} {n : ℕ}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB ℱ hBa hind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "S" => (fun (upper : Bool) (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i))

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- All literal integer-index entries of either determinant have the genuine
backward jets of their own scalar rank, jointly in the terminal parameter. -/
theorem exists_actualEdgeRank_backward_parametricJets (upper : Bool) :
    ∃ J : ∀ i j : Fin (n+1), ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
        (fun (y : I) t x => S upper i ((i.val : ℤ) - j.val) t x y.val),
      ∀ (i j : Fin (n+1)) (y : I) t, 0 < t → ∀ x ∈ I,
        ((J i j).jets y).time t x = a x * ((J i j).jets y).hessian t x 1 1 +
          d i x * ((J i j).jets y).space t x 1 := by
  have hAd : ContDiffOn ℝ ∞ a I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => a₂*z^2+a₁*z+a₀) by fun_prop).contDiffOn.congr ha
  have hBd (i : Fin (n+1)) : ContDiffOn ℝ ∞ (d i) I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => b₁ i*z+b₀ i) by fun_prop).contDiffOn.congr (hb i)
  have hEntry (i j : Fin (n+1)) :
      ∃ J : ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
          (fun (y : I) t x => S upper i ((i.val : ℤ) - j.val) t x y.val),
        ∀ (y : I) t, 0 < t → ∀ x ∈ I,
          (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 +
            d i x * (J.jets y).space t x 1 := by
    by_cases hij : j < i
    · exact exists_actualEdgePositiveEntry_backward_parametric d families dual regular hNull hanchor
        hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU upper hij
    · have hle : i.val ≤ j.val := Fin.le_def.mp (le_of_not_gt hij)
      let m : ℤ := (i.val : ℤ) - j.val
      have hm : ¬ 0 < m := by dsimp [m]; omega
      have hSame : S upper i m = (fun t x y => iteratedDeriv (-m).toNat (p i t x) y) := by
        funext t x y
        cases upper
        · change edgeLowerScalarEntry I (p i) m t x y = _
          simp only [edgeLowerScalarEntry, ite_eq_right hm]
        · change edgeUpperScalarEntry I (p i) m t x y = _
          simp only [edgeUpperScalarEntry, ite_eq_right hm]
      change ∃ J : ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
        (fun (y : I) t x => S upper i m t x y.val), _
      rw [hSame]
      exact exists_actualLifetimeRegularDensityReal_iteratedTerminal_backward_parametricJets
        (families i) (regular i) hNull hanchor hscale hAd (hBd i) (-m).toNat
  choose J hJ using hEntry
  exact ⟨J,hJ⟩

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- The actual compactly weighted edge determinant satisfies the whole
backward equation and the vanishing derivative at every adjacent face. -/
theorem exists_actualEdgeWeightedIntegral_backward_jets (upper : Bool)
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hKI : ∀ y ∈ K, ∀ j, y j ∈ I)
    (w : (Fin (n+1) → ℝ) → ℝ) (hw : ContinuousOn w K) :
    ∃ L : C12JetsOn (edgeBackwardDomain I)
        (fun t x => ∫ y in K, w y * edgeDeterminant (S upper) t x y),
      (∀ t > 0, ∀ x : Fin (n+1) → ℝ, (∀ i, x i ∈ I) →
        L.time t x = ∑ i, (a (x i) * L.secondPartial i i t x + d i (x i) * L.partial i t x)) ∧
      (∀ t > 0, ∀ x : Fin (n+1) → ℝ, (∀ i, x i ∈ I) → ∀ i : Fin n,
        x i.succ = x i.castSucc → L.partial i.succ t x = 0) := by
  obtain ⟨J,hJ⟩ := exists_actualEdgeRank_backward_parametricJets d families dual regular hNull hanchor
    hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU upper
  have hI := (regular 0).isOpen
  refine ⟨edgeBackwardWeightedIntegralJets hI (S upper) hK hKI w hw J, ?_, ?_⟩
  · intro t ht x hx
    exact edgeBackwardWeightedIntegralJets_generator hI (S upper) hK hKI w hw J
      (fun _ => a) d (fun i j z r u hu => hJ i j z r hu.1 u hu.2) ⟨ht,hx⟩
  · intro t ht x hx i hc
    apply edgeBackwardWeightedIntegralJets_coordinate_zero hI (S upper) hK hKI w hw J
      ⟨ht,hx⟩ i.succ
    intro y hy
    have h := actualEdgeDeterminants_reflecting_face d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU ht x y i (hx _) (hKI y hy) hc
    cases upper
    · exact h.1
    · exact h.2

section SourceRank

variable (A₀ A₁ A₂ B₀ B₁ : ℝ)

local notation "a₄" => edgeQuadraticDiffusion A₀ A₁ A₂
local notation "d₄" => (fun i : Fin (n+1) => edgeRankDrift A₁ A₂ B₀ B₁ (n+1) (Fin.val i + 1))

/-- The backward equation and reflecting faces for a compact terminal
test, with the paper's literal quadratic coefficient and rank drifts. -/
theorem exists_actualEdgeWeightedIntegral_backward_jets_of_source
    (families₄ : ∀ i, LifetimeScalarKernelFamily a₄ (d₄ i) E hB ℱ hBa hind)
    (dual₄ : ∀ i : Fin n,
      LifetimeScalarKernelFamily a₄ (fun z => deriv a₄ z - d₄ i.succ z) E hB ℱ hBa hind)
    (regular₄ : ∀ i, ScalarDiffusionRegularOn a₄ (d₄ i) I)
    (hNull₄ : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor₄ : anchor ∈ I) {scale₄ : ℝ} (hscale₄ : 0 < scale₄) (v₄ : I)
    (hL₄ : ∀ i : Fin n, scalarFellerLowerSigma a₄ (d₄ i.succ) I anchor scale₄ v₄.val = ⊤)
    (hU₄ : ∀ i : Fin n, scalarFellerUpperSigma a₄ (d₄ i.succ) I anchor scale₄ v₄.val = ⊤)
    (upper : Bool)
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hKI : ∀ y ∈ K, ∀ j, y j ∈ I)
    (w : (Fin (n+1) → ℝ) → ℝ) (hw : ContinuousOn w K) :
    let S₄ := fun i => edgeScalarEntryBySide upper I
      (actualEdgeRankDensity d₄ families₄ regular₄ hNull₄ hanchor₄ hscale₄ i)
    ∃ L : C12JetsOn (edgeBackwardDomain I)
        (fun t x => ∫ y in K, w y * edgeDeterminant S₄ t x y),
      (∀ t > 0, ∀ x : Fin (n+1) → ℝ, (∀ i, x i ∈ I) →
        L.time t x = ∑ i, (a₄ (x i) * L.secondPartial i i t x + d₄ i (x i) * L.partial i t x)) ∧
      (∀ t > 0, ∀ x : Fin (n+1) → ℝ, (∀ i, x i ∈ I) → ∀ i : Fin n,
        x i.succ = x i.castSucc → L.partial i.succ t x = 0) := by
  apply exists_actualEdgeWeightedIntegral_backward_jets d₄ families₄ dual₄ regular₄ hNull₄
    hanchor₄ hscale₄ A₂ A₁ A₀
    (fun i => B₁ + 2 * (((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ)) * A₂)
    (fun i => B₀ + (((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ)) * A₁)
    ?_ ?_ (edgeRankDrift_fin_adjacent A₀ A₁ A₂ B₀ B₁) v₄ hL₄ hU₄ upper hK hKI w hw
  · intro z _
    unfold edgeQuadraticDiffusion
    ring
  · intro j z _
    unfold edgeRankDrift
    ring

end SourceRank

end InterlacingDiffusions.Stochastic.ScalarStartLaw
