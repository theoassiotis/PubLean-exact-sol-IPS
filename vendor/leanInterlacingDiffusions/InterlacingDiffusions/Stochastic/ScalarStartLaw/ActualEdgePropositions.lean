module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainExtremalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainUniqueness

/-! Source-facing Section 4 edge results for the literal quadratic
and rank-affine coefficients on the natural-or-entrance carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {n : ℕ} {a₀ a₁ a₂ b₀ b₁ : ℝ} {I : Set ℝ} {c : ℝ}
  (D : ActualEdgeSourceData n a₀ a₁ a₂ b₀ b₁ I c) (v : I)

local notation "a" => edgeQuadraticDiffusion a₀ a₁ a₂
local notation "d" => (edgeSourceRankDrift a₁ a₂ b₀ b₁ : Fin (n+1) → ℝ → ℝ)
local notation "P₄" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "ℱ₄" => constructedBrownianDriverFiltration (Fin (n+1))
local notation "C₄" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "X₄" => ActualEdgeChain C₄.1 C₄.2.1 C₄.2.2.1 I a d
local notation "q₄" => fun side => edgeDeterminant (fun i => edgeScalarEntryBySide side I (D.density i))
local notation "h₄" => (by norm_num : (0 : ℝ) < 1)

include v in
/-- Propositions 4.1 and 4.2 of arXiv:1607.07182v3. The right edge
(`false`) uses (52) and (53), and the left edge (`true`) uses (56) and
(57). On the weak edge chamber the transition has the literal density
after any positive lag. For the constructed original-driver SDER this
kernel gives the earlier-filtration transitions and the natural Markov law. -/
theorem ActualEdgeSourceData.propositions41_42
    (hL : ∀ i : Fin (n+1), scalarFellerLowerSigma a (d i) I c 1 v.val = ⊤)
    (hU : ∀ i : Fin (n+1), scalarFellerUpperSigma a (d i) I c 1 v.val = ⊤)
    (side : Bool)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I) :
    ∃ W : X₄ side (fun _ => x), ∃ M : MarkovTransitionFamily (Fin (n+1) → ℝ),
      (∀ s t : ℝ≥0, s < t → ∀ w ∈ edgeWeakInterior side I,
        M.kernel s t w = (volume.restrict (edgeStrictInterior side I)).withDensity
          (fun y => ENNReal.ofReal (q₄ side (t-s : ℝ≥0) w y))) ∧
      (∀ T : ℝ≥0, 0 < T →
        (∀ y ∈ edgeStrictInterior side I, 0 ≤ q₄ side T x y) ∧
          (P₄).map (W.path T) = (volume.restrict (edgeStrictInterior side I)).withDensity
            (fun y => ENNReal.ofReal (q₄ side T x y))) ∧
      HasNaturalMarkovProperty P₄ W.path (fun t => (W.adapted t).mono ((ℱ₄).le t)) M ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ₄ s] A →
        ((P₄).restrict A).map (W.path t) = M.kernel s t ∘ₘ ((P₄).restrict A).map (W.path s) := by
  let bSlope := edgeSourceDriftSlope (n := n) a₂ b₁
  let bOffset := edgeSourceDriftOffset (n := n) a₁ b₀
  have ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀ := fun z _ => edgeQuadraticDiffusion_eq_polynomial a₀ a₁ a₂ z
  have hb : ∀ i, ∀ z ∈ I, d i z = bSlope i*z+bOffset i := fun i z _ => edgeSourceRankDrift_eq_affine a₁ a₂ b₀ b₁ i z
  let hAdj := edgeSourceRankDrift_adjacent (n := n) a₀ a₁ a₂ b₀ b₁
  let hInd := constructedEdgeDrivers_adjacent_indep n
  let hNull := C₄.2.2.2.2.2
  have hExists (w : Fin (n+1) → ℝ) (hw : w ∈ edgeWeakInterior side I) :
      Nonempty (X₄ side (fun _ => w)) := D.exists_constructedChain v hL hU side w hw.1 hw.2
  obtain ⟨W⟩ := hExists x hx
  obtain ⟨M,hRow,hMark⟩ := exists_actualEdgeChain_markovFamily D.regular D.exhaustion D.anchor_mem
    hInd D.families D.dual hNull h₄ a₂ a₁ a₀ bSlope bOffset ha hb hAdj v
    (fun i => hL i.succ) (fun i => hU i.succ) C₄.2.2.2.1 C₄.2.2.2.2.1 side hExists
  refine ⟨W,M,?_,?_,(hMark x hx W).1,(hMark x hx W).2⟩
  · intro s t hst w hw
    have hLag : 0 < t-s := tsub_pos_of_lt hst
    exact (hRow s t hst w hw).trans (actualEdgeTransitionKernel_apply d D.families D.dual
      D.regular hNull D.anchor_mem h₄ a₂ a₁ a₀ bSlope bOffset ha hb hAdj v
      (fun i => hL i.succ) (fun i => hU i.succ) side (NNReal.coe_pos.mpr hLag) w hw)
  · intro T hT
    exact W.determinant_law D.regular D.exhaustion D.anchor_mem hx.1 hInd D.families D.dual hNull
      h₄ a₂ a₁ a₀ bSlope bOffset ha hb hAdj v (fun i => hL i.succ) (fun i => hU i.succ)
      C₄.2.2.2.1 C₄.2.2.2.2.1 T hT

/-- Same-driver uniqueness for the source edge paths and both original
regulators on their common stochastic basis. -/
theorem sourceEdge_path_push_unique {side : Bool} {x : Fin (n+1) → ℝ}
    (S R : X₄ side (fun _ => x)) (hPositive : ∀ z ∈ I, 0 < a z) :
    ∀ᵐ sample ∂P₄, ∀ t, S.path t sample = R.path t sample ∧
      S.lowerPush t sample = R.lowerPush t sample ∧ S.upperPush t sample = R.upperPush t sample :=
  S.path_push_unique_of_quadratic_affine R (Eventually.of_forall fun _ => rfl)
    a₂ a₁ a₀ (edgeSourceDriftSlope a₂ b₁) (edgeSourceDriftOffset a₁ b₀)
    (fun z _ => edgeQuadraticDiffusion_eq_polynomial a₀ a₁ a₂ z) (fun z hz => (hPositive z hz).le)
    (fun i z _ => edgeSourceRankDrift_eq_affine a₁ a₂ b₀ b₁ i z)

include v in
/-- Corollary 4.3 of arXiv:1607.07182v3 in both orientations, for any
original-driver source edge solution on the constructed basis. -/
theorem ActualEdgeSourceData.corollary43
    (hL : ∀ i : Fin (n+1), scalarFellerLowerSigma a (d i) I c 1 v.val = ⊤)
    (hU : ∀ i : Fin (n+1), scalarFellerUpperSigma a (d i) I c 1 v.val = ⊤)
    (side : Bool)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I) (W : X₄ side (fun _ => x))
    (T : ℝ≥0) (hT : 0 < T) {z : ℝ} (hz : z ∈ I) :
    (P₄).real {sample | if side then z ≤ W.path T sample (Fin.last n)
      else W.path T sample (Fin.last n) ≤ z} = edgeExtremalDeterminant side I D.density T x z := by
  exact W.extremal_probability D.regular D.exhaustion D.anchor_mem hx.1 (constructedEdgeDrivers_adjacent_indep n)
    D.families D.dual C₄.2.2.2.2.2 h₄ a₂ a₁ a₀ (edgeSourceDriftSlope a₂ b₁) (edgeSourceDriftOffset a₁ b₀)
    (fun r _ => edgeQuadraticDiffusion_eq_polynomial a₀ a₁ a₂ r)
    (fun i r _ => edgeSourceRankDrift_eq_affine a₁ a₂ b₀ b₁ i r)
    (edgeSourceRankDrift_adjacent a₀ a₁ a₂ b₀ b₁) v (fun i => hL i.succ) (fun i => hU i.succ)
    C₄.2.2.2.1 C₄.2.2.2.2.1 T hT hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw
