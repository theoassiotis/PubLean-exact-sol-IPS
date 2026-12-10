module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeFaces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
import Mathlib.Tactic

/-! The literal Section 4 coefficients supply the regular scalar families
and edge chain on the constructed finite Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ContDiff ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Source rank one is Lean index zero. -/
def edgeSourceRankDrift {n : ℕ} (a₁ a₂ b₀ b₁ : ℝ) (i : Fin (n+1)) : ℝ → ℝ :=
  edgeRankDrift a₁ a₂ b₀ b₁ (n+1) (i.val+1)

def edgeSourceDriftSlope {n : ℕ} (a₂ b₁ : ℝ) (i : Fin (n+1)) : ℝ :=
  b₁+2*(((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ))*a₂

def edgeSourceDriftOffset {n : ℕ} (a₁ b₀ : ℝ) (i : Fin (n+1)) : ℝ :=
  b₀+(((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ))*a₁

theorem edgeQuadraticDiffusion_eq_polynomial (a₀ a₁ a₂ z : ℝ) :
    edgeQuadraticDiffusion a₀ a₁ a₂ z = a₂*z^2+a₁*z+a₀ := by
  unfold edgeQuadraticDiffusion
  ring

theorem edgeSourceRankDrift_eq_affine {n : ℕ} (a₁ a₂ b₀ b₁ : ℝ)
    (i : Fin (n+1)) (z : ℝ) :
    edgeSourceRankDrift a₁ a₂ b₀ b₁ i z =
      edgeSourceDriftSlope a₂ b₁ i*z+edgeSourceDriftOffset a₁ b₀ i := by
  unfold edgeSourceRankDrift edgeRankDrift edgeSourceDriftSlope edgeSourceDriftOffset
  ring

theorem edgeSourceRankDrift_adjacent {n : ℕ} (a₀ a₁ a₂ b₀ b₁ : ℝ) (i : Fin n) :
    edgeSourceRankDrift a₁ a₂ b₀ b₁ i.castSucc =
      fun z => deriv (edgeQuadraticDiffusion a₀ a₁ a₂) z +
        edgeSourceRankDrift a₁ a₂ b₀ b₁ i.succ z :=
  edgeRankDrift_fin_adjacent a₀ a₁ a₂ b₀ b₁ i

theorem edgeSourceRankDrift_lipschitz {n : ℕ} (a₁ a₂ b₀ b₁ : ℝ) (i : Fin (n+1)) :
    LipschitzWith ‖edgeSourceDriftSlope a₂ b₁ i‖₊ (edgeSourceRankDrift a₁ a₂ b₀ b₁ i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,edgeSourceRankDrift_eq_affine,edgeSourceRankDrift_eq_affine]
  rw [show edgeSourceDriftSlope a₂ b₁ i*x+edgeSourceDriftOffset a₁ b₀ i -
      (edgeSourceDriftSlope a₂ b₁ i*y+edgeSourceDriftOffset a₁ b₀ i) =
        edgeSourceDriftSlope a₂ b₁ i*(x-y) by ring,abs_mul]
  exact le_of_eq (by simp [Real.norm_eq_abs])

theorem edgeSourceRank_regular {n : ℕ} (a₀ a₁ a₂ b₀ b₁ : ℝ) {I : Set ℝ}
    (hOpen : IsOpen I) (hConn : OrdConnected I)
    (hPositive : ∀ z ∈ I, 0 < edgeQuadraticDiffusion a₀ a₁ a₂ z) (i : Fin (n+1)) :
    ScalarDiffusionRegularOn (edgeQuadraticDiffusion a₀ a₁ a₂)
      (edgeSourceRankDrift a₁ a₂ b₀ b₁ i) I := by
  refine ⟨hOpen,hConn,?_,hPositive,?_⟩
  · have h : ContDiff ℝ 1 (edgeQuadraticDiffusion a₀ a₁ a₂) := by
      unfold edgeQuadraticDiffusion
      fun_prop
    exact h.contDiffOn
  · exact (edgeSourceRankDrift_lipschitz a₁ a₂ b₀ b₁ i).continuous.continuousOn

attribute [local instance] constructedBrownianDriverMeasure_probability

variable (n : ℕ) (a₀ a₁ a₂ b₀ b₁ : ℝ) {I : Set ℝ} {c : ℝ}

local notation "a" => edgeQuadraticDiffusion a₀ a₁ a₂
local notation "d" => (edgeSourceRankDrift a₁ a₂ b₀ b₁ : Fin (n+1) → ℝ → ℝ)
local notation "Ω₄" => ConstructedBrownianDriverSpace (Fin (n+1))
local notation "P₄" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "ℱ₄" => constructedBrownianDriverFiltration (Fin (n+1))
local notation "B₄" => constructedBrownianDriver (Fin (n+1))
local notation "C₄" => constructedBrownianDrivers_contract (Fin (n+1))

/-- One constructed basis and interior exhaustion carry every scalar rank
and every adjacent Siegmund dual needed by Section 4. -/
structure ActualEdgeSourceData (I : Set ℝ) (c : ℝ) where
  anchor_mem : c ∈ I
  exhaustion : ScalarInteriorExhaustion I c
  regular : ∀ i, ScalarDiffusionRegularOn a (d i) I
  families : ∀ i, LifetimeScalarKernelFamily a (d i) exhaustion
    (C₄.1 0) ℱ₄ (C₄.2.1 0) (C₄.2.2.1 0)
  dual : ∀ i : Fin n, LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) exhaustion
    (C₄.1 0) ℱ₄ (C₄.2.1 0) (C₄.2.2.1 0)

/-- The rank and dual families are constructed from interior regularity
alone, on the same actual Brownian basis as the edge processes. -/
def constructedEdgeSourceData (hOpen : IsOpen I) (hConn : OrdConnected I)
    (hc : c ∈ I) (hPositive : ∀ z ∈ I, 0 < a z) :
    ActualEdgeSourceData n a₀ a₁ a₂ b₀ b₁ I c := by
  let E := Classical.choice (exists_scalarInteriorExhaustion hOpen hConn hc)
  let R := edgeSourceRank_regular (n := n) a₀ a₁ a₂ b₀ b₁ hOpen hConn hPositive
  have hNull (N : Set Ω₄) (_ : MeasurableSet N) (hN : P₄ N = 0) :
      MeasurableSet[ℱ₄ 0] N := C₄.2.2.2.2.2 N hN
  refine ⟨hc,E,R,?_,?_⟩
  · intro i
    exact Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
      (C₄.1 0) ℱ₄ (C₄.2.1 0) (C₄.2.2.1 0) hNull (R i) hc E)
  · intro i
    exact Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
      (C₄.1 0) ℱ₄ (C₄.2.1 0) (C₄.2.2.1 0) hNull (R i.succ).dual hc E)

/-- Independence of adjacent whole driver paths on the constructed basis. -/
theorem constructedEdgeDrivers_adjacent_indep (i : Fin n) :
    IndepFun (fun (sample : Ω₄) t => B₄ i.succ t sample)
      (fun (sample : Ω₄) t => B₄ i.castSucc t sample) P₄ :=
  (constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))).indepFun
    (show i.succ ≠ i.castSucc from ne_of_gt Fin.castSucc_lt_succ)

namespace ActualEdgeSourceData

variable {n a₀ a₁ a₂ b₀ b₁} (D : ActualEdgeSourceData n a₀ a₁ a₂ b₀ b₁ I c)

/-- The actual Lebesgue transition density of each scalar rank, with
the common scale normalization fixed to one at the anchor. -/
def density : Fin (n+1) → ℝ → ℝ → ℝ → ℝ :=
  actualEdgeRankDensity d D.families D.regular C₄.2.2.2.2.2 D.anchor_mem (by norm_num : (0:ℝ) < 1)

include D in
/-- The edge SDER on the constructed basis from any weakly ordered
interior configuration, including initial predecessor contacts. -/
theorem exists_constructedChain (v : I)
    (hL : ∀ i, scalarFellerLowerSigma a (d i) I c 1 v.val = ⊤)
    (hU : ∀ i, scalarFellerUpperSigma a (d i) I c 1 v.val = ⊤)
    (side : Bool) (x : Fin (n+1) → ℝ)
    (hInterior : ∀ i, x i ∈ I)
    (hOrder : ∀ i : Fin n, if side then x i.succ ≤ x i.castSucc else x i.castSucc ≤ x i.succ) :
    Nonempty (ActualEdgeChain C₄.1 C₄.2.1 C₄.2.2.1 I a d side (fun _ => x)) := by
  exact exists_actualEdgeChain D.regular v.property (fun _ => c) (fun _ => 1)
    (fun _ => D.anchor_mem) (fun _ => by norm_num) hL hU
    (fun i => ‖edgeSourceDriftSlope a₂ b₁ i‖₊)
    (fun i => (edgeSourceRankDrift_lipschitz a₁ a₂ b₀ b₁ i).lipschitzOnWith)
    (fun N _ hN => C₄.2.2.2.2.2 N hN) side (fun _ => x) stronglyMeasurable_const
    (Eventually.of_forall fun _ => ⟨hInterior,hOrder⟩)

end ActualEdgeSourceData
end InterlacingDiffusions.Stochastic.ScalarStartLaw
