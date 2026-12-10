module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeGapMaximalMoment
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsPolynomial
import Mathlib.Tactic

/-! The edge-path moment supplied to the determinant transition
identification follows from the checked maximal gap-energy estimate. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem edgeEvenMomentTest_product_le {n : ℕ} (x : Fin (n+1) → ℝ) :
    (∏ i, edgeEvenMomentTest n (x i)) ≤
      (2:ℝ)^(n+1)*(1+‖x‖^(2*(n+1)*(n+1))) := by
  let R := max 1 ‖x‖
  let q := 2*(n+1)
  have hOne : (1:ℝ) ≤ R^q := by
    simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 ‖x‖) q
  have hCoordinate (i : Fin (n+1)) : edgeEvenMomentTest n (x i) ≤ 2*R^q := by
    have hi : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans (le_max_right _ _)
    have hp : (x i)^q ≤ R^q := by
      calc
        _ ≤ |(x i)^q| := le_abs_self _
        _ = |x i|^q := abs_pow _ _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hi q
    change 1+(x i)^q ≤ 2*R^q
    linarith
  have hR : R^(q*(n+1)) ≤ 1+‖x‖^(q*(n+1)) := by
    rcases le_total ‖x‖ 1 with h | h
    · rw [show R = 1 from max_eq_left h,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show R = ‖x‖ from max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ ∏ _i : Fin (n+1), 2*R^q :=
      Finset.prod_le_prod₀ (fun i _ => edgeEvenMomentTest_nonneg n (x i))
        (fun i _ => hCoordinate i)
    _ = (2:ℝ)^(n+1)*R^(q*(n+1)) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul R q (n+1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

namespace ActualEdgeChainPrefix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {side : Bool}
  {X LP UP : ℝ≥0 → Ω → Fin (n+1) → ℝ} {T : ℝ≥0}
  (Q : ActualEdgeChainPrefix hB hBa hind a b side X LP UP (fun _ => T))

private theorem contact_orientation :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i,
      ((Q.equation i).path t ω = Q.lower i ω t → side = false) ∧
      ((Q.equation i).path t ω = Q.upper i ω t → side = true) := by
  filter_upwards [Q.path_eq,Q.base_walls,Q.successor_walls] with ω hp hb hs t ht i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := hb t ht
    rw [hp t ht 0,h.1,h.2]
    constructor <;> intro hBad <;> linarith
  · cases side
    · refine ⟨fun _ => rfl,fun hBad => ?_⟩
      have hWall : Q.upper j.succ ω t = X t ω j.succ + 1 := (hs t ht j).2
      rw [hp t ht,hWall] at hBad
      linarith
    · refine ⟨fun hBad => ?_,fun _ => rfl⟩
      have hWall : Q.lower j.succ ω t = X t ω j.succ - 1 := (hs t ht j).2
      rw [hp t ht,hWall] at hBad
      linarith

private theorem oriented_order :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ j : Fin n, 0 ≤ edgeReflectionSign side *
      ((Q.equation j.succ).path t ω - (Q.equation j.castSucc).path t ω) := by
  filter_upwards [Q.path_eq,Q.successor_walls,
    ae_all_iff.mpr (fun i => (Q.equation i).lower_bound),
    ae_all_iff.mpr (fun i => (Q.equation i).upper_bound)] with ω hp hs hL hU t ht j
  cases side
  · have hWall : Q.lower j.succ ω t = X t ω j.castSucc := (hs t ht j).1
    have h := hL j.succ t ht
    rw [hWall,← hp t ht j.castSucc] at h
    simpa [edgeReflectionSign] using sub_nonneg.mpr h
  · have hWall : Q.upper j.succ ω t = X t ω j.castSucc := (hs t ht j).1
    have h := hU j.succ t ht
    rw [hWall,← hp t ht j.castSucc] at h
    simpa [edgeReflectionSign] using neg_nonneg.mpr (sub_nonpos.mpr h)

set_option maxHeartbeats 1200000 in
/-- The actual Section 4 edge prefix has the polynomial envelope used in
the terminal-product proof of the determinant law. -/
theorem exists_integrable_edgeEvenMomentEnvelope
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω))
        inferInstance) (ℱ s) P)
    (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (hpos : ∀ z ∈ I, 0 ≤ a z)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i)
    (hlive : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, X t ω i ∈ I)
    (M : ℝ) (hM : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ M) :
    ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∏ i, edgeEvenMomentTest n ((Q.equation i).path t ω)) ≤ bound ω := by
  have hActual : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (Q.equation i).path t ω ∈ I := by
    filter_upwards [Q.path_eq,hlive] with ω hp h t ht i
    exact hp t ht i ▸ h t ht i
  have hInit : ∀ᵐ ω ∂P, ‖fun i => (Q.equation i).path 0 ω‖ ≤ M := by
    filter_upwards [Q.path_eq,hM] with ω hp h
    rw [show (fun i => (Q.equation i).path 0 ω) = X 0 ω from funext (hp 0 bot_le)]
    exact h
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (Q.equation i).path t ω = Q.lower i ω t →
      side = false ∧ ∃ j : Fin n, i = j.succ ∧
        (Q.equation i).path t ω = (Q.equation j.castSucc).path t ω := by
    filter_upwards [Q.contact_orientation,Q.predecessor_contact] with ω ho hp t ht i h
    exact ⟨(ho t ht i).1 h,hp t ht i (Or.inl h)⟩
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (Q.equation i).path t ω = Q.upper i ω t →
      side = true ∧ ∃ j : Fin n, i = j.succ ∧
        (Q.equation i).path t ω = (Q.equation j.castSucc).path t ω := by
    filter_upwards [Q.contact_orientation,Q.predecessor_contact] with ω ho hp t ht i h
    exact ⟨(ho t ht i).2 h,hp t ht i (Or.inr h)⟩
  obtain ⟨D,hDi,hD⟩ := exists_integrable_actualEdge_norm_pow_dominator B hB ℱ hBa hind hcross
    hjoint Q.equation side (2*(n+1)*(n+1)) (by positivity) a₂ a₁ a₀ b₁ b₀ hpos ha hb
    hActual Q.oriented_order hL hU M hInit
  refine ⟨fun ω => (2:ℝ)^(n+1)*(1+D ω),((integrable_const (1:ℝ)).add hDi).const_mul _,?_⟩
  filter_upwards [hD] with ω h t ht
  apply (edgeEvenMomentTest_product_le (fun i => (Q.equation i).path t ω)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h t ht)) (by positivity)

end ActualEdgeChainPrefix

namespace ActualEdgeChain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {side : Bool}
  {ξ : Ω → Fin (n+1) → ℝ} (W : ActualEdgeChain hB hBa hind I a b side ξ)

/-- The path-moment envelope on the original global edge chain, for
initial configurations with a deterministic norm bound. -/
theorem exists_integrable_edgeEvenMomentEnvelope
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω))
        inferInstance) (ℱ s) P)
    (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (hpos : ∀ z ∈ I, 0 ≤ a z)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i)
    (M : ℝ) (hM : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ M) (T : ℝ≥0) :
    ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∏ i, edgeEvenMomentTest n (W.path t ω i)) ≤ bound ω := by
  obtain ⟨Q⟩ := W.finitePrefix (fun _ => T)
  have hLive : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, W.path t ω i ∈ I :=
    W.interior.mono fun _ h t _ => h t
  have hInit : ∀ᵐ ω ∂P, ‖W.path 0 ω‖ ≤ M := by
    filter_upwards [W.initial,hM] with ω he h
    rwa [he]
  obtain ⟨bound,hBound,hMom⟩ := Q.exists_integrable_edgeEvenMomentEnvelope hcross hjoint
    a₂ a₁ a₀ b₁ b₀ hpos ha hb hLive M hInit
  refine ⟨bound,hBound,?_⟩
  filter_upwards [Q.path_eq,hMom] with ω he h t ht
  simpa only [he t ht] using h t ht

end ActualEdgeChain
end InterlacingDiffusions.Stochastic.ScalarStartLaw
