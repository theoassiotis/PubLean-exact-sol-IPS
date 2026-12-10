module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Analysis.ScalarLamperti
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! Local determinant weights under an increasing scalar coordinate change. -/

@[expose] public section
noncomputable section

open Set Filter Asymptotics
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The same-terminal change of determinant weight in the scalar chart. -/
def lampertiDeterminantWeight {n : ℕ} (h : Fin n → ℝ → ℝ) (φ : ℝ → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  evaluationDeterminant h z / vandermonde (φ ∘ z)

/-- Factor the determinant ratio into the Brownian chamber ratio in the
chart and the residual weight ratio at the very same terminal configuration. -/
theorem evaluationDeterminant_ratio_eq_lamperti {n : ℕ} {h : Fin n → ℝ → ℝ} {φ : ℝ → ℝ}
    {u v : Fin n → ℝ} (hu : StrictMono (φ ∘ u)) (hv : StrictMono (φ ∘ v)) :
    evaluationDeterminant h v / evaluationDeterminant h u =
      (lampertiDeterminantWeight h φ v / lampertiDeterminantWeight h φ u) *
        (vandermonde (φ ∘ v) / vandermonde (φ ∘ u)) := by
  have huW := div_mul_cancel₀ (evaluationDeterminant h u) (vandermonde_pos hu).ne'
  have hvW := div_mul_cancel₀ (evaluationDeterminant h v) (vandermonde_pos hv).ne'
  change lampertiDeterminantWeight h φ u * vandermonde (φ ∘ u) = evaluationDeterminant h u at huW
  change lampertiDeterminantWeight h φ v * vandermonde (φ ∘ v) = evaluationDeterminant h v at hvW
  rw [← hvW,← huW,mul_div_mul_comm]

/-- A continuously differentiable chart has a common slope limit when both
nodes independently approach the same point through strictly ordered starts. -/
theorem tendsto_coalescingStarts_chart_slope {n : ℕ} {x : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 1 φ x) {i j : Fin n} (hij : i < j) :
    Tendsto (fun z : Fin n → ℝ => (φ (z j) - φ (z i)) / (z j - z i))
      (coalescingStarts n x) (𝓝 (deriv φ x)) := by
  have hStrict : HasDerivAtFilter φ (deriv φ x) (𝓝 (x,x)) :=
    hφ.hasStrictDerivAt one_ne_zero
  have hNodes := (tendsto_coalescingStarts_apply x j).prodMk_nhds
    (tendsto_coalescingStarts_apply x i)
  have hErr := ((hasDerivAtFilter_iff_isLittleO.mp hStrict).comp_tendsto hNodes).tendsto_div_nhds_zero
  have hLim := hErr.add (tendsto_const_nhds (x := deriv φ x))
  rw [zero_add] at hLim
  apply hLim.congr'
  filter_upwards [eventually_coalescingStarts_strictMono (n := n) x] with z hz
  have hne : z j - z i ≠ 0 := sub_ne_zero.mpr (hz hij).ne'
  change (φ (z j) - φ (z i) - (z j - z i) * deriv φ x) / (z j - z i) + deriv φ x = _
  rw [sub_div, mul_comm (z j - z i), mul_div_cancel_right₀ _ hne, sub_add_cancel]

/-- A positive derivative at the anchor makes the chart strictly preserve
the order of all sufficiently close strict configurations. -/
theorem eventually_coalescingStarts_chart_strictMono {n : ℕ} {x : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 1 φ x) (hd : 0 < deriv φ x) :
    ∀ᶠ z : Fin n → ℝ in coalescingStarts n x, StrictMono (φ ∘ z) := by
  have hSlopes : ∀ᶠ z : Fin n → ℝ in coalescingStarts n x, ∀ i j : Fin n,
      i < j → 0 < (φ (z j) - φ (z i)) / (z j - z i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (tendsto_const_nhds.eventually_lt (tendsto_coalescingStarts_chart_slope hφ hij) hd).mono
        (fun _ hz _ => hz)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hSlopes,eventually_coalescingStarts_strictMono (n := n) x] with z hz hOrder
  exact fun i j hij => sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (hOrder hij))).mp (hz i j hij))

/-- The ratio of the two starting Vandermondes is the product of the
scalar chart slopes and has the corresponding positive limit. -/
theorem tendsto_vandermonde_chart_div_vandermonde {n : ℕ} {x : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 1 φ x) :
    Tendsto (fun z : Fin n → ℝ => vandermonde (φ ∘ z) / vandermonde z)
      (coalescingStarts n x) (𝓝 (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x)) := by
  have hProd : Tendsto (fun z : Fin n → ℝ =>
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (φ (z j) - φ (z i)) / (z j - z i))
      (coalescingStarts n x) (𝓝 (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x)) :=
    tendsto_finsetProd Finset.univ fun i _ => tendsto_finsetProd (Finset.Ioi i) fun _ hj =>
      tendsto_coalescingStarts_chart_slope hφ (Finset.mem_Ioi.mp hj)
  apply hProd.congr'
  exact Eventually.of_forall fun z => by
    simp only [vandermonde_eq_prod, Function.comp_apply, Finset.prod_div_distrib]

theorem orderedPairProduct_const {n : ℕ} (c : ℝ) :
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) = c ^ (n * (n-1) / 2) := by
  simp only [Finset.prod_const,Fin.card_Ioi]
  calc
    _ = ∏ i : Fin n, c ^ i.val := by
      apply Fintype.prod_equiv Fin.revPerm
      intro i
      congr 1
      change n - 1 - i.val = i.rev.val
      rw [Fin.val_rev]
      omega
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (c ^ ·) ((Finset.sum_range (fun i : ℕ => i)).symm.trans (Finset.sum_range_id n))

/-- The normalized weight in the chart tends to the normalized Wronskian
divided by one factor of the derivative for every ordered index pair. -/
theorem tendsto_lampertiDeterminantWeight {n : ℕ} {x : ℝ} {φ : ℝ → ℝ} {h : Fin n → ℝ → ℝ}
    (hφ : ContDiffAt ℝ 1 φ x) (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x)
    (hd : 0 < deriv φ x) :
    Tendsto (lampertiDeterminantWeight h φ) (coalescingStarts n x)
      (𝓝 ((derivativeDeterminant h x / coalescenceFactorials n) /
        (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x))) := by
  have hDen : 0 < ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hd
  have hLim := (tendsto_evaluationDeterminant_div_vandermonde hh).div
    (tendsto_vandermonde_chart_div_vandermonde hφ) hDen.ne'
  apply hLim.congr'
  filter_upwards [eventually_coalescingStarts_strictMono (n := n) x] with z hz
  exact div_div_div_cancel_right₀ (vandermonde_pos hz).ne' _ _

theorem tendsto_lampertiDeterminantWeight_pow {n : ℕ} {x : ℝ} {φ : ℝ → ℝ}
    {h : Fin n → ℝ → ℝ} (hφ : ContDiffAt ℝ 1 φ x)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hd : 0 < deriv φ x) :
    Tendsto (lampertiDeterminantWeight h φ) (coalescingStarts n x)
      (𝓝 ((derivativeDeterminant h x / coalescenceFactorials n) /
        (deriv φ x) ^ (n * (n-1) / 2))) := by
  simpa only [orderedPairProduct_const] using tendsto_lampertiDeterminantWeight hφ hh hd

/-- Any two close strict starts have a weight ratio arbitrarily close to
one, with a radius that is independent of the start and end configurations. -/
theorem exists_lampertiDeterminantWeight_ratio_near {n : ℕ} {x : ℝ} {φ : ℝ → ℝ}
    {h : Fin n → ℝ → ℝ} (hφ : ContDiffAt ℝ 1 φ x)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hd : 0 < deriv φ x)
    (hW : derivativeDeterminant h x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : Fin n → ℝ, StrictMono u → StrictMono v →
      (∀ i, dist (u i) x < δ) → (∀ i, dist (v i) x < δ) →
      StrictMono (φ ∘ u) ∧ StrictMono (φ ∘ v) ∧
      lampertiDeterminantWeight h φ u ≠ 0 ∧ lampertiDeterminantWeight h φ v ≠ 0 ∧
      |lampertiDeterminantWeight h φ v / lampertiDeterminantWeight h φ u - 1| < ε := by
  let F := coalescingStarts n x
  let W := lampertiDeterminantWeight h φ
  let L := (derivativeDeterminant h x / coalescenceFactorials n) /
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x)
  have hD : 0 < ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, deriv φ x :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hd
  have hL : L ≠ 0 := div_ne_zero (div_ne_zero hW (coalescenceFactorials_pos n).ne') hD.ne'
  have hLim : Tendsto W F (𝓝 L) := tendsto_lampertiDeterminantWeight hφ hh hd
  have hRatio : Tendsto (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => W uv.2 / W uv.1)
      (F ×ˢ F) (𝓝 1) := by
    have h := (hLim.comp (tendsto_snd (f := F))).div (hLim.comp tendsto_fst) hL
    change Tendsto (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => W uv.2 / W uv.1)
      (F ×ˢ F) (𝓝 (L / L)) at h
    rwa [div_self hL] at h
  have hEv : ∀ᶠ uv : (Fin n → ℝ) × (Fin n → ℝ) in F ×ˢ F, |W uv.2 / W uv.1 - 1| < ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      hRatio.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hEv
  have hNear : ∀ᶠ z in F, (P z ∧ Q z) ∧ (StrictMono (φ ∘ z) ∧ W z ≠ 0) :=
    (hP.and hQ).and ((eventually_coalescingStarts_chart_strictMono hφ hd).and (hLim.eventually_ne hL))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv hU hV
  have hUp := hBall ⟨(dist_pi_lt_iff hδ).2 hU,hu⟩
  have hVp := hBall ⟨(dist_pi_lt_iff hδ).2 hV,hv⟩
  exact ⟨hUp.2.1,hVp.2.1,hUp.2.2,hVp.2.2,hPQ hUp.1.1 hVp.1.2⟩

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

private theorem lamperti_regularity_at {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    ContDiffAt ℝ 1 (scalarLampertiPrimitive a c) x ∧ 0 < deriv (scalarLampertiPrimitive a c) x := by
  refine ⟨((R.lampertiPrimitive_contDiffOn hc).contDiffAt (R.isOpen.mem_nhds hx)).of_le
    (by norm_num),?_⟩
  rw [(R.hasDerivAt_lampertiPrimitive hc hx).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive x hx)))

/-- The limiting weight for the source diffusion's own Lamperti chart. -/
theorem tendsto_lampertiDeterminantWeight_source {n : ℕ} {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    {h : Fin n → ℝ → ℝ} (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) :
    Tendsto (lampertiDeterminantWeight h (scalarLampertiPrimitive a c)) (coalescingStarts n x)
      (𝓝 ((derivativeDeterminant h x / coalescenceFactorials n) /
        (scalarLampertiSlope a x) ^ (n * (n-1) / 2))) := by
  obtain ⟨hφ,hD⟩ := R.lamperti_regularity_at hc hx
  simpa only [(R.hasDerivAt_lampertiPrimitive hc hx).deriv] using
    tendsto_lampertiDeterminantWeight_pow hφ hh hD

/-- The source chart gives the uniform comparison on a common neighborhood
contained in the physical interval. -/
theorem exists_lampertiDeterminantWeight_ratio_near_source {n : ℕ} {c x : ℝ} (hc : c ∈ I)
    (hx : x ∈ I) {h : Fin n → ℝ → ℝ} (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let φ := scalarLampertiPrimitive a c
    ∃ δ > 0, Metric.ball x δ ⊆ I ∧ ∀ u v : Fin n → ℝ, StrictMono u → StrictMono v →
      (∀ i, dist (u i) x < δ) → (∀ i, dist (v i) x < δ) →
      StrictMono (φ ∘ u) ∧ StrictMono (φ ∘ v) ∧
      lampertiDeterminantWeight h φ u ≠ 0 ∧ lampertiDeterminantWeight h φ v ≠ 0 ∧
      |lampertiDeterminantWeight h φ v / lampertiDeterminantWeight h φ u - 1| < ε := by
  intro φ
  obtain ⟨hφ,hD⟩ := R.lamperti_regularity_at hc hx
  obtain ⟨δ₀,hδ₀,hRatio⟩ := exists_lampertiDeterminantWeight_ratio_near hφ hh hD hW hε
  obtain ⟨δI,hδI,hBallI⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds hx)
  refine ⟨min δ₀ δI,lt_min hδ₀ hδI,?_,?_⟩
  · intro z hz
    exact hBallI (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _)))
  intro u v hu hv hU hV
  exact hRatio u v hu hv (fun i => (hU i).trans_le (min_le_left _ _))
    (fun i => (hV i).trans_le (min_le_left _ _))

end ScalarDiffusionRegularOn

end InterlacingDiffusions
