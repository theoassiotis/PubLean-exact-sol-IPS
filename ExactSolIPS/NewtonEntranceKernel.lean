module

public import ExactSolIPS.NewtonEntranceCorrelation
public import ExactSolIPS.NewtonConfluenceReal

@[expose] public section

open Filter Polynomial Set
open scoped BigOperators NNReal Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem continuous_newtonProduct_coeff {N : ℕ} (s : Finset (Fin N)) (d : ℕ) :
    Continuous (fun x : Fin N → ℝ =>
      (∏ k ∈ s, ((X : Polynomial ℂ) - C (x k : ℂ))).coeff d) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    simp_rw [mul_comm (X - C _), mul_sub, coeff_sub, coeff_mul_C]
    have h := (ih d).mul (Complex.continuous_ofReal.comp (continuous_apply i))
    cases d with
    | zero =>
      simp only [coeff_mul_X_zero]
      exact continuous_const.sub h
    | succ d =>
      simp only [coeff_mul_X]
      exact (ih d).sub h

/-- Every backward-flow Newton polynomial is jointly continuous in the
initial real row and the evaluation point, including collisions. -/
theorem continuous_realPolynomialFlow_newtonTerminal {N : ℕ}
    (C₀ : Coefficients) (t : ℝ) (i : Fin N) :
    Continuous (fun u : (Fin N → ℝ) × ℝ =>
      realPolynomialFlow C₀ t (realNewtonTerminalPolynomial u.1 i) u.2) := by
  let T (x : Fin N → ℝ) := newtonTerminalPolynomial x i
  let A := NormedSpace.exp ((t : ℂ) • polynomialGeneratorEndomorphism C₀ i.val)
  have hD (x : Fin N → ℝ) : (T x).natDegree ≤ i.val := by
    rw [show T x = (realNewtonTerminalPolynomial x i).map (algebraMap ℝ ℂ) from
      (map_realNewtonTerminalPolynomial x i).symm]
    exact natDegree_map_le.trans (natDegree_realNewtonTerminalPolynomial x i).le
  have hC : Continuous (fun x => polynomialCoordinates i.val (T x)) := by
    apply continuous_pi
    intro d
    exact continuous_newtonProduct_coeff (Finset.univ.filter (· < i)) d.val
  have hA : Continuous (fun x => A (polynomialCoordinates i.val (T x))) := A.continuous.comp hC
  have hEval (u : (Fin N → ℝ) × ℝ) :
      realPolynomialFlow C₀ t (realNewtonTerminalPolynomial u.1 i) u.2 =
        (∑ d : Fin (i.val+1), A (polynomialCoordinates i.val (T u.1)) d *
          (u.2 : ℂ) ^ d.val).re := by
    unfold realPolynomialFlow
    rw [map_realNewtonTerminalPolynomial, polynomialFlow_eq_exp C₀ (t : ℂ) i.val _ (hD _)]
    simp only [polynomialReconstruction, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum,
      eval_monomial]
    rfl
  simp_rw [hEval]
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro d _
  exact ((continuous_apply d).comp (hA.comp continuous_fst)).mul
    ((Complex.continuous_ofReal.comp continuous_snd).pow _)

private theorem common_compact_bound {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {S : Set α} (hS : IsCompact S) (G : ι → α → ℝ) (hG : ∀ i, ContinuousOn (G i) S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i u, u ∈ S → ‖G i u‖ ≤ B := by
  classical
  have hbound (i : ι) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ S, ‖G i u‖ ≤ B := by
    obtain ⟨B, hB⟩ := hS.bddAbove_image (hG i).norm
    exact ⟨max B 0, le_max_right _ _, fun u hu => (hB (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩
  choose B hB hn using hbound
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), fun i u hu => ?_⟩
  exact (hn i u hu).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

private theorem exists_initial_window {N : ℕ} {I : Interval} (hN : 0 < N)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ a b : ℝ, Icc a b ⊆ I.carrier ∧ ∀ i, x i ∈ Ioo a b := by
  let i : Fin N := ⟨0,hN⟩
  let j : Fin N := ⟨N-1, by omega⟩
  obtain ⟨l, u, h0, hL⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 i))
  obtain ⟨v, r, h1, hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 j))
  let a := (l + x i) / 2
  let b := (x j + r) / 2
  have ha : a < x i := by dsimp [a]; linarith [h0.1]
  have hb : x j < b := by dsimp [b]; linarith [h1.2]
  have haI : a ∈ I.carrier := hL ⟨by dsimp [a]; linarith [h0.1], ha.trans h0.2⟩
  have hbI : b ∈ I.carrier := hR ⟨h1.1.trans hb, by dsimp [b]; linarith [h1.2]⟩
  refine ⟨a,b,I.convex_carrier.ordConnected.out haI hbI,fun k => ?_⟩
  have hlow : i ≤ k := by change 0 ≤ k.val; omega
  have hhigh : k ≤ j := by change k.val ≤ N-1; have := k.isLt; omega
  exact ⟨ha.trans_le (hx.2 hlow), (hx.2 hhigh).trans_lt hb⟩

/-- Uniform compact bounds for the actual equation (89) along strict
starts approaching a weak row. Only scalar positive-time smoothness is used. -/
theorem eventually_bounded_newtonSpaceTimeKernel
    {I : Interval} {C₀ : Coefficients} {N M : ℕ} (hN : 0 < N)
    (p : ScalarTransitions I C₀) (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (S : Set (Fin M × ℝ)) (hS : IsCompact S) (hSI : ∀ u ∈ S, u.2 ∈ I.carrier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝[{a | strictChamber I a}] x,
      ∀ u ∈ S, ∀ v ∈ S, ‖(newtonSpaceTimeKernel p a times u v : ℂ)‖ ≤ B := by
  classical
  by_cases hne : S.Nonempty
  · let Y := Prod.snd '' S
    have hY : IsCompact Y := hS.image continuous_snd
    have hYne : Y.Nonempty := hne.image _
    have hYI : Y ⊆ I.carrier := image_subset_iff.mpr hSI
    let c := sInf Y
    let d := sSup Y
    have hYJ : Y ⊆ Icc c d := fun y hy =>
      ⟨(hY.isLeast_sInf hYne).2 hy, (hY.isGreatest_sSup hYne).2 hy⟩
    have hZ : Icc c d ⊆ I.carrier :=
      I.convex_carrier.ordConnected.out (hYI (hY.sInf_mem hYne)) (hYI (hY.sSup_mem hYne))
    obtain ⟨a,b,hX,hXx⟩ := exists_initial_window hN x hx
    let X := {z : Fin N → ℝ | ∀ j, z j ∈ Icc a b}
    have hXc : IsCompact X := isCompact_pi_infinite (fun _ => isCompact_Icc)
    have hXa : ∀ᶠ z in 𝓝[{z | strictChamber I z}] x, z ∈ X := by
      apply Filter.eventually_all.mpr
      intro j
      exact ((continuous_apply j).tendsto x |>.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhds (hXx j).1 (hXx j).2) Ioo_subset_Icc_self)
    have hRow (r : Fin M × Fin N) : ∃ B : ℝ, 0 ≤ B ∧
        ∀ z : Fin N → ℝ, StrictMono z → z ∈ X → ∀ y ∈ Y,
          ‖newtonDividedDifferenceDensity p.density (times r.1) z r.2 y‖ ≤ B := by
      obtain ⟨B,hB,h⟩ := p.exists_uniform_newtonDensity_bound (times r.1) (hpos r.1)
        r.2.val a b c d hX hZ
      refine ⟨B,hB,fun z hz hzX y hy => ?_⟩
      let s := Finset.Iic r.2
      have hcard : s.card = r.2.val + 1 := Fin.card_Iic r.2
      let e := s.orderIsoOfFin hcard
      simp only [Real.norm_eq_abs, newtonDividedDifferenceDensity,
        newtonPrefixEvaluation_eq_finiteNodeDividedDifference]
      rw [finiteNodeDividedDifference_eq_orderedEnumeration s hcard]
      exact h (fun j => z (e j)) (hz.comp ((Subtype.strictMono_coe (· ∈ s)).comp e.strictMono))
        (fun j => hzX (e j)) y (hYJ hy)
    choose bq hbq hq using hRow
    let Bq := ∑ r : Fin M × Fin N, bq r
    have hBq : 0 ≤ Bq := Finset.sum_nonneg (fun r _ => hbq r)
    have hq' (r : Fin M × Fin N) (z : Fin N → ℝ) (hz : StrictMono z) (hzX : z ∈ X)
        (y : ℝ) (hy : y ∈ Y) :
        ‖newtonDividedDifferenceDensity p.density (times r.1) z r.2 y‖ ≤ Bq :=
      (hq r z hz hzX y hy).trans (Finset.single_le_sum (fun j _ => hbq j) (Finset.mem_univ r))
    let P (r : Fin M × Fin N) (w : (Fin N → ℝ) × ℝ) :=
      realPolynomialFlow C₀ (-times r.1) (realNewtonTerminalPolynomial w.1 r.2) w.2
    obtain ⟨Bp,hBp,hp⟩ := common_compact_bound (hXc.prod hY) P
      (fun r => (continuous_realPolynomialFlow_newtonTerminal C₀ (-times r.1) r.2).continuousOn)
    let T (r : Fin M × Fin M) (w : ℝ × ℝ) :=
      if r.2 < r.1 then p.density (times r.1 - times r.2) w.2 w.1 else 0
    have hT (r : Fin M × Fin M) : ContinuousOn (T r) (Y ×ˢ Y) := by
      by_cases hr : r.2 < r.1
      · simp only [T, ite_eq_left hr]
        change ContinuousOn ((fun z : ℝ × ℝ =>
          p.density (times r.1 - times r.2) z.1 z.2) ∘ Prod.swap) (Y ×ˢ Y)
        exact (p.smooth _ (sub_pos.mpr (ht hr))).continuousOn.comp
          continuous_swap.continuousOn (fun z hz => ⟨hYI hz.2,hYI hz.1⟩)
      · simp only [T, ite_eq_right hr]
        exact continuousOn_const
    obtain ⟨Bt,hBt,hTbound⟩ := common_compact_bound (hY.prod hY) T hT
    refine ⟨(N : ℝ) * (Bq*Bp) + Bt, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hXa] with z hz hzX u hu v hv
    have huY : u.2 ∈ Y := mem_image_of_mem _ hu
    have hvY : v.2 ∈ Y := mem_image_of_mem _ hv
    rw [Complex.norm_real, newtonSpaceTimeKernel,
      ite_eq_left (show u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier from ⟨hSI u hu,hSI v hv⟩)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hTbound (u.1,v.1) (u.2,v.2) ⟨huY,hvY⟩))
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin N, Bq * Bp := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul (hq' (u.1,i) z hz.2 hzX u.2 huY) (hp (v.1,i) (z,v.2) ⟨hzX,hvY⟩)
          (norm_nonneg _) hBq
      _ = _ := by simp
  · refine ⟨0,le_rfl,Filter.Eventually.of_forall ?_⟩
    exact fun _ u hu => (hne ⟨u,hu⟩).elim

/-- The real confluent rows of (79) are the limits of the strict-start
rows at each physical arrival point. These limits are continuous in arrival. -/
def HasConfluentNewtonRows {I : Interval} {C : Coefficients} {N M : ℕ}
    (p : ScalarTransitions I C) (x : Fin N → ℝ) (times : Fin M → ℝ)
    (F : Fin M → Fin N → ℝ → ℝ) : Prop :=
  ∀ a i, ContinuousOn (F a i) I.carrier ∧ ∀ y ∈ I.carrier,
    Tendsto (fun z => newtonDividedDifferenceDensity p.density (times a) z i y)
      (𝓝[{z | strictChamber I z}] x) (𝓝 (F a i y))

theorem ScalarTransitions.exists_confluentNewtonRows {I : Interval} {C : Coefficients}
    {N M : ℕ} (p : ScalarTransitions I C) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (times : Fin M → ℝ) (hpos : ∀ a, 0 < times a) :
    ∃ F, HasConfluentNewtonRows p x times F := by
  classical
  have h (a : Fin M) (i : Fin N) :=
    p.exists_continuousOn_confluentNewtonDensity (times a) (hpos a) x hx i
  choose F hF hT using h
  exact ⟨F, fun a i => ⟨hF a i,hT a i⟩⟩

theorem HasConfluentNewtonRows.tendsto_newtonSpaceTimeKernel
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    {x : Fin N → ℝ} {times : Fin M → ℝ} {F : Fin M → Fin N → ℝ → ℝ}
    (hF : HasConfluentNewtonRows p x times F) (u v : Fin M × ℝ)
    (hu : u.2 ∈ I.carrier) (hv : v.2 ∈ I.carrier) :
    Tendsto (fun z => (newtonSpaceTimeKernel p z times u v : ℂ))
      (𝓝[{z | strictChamber I z}] x)
      (𝓝 (newtonSpaceTimeKernelWithRows p x times F u v : ℂ)) := by
  simp only [newtonSpaceTimeKernel, newtonSpaceTimeKernelWithRows,
    ite_eq_left (show u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier from ⟨hu,hv⟩)]
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
  apply Tendsto.sub_const
  apply tendsto_finsetSum
  intro i _
  have hc : Continuous (fun z : Fin N → ℝ => (z,v.2)) :=
    continuous_id.prodMk continuous_const
  have hp := (continuous_realPolynomialFlow_newtonTerminal C (-times v.1) i).comp
    hc
  exact ((hF u.1 i).2 u.2 hu).mul ((hp.tendsto x).mono_left nhdsWithin_le_nhds)

/-- The exact real Newton correlation law extends to every weakly
ordered interior start of the semigroup. Its only correlation
input is the strict-start calculation on that same semigroup. -/
theorem NoncollidingSemigroup.hasGridCorrelations_confluentNewton
    {I : Interval} {C : Coefficients} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (F : Fin M → Fin N → ℝ → ℝ)
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (hStrict : ∀ z, strictChamber I z →
      HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) z M)
        (fun u v => (newtonSpaceTimeKernel p z (fun a => (times a : ℝ)) u v : ℂ))) :
    HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) x M)
      (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ)) := by
  have hpos' (a : Fin M) : 0 < (times a : ℝ) := by exact_mod_cast hpos a
  have ht' : StrictMono (fun a => (times a : ℝ)) := fun a b hab => by exact_mod_cast ht hab
  have hτ : 0 < finiteObservationSchedule times 1 := by
    simpa only [finiteObservationSchedule_observation (i := (⟨0,hM⟩ : Fin M))] using hpos ⟨0,hM⟩
  apply Q.hasGridCorrelations_of_strict_limit (finiteObservationSchedule times) hτ x hx
    (fun z u v => (newtonSpaceTimeKernel p z (fun a => (times a : ℝ)) u v : ℂ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_newtonSpaceTimeKernel p z (show strictChamber I z from hz).1 _ ht' hpos')
  · exact Complex.continuous_ofReal.measurable.comp
      (measurable_newtonSpaceTimeKernelWithRows p x _ ht' F (fun a i => (hF a i).1))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hStrict z hz
  · exact hF.tendsto_newtonSpaceTimeKernel
  · exact eventually_bounded_newtonSpaceTimeKernel hN p x hx _ ht' hpos'

end
end ExactSolIPS
