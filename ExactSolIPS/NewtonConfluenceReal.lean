module

public import ExactSolIPS.NewtonMeanValue
public import Mathlib.Data.Finset.Sort

@[expose] public section

open Filter Set
open scoped BigOperators Topology ContDiff

namespace ExactSolIPS

noncomputable section

/-- Barycentric divided difference on an arbitrary finite set of nodes.
This permits removing either endpoint during the confluent recursion. -/
def finiteNodeDividedDifference {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ s, f (x m) / ∏ j ∈ s.erase m, (x m - x j)

theorem newtonPrefixEvaluation_eq_finiteNodeDividedDifference {N : ℕ}
    (x : Fin N → ℝ) (i : Fin N) (f : ℝ → ℝ) :
    newtonPrefixEvaluation x i f = finiteNodeDividedDifference (Finset.Iic i) x f := by
  unfold newtonPrefixEvaluation finiteNodeDividedDifference
  have hs : Finset.univ.filter (fun m : Fin N => m ≤ i) = Finset.Iic i := by ext m; simp
  rw [hs]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have he : Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m) =
      (Finset.Iic i).erase m := by ext k; simp [and_comm]
  rw [he]

private theorem finiteNodeDividedDifference_erase_mul {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (f : ℝ → ℝ) (hx : InjOn x s) {a : ι} (ha : a ∈ s) :
    finiteNodeDividedDifference (s.erase a) x f =
      ∑ m ∈ s, (x m - x a) * (f (x m) / ∏ j ∈ s.erase m, (x m - x j)) := by
  let G (m : ι) := (x m - x a) * (f (x m) / ∏ j ∈ s.erase m, (x m - x j))
  change finiteNodeDividedDifference (s.erase a) x f = ∑ m ∈ s, G m
  rw [← Finset.sum_erase_add _ _ ha, show G a = 0 by simp [G], add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hma, hms⟩ := Finset.mem_erase.mp hm
  have ham : a ∈ s.erase m := Finset.mem_erase.mpr ⟨hma.symm,ha⟩
  have hne : x m - x a ≠ 0 := sub_ne_zero.mpr (fun he => hma (hx hms ha he))
  have hprod : ∏ j ∈ s.erase m, (x m - x j) =
      (∏ j ∈ (s.erase a).erase m, (x m - x j)) * (x m - x a) := by
    have heerase : (s.erase a).erase m = (s.erase m).erase a := by
      ext j
      simp only [Finset.mem_erase]
      tauto
    rw [heerase, Finset.prod_erase_mul _ _ ham]
  change _ = (x m - x a) * (f (x m) / ∏ j ∈ s.erase m, (x m - x j))
  rw [hprod, ← div_div, mul_div_cancel₀ _ hne]

/-- The standard endpoint recursion for distinct nodes. Its denominator
only uses the two endpoints, so it remains nonzero at any weak limit where
those endpoints stay apart. -/
theorem finiteNodeDividedDifference_sub_erase {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (f : ℝ → ℝ) (hx : InjOn x s)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    finiteNodeDividedDifference (s.erase a) x f - finiteNodeDividedDifference (s.erase b) x f =
      (x b - x a) * finiteNodeDividedDifference s x f := by
  rw [finiteNodeDividedDifference_erase_mul s x f hx ha,
    finiteNodeDividedDifference_erase_mul s x f hx hb, ← Finset.sum_sub_distrib]
  unfold finiteNodeDividedDifference
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem finiteNodeDividedDifference_eq_div_sub_erase {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (f : ℝ → ℝ) (hx : InjOn x s)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    finiteNodeDividedDifference s x f =
      (finiteNodeDividedDifference (s.erase a) x f -
        finiteNodeDividedDifference (s.erase b) x f) / (x b - x a) := by
  have hne : x b - x a ≠ 0 := sub_ne_zero.mpr (fun h => hab ((hx hb ha h).symm))
  rw [finiteNodeDividedDifference_sub_erase s x f hx ha hb, mul_comm, mul_div_cancel_right₀ _ hne]

/-- Changing to the increasing enumeration preserves the exact barycentric
weights and the order of the divided difference. -/
theorem finiteNodeDividedDifference_eq_orderedEnumeration {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {n : ℕ} (hn : s.card = n + 1) (x : ι → ℝ) (f : ℝ → ℝ) :
    finiteNodeDividedDifference s x f =
      newtonPrefixEvaluation (fun j => x (s.orderIsoOfFin hn j)) (Fin.last n) f := by
  classical
  let e := (s.orderIsoOfFin hn).toEquiv
  rw [newtonPrefixEvaluation_eq_finiteNodeDividedDifference]
  have hs : Finset.Iic (Fin.last n) = Finset.univ := by
    ext j
    simp [Fin.le_last]
  rw [hs]
  unfold finiteNodeDividedDifference
  rw [← Finset.sum_coe_sort]
  apply (Fintype.sum_equiv e _ _ ?_).symm
  intro j
  congr 1
  let H (a : ι) := x (e j) - x a
  change (∏ k ∈ (Finset.univ : Finset (Fin (n+1))).erase j, H (e k)) =
    ∏ a ∈ s.erase (e j).val, H a
  have h₁ : (Finset.univ : Finset (Fin (n+1))).erase j = Finset.univ.filter (· ≠ j) := by
    ext k
    simp
  have h₂ : s.erase (e j).val = s.filter (· ≠ (e j).val) := by
    ext a
    simp [and_comm]
  rw [h₁, h₂, Finset.prod_filter, Finset.prod_filter]
  calc
    _ = ∏ a : s, if a.val ≠ (e j).val then H a else 1 := by
      apply Fintype.prod_equiv e
      intro k
      have hk : (e k).val ≠ (e j).val ↔ k ≠ j :=
        not_congr (show (e k).val = (e j).val ↔ k = j from Subtype.coe_inj.trans e.injective.eq_iff)
      simp only [hk]
    _ = _ := Finset.prod_coe_sort s (fun a => if a ≠ (e j).val then H a else 1)

/-- At a fully coincident weak limit, Rolle's theorem picks a point between
the first and last node. Both endpoints tend to the common node. -/
theorem tendsto_finiteNodeDividedDifference_of_coincident {ι A : Type*} [LinearOrder ι]
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f S) (s : Finset ι) {n : ℕ} (hn : s.card = n+1)
    (l : Filter A) (z : A → ι → ℝ) (c : ℝ) (hc : c ∈ S)
    (hz : ∀ i ∈ s, Tendsto (fun a => z a i) l (𝓝 c))
    (hStrict : ∀ᶠ a in l, StrictMono (z a))
    (hNodes : ∀ᶠ a in l, ∀ j ∈ s, z a j ∈ S) :
    Tendsto (fun a => finiteNodeDividedDifference s (z a) f) l
      (𝓝 (iteratedDeriv n f c / (n.factorial : ℝ))) := by
  classical
  let e := s.orderIsoOfFin hn
  have hex : ∀ᶠ a in l, ∃ u ∈ Icc (z a (e 0)) (z a (e (Fin.last n))),
      finiteNodeDividedDifference s (z a) f = iteratedDeriv n f u / (n.factorial : ℝ) := by
    filter_upwards [hStrict, hNodes] with a ha hN
    rw [finiteNodeDividedDifference_eq_orderedEnumeration s hn]
    exact newtonPrefixEvaluation_meanValue_full hOpen hConvex f hf (fun j => z a (e j))
      (ha.comp ((Subtype.strictMono_coe (· ∈ s)).comp e.strictMono))
      (fun j => hN _ (e j).property)
  let u (a : A) := if h : ∃ w ∈ Icc (z a (e 0)) (z a (e (Fin.last n))),
      finiteNodeDividedDifference s (z a) f = iteratedDeriv n f w / (n.factorial : ℝ)
    then h.choose else c
  have hu : ∀ᶠ a in l, u a ∈ Icc (z a (e 0)) (z a (e (Fin.last n))) ∧
      finiteNodeDividedDifference s (z a) f = iteratedDeriv n f (u a) / (n.factorial : ℝ) := by
    filter_upwards [hex] with a ha
    rw [show u a = ha.choose by exact dite_eq_left ha]
    exact ha.choose_spec
  have huT : Tendsto u l (𝓝 c) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hz _ (e 0).property) (hz _ (e (Fin.last n)).property)
    (hu.mono fun _ h => h.1.1) (hu.mono fun _ h => h.1.2)
  have hDer : ContinuousOn (iteratedDeriv n f) S := by
    have hDiff := hf.continuousOn_iteratedDerivWithin
      (show (n : ℕ∞ω) ≤ ∞ by simp) hOpen.uniqueDiffOn
    exact hDiff.congr (fun q hq => (iteratedDerivWithin_eq_iteratedDeriv hOpen.uniqueDiffOn
      ((hf.contDiffAt (hOpen.mem_nhds hq)).of_le (by simp)) hq).symm)
  exact (((hDer c hc).continuousAt (hOpen.mem_nhds hc)).tendsto.comp huT).div_const _
    |>.congr' (hu.mono fun _ h => h.2.symm)

/-- Real divided differences have confluent limits through every collision
pattern. At a separated pair the endpoint recursion lowers the finite set.
At full coincidence the nth derivative is the limit. Continuity in the
spatial test parameter is preserved by the same recursion. -/
theorem exists_continuousOn_finiteNodeDividedDifference_limit
    {ι A β : Type*} [LinearOrder ι] [TopologicalSpace β] {Y : Set β}
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    (f : β → ℝ → ℝ) (hf : ∀ y ∈ Y, ContDiffOn ℝ ∞ (f y) S)
    (hParam : ∀ (n : ℕ) c, c ∈ S → ContinuousOn (fun y => iteratedDeriv n (f y) c) Y)
    (l : Filter A) (z : A → ι → ℝ) (x : ι → ℝ)
    (hz : Tendsto z l (𝓝 x))
    (hStrict : ∀ᶠ a in l, StrictMono (z a))
    (hNodes : ∀ᶠ a in l, ∀ j, z a j ∈ S) (hx : ∀ j, x j ∈ S)
    (s : Finset ι) :
    ∃ F : β → ℝ, ContinuousOn F Y ∧ ∀ y ∈ Y,
      Tendsto (fun a => finiteNodeDividedDifference s (z a) (f y)) l (𝓝 (F y)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      by_cases hEq : ∀ i ∈ s, x i = x j
      · let n := s.card - 1
        have hcard : s.card = n+1 := by have := Finset.card_pos.mpr (show s.Nonempty from ⟨j,hj⟩); omega
        refine ⟨fun y => iteratedDeriv n (f y) (x j) / (n.factorial : ℝ),
          (hParam n (x j) (hx j)).div_const _, ?_⟩
        intro y hy
        refine tendsto_finiteNodeDividedDifference_of_coincident hOpen hConvex (f y) (hf y hy)
          s hcard l z (x j) (hx j) ?_ hStrict (hNodes.mono (fun a ha i _ => ha i))
        intro i hi
        rw [← hEq i hi]
        exact (continuous_apply i).tendsto x |>.comp hz
      · push Not at hEq
        obtain ⟨i, hi, hij⟩ := hEq
        obtain ⟨F, hF, hFT⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        obtain ⟨G, hG, hGT⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
        let d := x i - x j
        have hd : d ≠ 0 := sub_ne_zero.mpr hij
        have hdT : Tendsto (fun a => z a i - z a j) l (𝓝 d) :=
          ((continuous_apply i).tendsto x |>.comp hz).sub
            ((continuous_apply j).tendsto x |>.comp hz)
        refine ⟨fun y => (F y - G y) / d,
          (hF.sub hG).div_const _, fun y hy => ?_⟩
        apply (((hFT y hy).sub (hGT y hy)).div hdT hd).congr'
        filter_upwards [hStrict] with a ha
        exact (finiteNodeDividedDifference_eq_div_sub_erase s (z a) (f y) ha.injective.injOn
          hj hi (fun h => hij (congrArg x h.symm))).symm
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨fun _ => 0, continuousOn_const, fun _ _ => by
        simpa only [finiteNodeDividedDifference, Finset.sum_empty] using tendsto_const_nhds⟩

/-- The actual scalar Newton rows have continuous real confluent versions
through every weak collision pattern, using the scalar smoothness. -/
theorem ScalarTransitions.exists_continuousOn_confluentNewtonDensity
    {N : ℕ} {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : ∀ j, x j ∈ I.carrier) (i : Fin N) :
    ∃ F : ℝ → ℝ, ContinuousOn F I.carrier ∧ ∀ y ∈ I.carrier,
      Tendsto (fun a => newtonDividedDifferenceDensity p.density t a i y)
        (𝓝[{a | strictChamber I a}] x) (𝓝 (F y)) := by
  let F : ℝ × ℝ → ℝ := fun v => p.density t v.1 v.2
  have hSmooth (y : ℝ) (hy : y ∈ I.carrier) :
      ContDiffOn ℝ ∞ (fun u => F (u,y)) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun u hu => ⟨hu,hy⟩)
  have hParam (n : ℕ) (u : ℝ) (hu : u ∈ I.carrier) :
      ContinuousOn (fun y => iteratedDeriv n (fun v => F (v,y)) u) I.carrier := by
    have hc := contDiffOn_firstCoordinateDerivative (I.isOpen_carrier.prod I.isOpen_carrier)
      F (p.smooth t ht) n
    apply (hc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hu,hy⟩)).congr
    intro y hy
    exact (firstCoordinateDerivative_eq_iteratedDeriv I.isOpen_carrier I.isOpen_carrier
      F (p.smooth t ht) n u y hu hy).symm
  have hS : ∀ᶠ a in 𝓝[{a | strictChamber I a}] x, strictChamber I a := self_mem_nhdsWithin
  obtain ⟨g, hg, hT⟩ := exists_continuousOn_finiteNodeDividedDifference_limit
    I.isOpen_carrier I.convex_carrier (fun y u => F (u,y)) hSmooth hParam
    (𝓝[{a | strictChamber I a}] x) id x nhdsWithin_le_nhds
    (hS.mono fun _ ha => ha.2) (hS.mono fun _ ha => ha.1) hx (Finset.Iic i)
  refine ⟨g, hg, fun y hy => ?_⟩
  simpa only [id_eq, newtonDividedDifferenceDensity, newtonPrefixEvaluation_eq_finiteNodeDividedDifference]
    using hT y hy

end
end ExactSolIPS
