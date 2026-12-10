module

public import InterlacingDiffusions.Stochastic.FellerOneWallMean
public import InterlacingDiffusions.Stochastic.ScalarOneWallMaximal

/-! A selected regular reflecting wall contributes no regulator term to
the wall-anchored Feller test. Divergence of the source opposite-end test
then rules out the actual opposite lifetime for every deterministic start. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

namespace ScalarOneWallExhaustion

variable {I : Set ℝ} {isLower : Bool} {w : ℝ} {a b : ℝ → ℝ}
    (E : ScalarOneWallExhaustion I isLower w) (R : ScalarDiffusionRegularOn a b I)
include E R

private theorem actual_side_of_mem (hWall : w ∉ I) {z : ℝ} (hz : z ∈ I) :
    if isLower then w < z else z < w := by
  have hD := E.cutoff_mem 0
  have hGap := E.wall_gap 0
  cases isLower
  · change z < w
    by_contra! h
    exact hWall (R.ordConnected.out hD hz ⟨hGap.le,h⟩)
  · change w < z
    by_contra! h
    exact hWall (R.ordConnected.out hz hD ⟨h,hGap.le⟩)

/-- Reindex the artificial charts past both interior anchors. On this
cofinal sequence the original wall-anchored potential diverges
when the opposite Feller test is assumed infinite. -/
theorem exists_cofinal_fellerPotential_tendsto (D : ScalarRegularEndpointLimits a b I w)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ (∀ n, c ∈ Icc (E.lower (j n)) (E.upper (j n))) ∧
      Tendsto (fun n => scalarFellerPotential a b c k w (E.cutoff (j n))) atTop atTop := by
  obtain ⟨M,hM⟩ := E.covers c hc
  obtain ⟨N,hN⟩ := E.covers q hq
  obtain ⟨K⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hq
  let J := max M N
  let j (n : ℕ) := n + J
  have hj : Tendsto j atTop atTop := (tendsto_add_atTop_iff_nat J).mpr tendsto_id
  have hnM (n : ℕ) : M ≤ j n := (le_max_left _ _).trans (Nat.le_add_left J n)
  have hnN (n : ℕ) : N ≤ j n := (le_max_right _ _).trans (Nat.le_add_left J n)
  have hmono : Monotone j := fun _ _ h => Nat.add_le_add_right h J
  have hcSide := E.actual_side_of_mem R D.endpoint_outside hc
  have hqSide := E.actual_side_of_mem R D.endpoint_outside hq
  refine ⟨j,hj,?_,?_⟩
  · intro n
    have hOrd := E.ordered M (j n) (hnM n)
    cases isLower
    · exact ⟨hOrd.trans hM.le,hcSide.le⟩
    · exact ⟨hcSide.le,hM.le.trans hOrd⟩
  cases isLower
  · have hStrict (n : ℕ) : E.cutoff (j n) < q :=
      (E.ordered N (j n) (hnN n)).trans_lt hN
    let A : ScalarInteriorExhaustion I q := {
      lower := fun n => E.cutoff (j n)
      upper := K.upper
      lower_antitone := fun _ _ h => E.ordered _ _ (hmono h)
      upper_monotone := K.upper_monotone
      lower_initial := hStrict
      upper_initial := K.upper_initial
      inside := fun n => R.ordConnected.out (E.cutoff_mem _) (K.inside n
        ⟨((K.lower_initial n).trans (K.upper_initial n)).le,le_rfl⟩)
      covers := by
        intro z hz
        obtain ⟨m,hm⟩ := E.covers z hz
        obtain ⟨n,hn⟩ := K.covers z hz
        let p := max m n
        have hp : m ≤ j p := (le_max_left _ _).trans (Nat.le_add_right p J)
        exact ⟨p,(E.ordered m (j p) hp).trans_lt hm, hn.2.trans_le (K.upper_monotone (le_max_right _ _))⟩ }
    have hDiv : Tendsto (fun n => scalarFellerPotential a b c k q (E.cutoff (j n))) atTop atTop :=
      A.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R hc hk hq hSigma
    apply tendsto_atTop_mono (fun n => ?_) hDiv
    obtain ⟨B⟩ := E.exists_twoRegularExtension_of_bcPlus R D (j n)
    have hcI : c ∈ Icc (E.lower (j n)) (E.upper (j n)) :=
      ⟨(E.ordered M _ (hnM n)).trans hM.le,hcSide.le⟩
    have hqI : q ∈ Icc (E.lower (j n)) (E.upper (j n)) := ⟨(hStrict n).le,hqSide.le⟩
    have hwI : w ∈ Icc (E.lower (j n)) (E.upper (j n)) := ⟨(E.lower_lt_upper (j n)).le,le_rfl⟩
    have hZI : E.cutoff (j n) ∈ Icc (E.lower (j n)) (E.upper (j n)) :=
      ⟨le_rfl,(E.lower_lt_upper (j n)).le⟩
    have hcmp := (B.regular.fellerPotential_mono_anchor_opposite (mem_univ c) hk
      (mem_univ q) (mem_univ w) (mem_univ (E.cutoff (j n))) hqSide.le).2 (hStrict n).le
    rw [B.fellerPotential_eq hcI hqI hZI,B.fellerPotential_eq hcI hwI hZI] at hcmp
    exact hcmp
  · have hStrict (n : ℕ) : q < E.cutoff (j n) :=
      hN.trans_le (E.ordered N (j n) (hnN n))
    let A : ScalarInteriorExhaustion I q := {
      lower := K.lower
      upper := fun n => E.cutoff (j n)
      lower_antitone := K.lower_antitone
      upper_monotone := fun _ _ h => E.ordered _ _ (hmono h)
      lower_initial := K.lower_initial
      upper_initial := hStrict
      inside := fun n => R.ordConnected.out (K.inside n
        ⟨le_rfl,((K.lower_initial n).trans (K.upper_initial n)).le⟩) (E.cutoff_mem _)
      covers := by
        intro z hz
        obtain ⟨m,hm⟩ := E.covers z hz
        obtain ⟨n,hn⟩ := K.covers z hz
        let p := max m n
        have hp : m ≤ j p := (le_max_left _ _).trans (Nat.le_add_right p J)
        exact ⟨p,(K.lower_antitone (le_max_right _ _)).trans_lt hn.1, hm.trans_le (E.ordered m (j p) hp)⟩ }
    have hDiv : Tendsto (fun n => scalarFellerPotential a b c k q (E.cutoff (j n))) atTop atTop :=
      A.fellerPotential_upper_tendsto_of_upperSigma_eq_top R hc hk hq hSigma
    apply tendsto_atTop_mono (fun n => ?_) hDiv
    obtain ⟨B⟩ := E.exists_twoRegularExtension_of_bcPlus R D (j n)
    have hcI : c ∈ Icc (E.lower (j n)) (E.upper (j n)) :=
      ⟨hcSide.le,hM.le.trans (E.ordered M _ (hnM n))⟩
    have hqI : q ∈ Icc (E.lower (j n)) (E.upper (j n)) := ⟨hqSide.le,(hStrict n).le⟩
    have hwI : w ∈ Icc (E.lower (j n)) (E.upper (j n)) := ⟨le_rfl,(E.lower_lt_upper (j n)).le⟩
    have hZI : E.cutoff (j n) ∈ Icc (E.lower (j n)) (E.upper (j n)) :=
      ⟨(E.lower_lt_upper (j n)).le,le_rfl⟩
    have hcmp := (B.regular.fellerPotential_mono_anchor_opposite (mem_univ c) hk
      (mem_univ w) (mem_univ q) (mem_univ (E.cutoff (j n))) hqSide.le).1 (hStrict n).le
    rw [B.fellerPotential_eq hcI hqI hZI,B.fellerPotential_eq hcI hwI hZI] at hcmp
    exact hcmp

end ScalarOneWallExhaustion

namespace Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))

/-- The genuine one-wall reflected lifetime is infinite when the
opposite physical endpoint is inaccessible by its exact Feller test. -/
theorem lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) :
    ∀ᵐ ω ∂P, F.lifetime ω = ⊤ := by
  obtain ⟨j,hj,hcChart,hDiv⟩ := E.exists_cofinal_fellerPotential_tendsto R D hc hk hq hSigma
  have hPos (T : ℝ≥0) (n : ℕ) : 0 ≤ᵐ[P] F.fellerStoppedTest c k T (j n) := by
    obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D (j n)
    have hw : wall ∈ Icc (E.lower (j n)) (E.upper (j n)) := by
      cases isLower
      · exact ⟨(E.lower_lt_upper (j n)).le,le_rfl⟩
      · exact ⟨le_rfl,(E.lower_lt_upper (j n)).le⟩
    filter_upwards [F.path_mem_prefix,F.path_push_prefix] with ω hm hp
    let t := min T (F.clock (j n) ω)
    have hz := hm (j n) t (min_le_right _ _)
    change 0 ≤ scalarFellerPotential a b c k wall ((F.compact (j n)).path ω t)
    rw [← (hp (j n) t (min_le_right _ _)).1, ← A.fellerPotential_eq (hcChart n) hw hz]
    exact A.regular.fellerPotential_nonneg (mem_univ c) hk (mem_univ wall) (mem_univ _)
  have hNot := ae_all_iff.mpr (fun K : ℕ =>
    let T := scalarInteriorHorizon K
    let M := scalarFellerPotential a b c k wall x + (T : ℝ)
    ae_not_tendsto_atTop_of_nonnegative_bounded_means (fun n => F.fellerStoppedTest c k T (j n))
      (fun n => (F.fellerStoppedTest_mean_of_bcPlus R D hk T (j n) (hcChart n)).1)
      (hPos T) M (fun n => (F.fellerStoppedTest_mean_of_bcPlus R D hk T (j n) (hcChart n)).2))
  filter_upwards [hNot, F.finite_lifetime_compact_escape, F.path_push_prefix] with ω hNot hEscape hPrefix
  by_contra hn
  obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain ⟨K,hK⟩ := scalarInteriorHorizon_covers L
  apply hNot K
  apply hDiv.congr'
  filter_upwards [hj.eventually (hEscape L hL.symm ∅ isCompact_empty (empty_subset _))] with n hn
  have he := (hPrefix (j n) (F.clock (j n) ω) le_rfl).1
  rw [fellerStoppedTest, min_eq_right (hn.1.trans hK).le, ← he, hn.2.1]

end Stochastic.ScalarOneWallFamily
end InterlacingDiffusions
