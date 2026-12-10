module

public import InfiniteDyson.ConfigurationTightness
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.List.Sort

/-! Compact support control for the fixed-cardinality vague convergence in
Assiotis–Li, Proposition 2.21. -/

@[expose] public section

open Filter Set MeasureTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported Classical

namespace InfiniteDyson.Configuration

noncomputable section

/-- Under vague convergence with a fixed finite total mass, no atom can
escape a single compact spatial interval, including with multiplicity. -/
theorem exists_common_compact_fibre_of_fixed_cardinality
    {ι : Type*} {l : Filter ι} {ξs : ι → Configuration} {ξ : Configuration} {n : ℕ}
    (h : Tendsto ξs l (𝓝 ξ)) (hξ : HasCardinality ξ n)
    (hs : ∀ᶠ k in l, HasCardinality (ξs k) n) :
    ∃ A : Set ℝ, IsCompact A ∧ ξ ∈ fibre A n ∧ ∀ᶠ k in l, ξs k ∈ fibre A n := by
  have hUniv : ξ ∈ Inside univ := by simp [Inside]
  have hsupp := ξ.finite_support_of_inside MeasurableSet.univ hUniv hξ
  obtain ⟨R, _, hRad⟩ := hsupp.isBounded.exists_pos_norm_lt
  let D : Set ℝ := Metric.closedBall 0 R
  let A : Set ℝ := Metric.cthickening 1 D
  have hD : IsCompact D := isCompact_closedBall _ _
  have hA : IsCompact A := hD.cthickening
  have hDA : D ⊆ A := Metric.self_subset_cthickening _
  have hDfull : ξ ∈ Inside D := by
    have hsD : ξ.mass.support ⊆ D := by
      intro x hx
      change dist x 0 ≤ R
      simpa only [dist_zero_right] using (hRad x hx).le
    exact measure_mono_null (compl_subset_compl.mpr hsD) Measure.measure_compl_support
  have hξA : ξ ∈ Inside A :=
    measure_mono_null (compl_subset_compl.mpr hDA) hDfull
  have hξn : ξ.mass A = n := by
    rw [← add_zero (ξ.mass A), ← show ξ.mass Aᶜ = 0 from hξA,
      measure_add_measure_compl hA.measurableSet]
    exact hξ
  let g : ℝ → ℝ≥0 := thickenedIndicator zero_lt_one D
  have hgContinuous : Continuous (fun x => (g x : ℝ)) :=
    NNReal.continuous_coe.comp (thickenedIndicator zero_lt_one D).continuous
  have hgZero {x : ℝ} (hx : x ∉ A) : g x = 0 := by
    exact thickenedIndicator_zero zero_lt_one D (fun hy =>
      hx (Metric.thickening_subset_cthickening 1 D hy))
  have hgCompact : HasCompactSupport (fun x => (g x : ℝ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hA
    intro x hx
    by_contra hn
    exact hx (by simp [hgZero hn])
  let f : C_c(ℝ, ℝ) := ⟨⟨fun x => (g x : ℝ), hgContinuous⟩, hgCompact⟩
  have hf1 {x : ℝ} (hx : x ∈ D) : f x = 1 := by
    change (thickenedIndicator zero_lt_one D x : ℝ) = 1
    rw [thickenedIndicator_one _ _ hx]
    simp
  have htest : vagueTest f ξ = n := by
    have he : (fun x => f x) =ᵐ[ξ.mass] fun _ => (1 : ℝ) :=
      (ae_iff.2 (show ξ.mass {x | ¬ f x = 1} = 0 from
        measure_mono_null (fun x hx hxd => hx (hf1 hxd)) hDfull))
    rw [vagueTest, integral_congr_ae he, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      show ξ.mass univ = n from hξ]
    rfl
  have htestLim : Tendsto (vagueTest f ∘ ξs) l (𝓝 (n : ℝ)) := by
    simpa only [htest] using ((continuous_vagueTest f).tendsto ξ).comp h
  have htestEventually := htestLim.eventually (Ioi_mem_nhds (by linarith : (n : ℝ) - 1 < n))
  refine ⟨A, hA, ⟨hξA, hξn⟩, ?_⟩
  filter_upwards [hs, htestEventually] with k hk hkTest
  obtain ⟨m, hm⟩ := (ξs k).naturalMass A hA.measurableSet hA.isBounded
  have hmle : m ≤ n := by
    have hmle := measure_mono (μ := (ξs k).mass) (subset_univ A)
    rw [hm, show (ξs k).mass univ = n from hk] at hmle
    exact_mod_cast hmle
  have hintle : vagueTest f (ξs k) ≤ (m : ℝ) := by
    let : IsLocallyFiniteMeasure (ξs k).mass := (ξs k).locallyFinite
    let : IsFiniteMeasure (ξs k).mass := ⟨by
      rw [show (ξs k).mass univ = n from hk]
      exact ENNReal.natCast_lt_top n⟩
    have hInt : Integrable f (ξs k).mass := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hi : Integrable (A.indicator (fun _ : ℝ => (1 : ℝ))) (ξs k).mass :=
      (integrable_const _).indicator hA.measurableSet
    have hh : (fun x => f x) ≤ A.indicator (fun _ : ℝ => (1 : ℝ)) := by
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact_mod_cast (thickenedIndicator_le_one zero_lt_one D x)
      · rw [indicator_of_notMem hx]
        change (g x : ℝ) ≤ 0
        rw [hgZero hx]
        simp
    have H := integral_mono hInt hi hh
    rw [integral_indicator hA.measurableSet, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply_univ, hm] at H
    exact_mod_cast H
  have hmn : m = n := by
    by_contra hne
    have hlt : m < n := lt_of_le_of_ne hmle hne
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have hntest : (n : ℝ) - 1 < vagueTest f (ξs k) := hkTest
    linarith
  have hξsn : (ξs k).mass A = n := by rw [hm, hmn]
  refine ⟨?_, hξsn⟩
  change (ξs k).mass Aᶜ = 0
  have hadd := measure_add_measure_compl (μ := (ξs k).mass) hA.measurableSet
  have he : (n : ℝ≥0∞) + (ξs k).mass Aᶜ = (n : ℝ≥0∞) + 0 := by
    simpa only [hξsn, show (ξs k).mass univ = n from hk, add_zero] using hadd
  exact (ENNReal.add_left_inj (ENNReal.natCast_ne_top n)).mp (by simpa only [add_comm] using he)

theorem hasCardinality_ofTuple {n : ℕ} (x : Fin n → ℝ) : HasCardinality (ofTuple x) n := by
  change (∑ i, Measure.dirac (x i)) univ = _
  simp [Measure.finsetSum_apply]

theorem ofTuple_mem_of_inside {n : ℕ} {x : Fin n → ℝ} {A : Set ℝ}
    (h : ofTuple x ∈ Inside A) (i : Fin n) : x i ∈ A := by
  by_contra hi
  change (∑ j, Measure.dirac (x j)) Aᶜ = 0 at h
  rw [Measure.finsetSum_apply] at h
  have he : (Measure.dirac (x i)) Aᶜ = 1 :=
    Measure.dirac_apply_of_mem (show x i ∈ Aᶜ from hi)
  have hle := Finset.single_le_sum (f := fun j => (Measure.dirac (x j)) Aᶜ)
    (fun _ _ => zero_le) (Finset.mem_univ i)
  rw [he, h] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

theorem ofTuple_mass_eq_card {n : ℕ} (x : Fin n → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (ofTuple x).mass A = ↑(Finset.univ.filter (fun i => x i ∈ A)).card := by
  classical
  change (∑ i, Measure.dirac (x i)) A = _
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hA, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ A <;> simp [Set.indicator, hi]

theorem simple_ofTuple_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    (ofTuple x).Simple := by
  classical
  intro r
  rw [ofTuple_mass_eq_card x (measurableSet_singleton r)]
  have h : (Finset.univ.filter (fun i => x i ∈ ({r} : Set ℝ))).card ≤ 1 := by
    apply Finset.card_le_one_iff.2
    intro i j hi hj
    apply hx
    exact (mem_singleton_iff.mp (Finset.mem_filter.mp hi).2).trans
      (mem_singleton_iff.mp (Finset.mem_filter.mp hj).2).symm
  exact_mod_cast h

/-- Ordered real tuples are uniquely determined by their counting configurations,
with repeated entries retained. -/
theorem ofTuple_inj_of_monotone {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (h : ofTuple x = ofTuple y) : x = y := by
  classical
  have hnot {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b)
      (he : ofTuple a = ofTuple b) (i : Fin n) : ¬a i < b i := by
    intro hab
    have hcount := congrArg (fun ξ : Configuration => ξ.mass (Iic (a i))) he
    rw [ofTuple_mass_eq_card a measurableSet_Iic, ofTuple_mass_eq_card b measurableSet_Iic] at hcount
    have hn : (Finset.univ.filter (fun j => a j ≤ a i)).card =
        (Finset.univ.filter (fun j => b j ≤ a i)).card := by exact_mod_cast hcount
    have haCnt := Finset.card_le_card (s := Finset.Iic i)
      (t := Finset.univ.filter (fun j => a j ≤ a i)) (by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha (Finset.mem_Iic.mp hj)⟩)
    have hbCnt := Finset.card_le_card (s := Finset.univ.filter (fun j => b j ≤ a i))
      (t := Finset.Iio i) (by
        intro j hj
        apply Finset.mem_Iio.mpr
        by_contra! hji
        exact (not_le_of_gt hab) ((hb hji).trans (Finset.mem_filter.mp hj).2))
    rw [Fin.card_Iic] at haCnt
    rw [Fin.card_Iio] at hbCnt
    omega
  funext i
  exact le_antisymm (le_of_not_gt (hnot hy hx h.symm i)) (le_of_not_gt (hnot hx hy h i))

/-- Vague convergence between fixed-length ordered tuples implies coordinatewise
convergence, including at a tuple with repeated roots. -/
theorem tendsto_monotoneTuple_of_vague {ι : Type*} {l : Filter ι} {n : ℕ}
    {xs : ι → Fin n → ℝ} {x : Fin n → ℝ} (hx : Monotone x)
    (hxs : ∀ᶠ k in l, Monotone (xs k))
    (h : Tendsto (fun k => ofTuple (xs k)) l (𝓝 (ofTuple x))) :
    Tendsto xs l (𝓝 x) := by
  classical
  obtain ⟨A, hA, hxf, hAll⟩ := exists_common_compact_fibre_of_fixed_cardinality h
    (hasCardinality_ofTuple x) (Eventually.of_forall fun k => hasCardinality_ofTuple (xs k))
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let M : Set (Fin n → A) := {y | Monotone (fun i => (y i : ℝ))}
  let vals (y : Fin n → A) (i : Fin n) : ℝ := y i
  have hcVals : Continuous vals :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hM : IsClosed M := isClosed_monotone.preimage hcVals
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM.isCompact
  let g : M → Configuration := fun z => ofTuple (vals z.1)
  have hg : Continuous g := (continuous_ofTuple n).comp (hcVals.comp continuous_subtype_val)
  have hginj : Function.Injective g := by
    intro a b hab
    have he := ofTuple_inj_of_monotone a.2 b.2 hab
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun he i))
  have hemb : IsEmbedding g := (hg.isClosedEmbedding hginj).isEmbedding
  let z : M := ⟨fun i => ⟨x i, ofTuple_mem_of_inside hxf.1 i⟩, hx⟩
  let zs (k : ι) : M :=
    if hk : ofTuple (xs k) ∈ fibre A n ∧ Monotone (xs k) then
      ⟨fun i => ⟨xs k i, ofTuple_mem_of_inside hk.1.1 i⟩, hk.2⟩
    else z
  have hEq : ∀ᶠ k in l, vals (zs k).1 = xs k := by
    filter_upwards [hAll, hxs] with k hk hm
    have hk' : ofTuple (xs k) ∈ fibre A n ∧ Monotone (xs k) := ⟨hk, hm⟩
    simp only [zs, dite_eq_left hk']
    rfl
  have hzs : Tendsto zs l (𝓝 z) := by
    apply hemb.tendsto_nhds_iff.mpr
    change Tendsto (fun k => ofTuple (vals (zs k).1)) l (𝓝 (ofTuple x))
    exact h.congr' (hEq.mono fun k hk => congrArg ofTuple hk.symm)
  have ht := ((hcVals.comp continuous_subtype_val).tendsto z).comp hzs
  exact ht.congr' hEq

/-- Every finite configuration has an ordered tuple representation, including
when initial positions have multiplicities. -/
theorem exists_monotoneTuple_of_hasCardinality {ξ : Configuration} {n : ℕ}
    (hξ : HasCardinality ξ n) : ∃ x : Fin n → ℝ, Monotone x ∧ ofTuple x = ξ := by
  classical
  have hf : ξ ∈ fibre (univ : Set ℝ) n := ⟨by simp [Inside], hξ⟩
  obtain ⟨a, ha⟩ := exists_tuple_of_mem_fibre MeasurableSet.univ hf
  let x : Fin n → ℝ := fun i => a i
  let l := List.ofFn x
  let m : Multiset ℝ := l
  let s := m.sort (· ≤ ·)
  have hlen : s.length = n := by simp [s, m, l]
  let y (i : Fin n) := s.get (Fin.cast hlen.symm i)
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    have hsort : s.SortedLE := (Multiset.pairwise_sort m (· ≤ ·)).sortedLE
    exact hsort.monotone_get (by exact hij)
  · have hs : List.ofFn y = s := by
      apply List.ext_get
      · exact (List.length_ofFn).trans hlen.symm
      · intro i h₁ h₂
        simp [y]
    have hp : s.Perm l := Multiset.coe_eq_coe.mp (Multiset.sort_eq m (· ≤ ·))
    trans ofTuple x
    · apply ext_mass
      change (∑ i, Measure.dirac (y i)) = ∑ i, Measure.dirac (x i)
      have hsum := (hp.map Measure.dirac).sum_eq
      rw [← hs] at hsum
      simpa only [l, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum
    · exact ha

/-- Actual ordered representatives of finite configurations with fixed count
converge under the vague topology. -/
theorem exists_tendsto_monotoneTuples_of_fixed_cardinality
    {ι : Type*} {l : Filter ι} {ξs : ι → Configuration} {ξ : Configuration} {n : ℕ}
    (h : Tendsto ξs l (𝓝 ξ)) (hξ : HasCardinality ξ n)
    (hs : ∀ k, HasCardinality (ξs k) n) :
    ∃ x : Fin n → ℝ, ∃ xs : ι → Fin n → ℝ,
      Monotone x ∧ ofTuple x = ξ ∧
      (∀ k, Monotone (xs k) ∧ ofTuple (xs k) = ξs k) ∧ Tendsto xs l (𝓝 x) := by
  obtain ⟨x, hx, he⟩ := exists_monotoneTuple_of_hasCardinality hξ
  choose xs hxs hEq using fun k => exists_monotoneTuple_of_hasCardinality (hs k)
  refine ⟨x, xs, hx, he, fun k => ⟨hxs k, hEq k⟩, ?_⟩
  exact tendsto_monotoneTuple_of_vague hx (Eventually.of_forall hxs) (by simpa only [hEq, he])

/-- The fixed-mass simple approximants required in the finite entrance clause
exist for every finite configuration, with arbitrary initial multiplicities. -/
theorem exists_simple_approximation_of_hasCardinality {ξ : Configuration} {n : ℕ}
    (hξ : HasCardinality ξ n) :
    ∃ ξs : ℕ → Configuration, (∀ k, HasCardinality (ξs k) n ∧ (ξs k).Simple) ∧
      Tendsto ξs atTop (𝓝 ξ) := by
  obtain ⟨x, hx, he⟩ := exists_monotoneTuple_of_hasCardinality hξ
  let y (k : ℕ) (i : Fin n) := x i + (i.val : ℝ) / ((k : ℝ) + 1)
  have hy (k : ℕ) : StrictMono (y k) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt (hx hij.le)
      ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hij))
  refine ⟨fun k => ofTuple (y k), fun k => ⟨hasCardinality_ofTuple _, simple_ofTuple_of_injective (hy k).injective⟩, ?_⟩
  have hlim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hnum : Tendsto (fun _ : ℕ => (i.val : ℝ)) atTop (𝓝 (i.val : ℝ)) := tendsto_const_nhds
    have hbase : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)) := tendsto_const_nhds
    simpa only [y, add_zero] using hbase.add (hnum.div_atTop hk)
  rw [← he]
  change Tendsto (ofTuple ∘ y) atTop (𝓝 (ofTuple x))
  exact ((continuous_ofTuple n).tendsto x).comp hlim

end
end InfiniteDyson.Configuration
