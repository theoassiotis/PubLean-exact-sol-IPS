module

public import InfiniteDyson.ConfigurationStandardBorel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Metrizable.Uniformity

/-! Compact containment and tightness for the vague configuration space. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped ENNReal BigOperators CompactlySupported

namespace InfiniteDyson

noncomputable section

/-- The vague topology is metrizable through its countable compact-test coordinates. -/
instance configuration_metrizableSpace : MetrizableSpace Configuration := by
  have h : Topology.IsInducing countCoordinates :=
    ⟨vagueTopology_eq_induced_countCoordinates⟩
  let : PseudoMetrizableSpace Configuration := h.pseudoMetrizableSpace
  infer_instance

namespace Configuration

local instance (ξ : Configuration) : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite

/-- Configurations of prescribed finite mass carried by a compact set form a compact sector. -/
theorem isCompact_fibre {A : Set ℝ} (hA : MeasurableSet A) (hAc : IsCompact A) (k : ℕ) :
    IsCompact (fibre A k) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let : CompactSpace (fibre A k) := Function.Surjective.compactSpace
    (continuous_fibreTuple A k) (surjective_fibreTuple hA k)
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- The closed windows used for deterministic count bounds. Their union is the real line. -/
def countWindow (n : ℕ) : Set ℝ := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

private def containmentShell (n : ℕ) : Set ℝ :=
  countWindow n \ Ioo (-(n : ℝ)) (n : ℝ)

private theorem isCompact_containmentShell (n : ℕ) : IsCompact (containmentShell n) :=
  isCompact_Icc.diff isOpen_Ioo

private theorem measurableSet_containmentShell (n : ℕ) : MeasurableSet (containmentShell n) :=
  (isCompact_containmentShell n).measurableSet

private theorem containmentShell_abs_ge {n : ℕ} {x : ℝ} (hx : x ∈ containmentShell n) :
    (n : ℝ) ≤ |x| := by
  exact le_of_not_gt (fun h => hx.2 (abs_lt.mp h))

private abbrev ShellCode (M : ℕ → ℕ) :=
  ∀ n : ℕ, Σ k : Fin (M n + 1), fibre (containmentShell n) k.val

private instance shellFibre_compact (n k : ℕ) : CompactSpace (fibre (containmentShell n) k) :=
  isCompact_iff_compactSpace.mp
    (isCompact_fibre (measurableSet_containmentShell n) (isCompact_containmentShell n) k)

private instance shellCode_compact (M : ℕ → ℕ) : CompactSpace (ShellCode M) := inferInstance

private def shellComponent {M : ℕ → ℕ} (x : ShellCode M) (n : ℕ) : Configuration :=
  (x n).2.val

private theorem continuous_shellComponent (M : ℕ → ℕ) (n : ℕ) :
    Continuous (fun x : ShellCode M => shellComponent x n) := by
  have hc : Continuous (fun y : Σ k : Fin (M n + 1), fibre (containmentShell n) k.val =>
      y.2.val) := continuous_sigma (fun _ => continuous_subtype_val)
  exact hc.comp (continuous_apply n)

private def shellMeasure {M : ℕ → ℕ} (x : ShellCode M) : Measure ℝ :=
  Measure.sum (fun n => (shellComponent x n).mass)

private theorem shellComponent_mass_zero {M : ℕ → ℕ} (x : ShellCode M)
    {A : Set ℝ} {m n : ℕ} (hA : A ⊆ countWindow m) (hn : m + 2 ≤ n) :
    (shellComponent x n).mass A = 0 := by
  apply measure_mono_null (t := (containmentShell n)ᶜ) ?_ (x n).2.property.1
  intro z hz hzs
  have hlow := containmentShell_abs_ge hzs
  have hupp : |z| ≤ (m : ℝ) + 1 := abs_le.mpr (hA hz)
  have hnm : (m : ℝ) + 2 ≤ n := by exact_mod_cast hn
  linarith

private theorem shellMeasure_apply_bounded {M : ℕ → ℕ} (x : ShellCode M)
    {A : Set ℝ} (hA : MeasurableSet A) {m : ℕ} (hAm : A ⊆ countWindow m) :
    shellMeasure x A = ∑ n ∈ Finset.range (m + 2), (shellComponent x n).mass A := by
  rw [shellMeasure, Measure.sum_apply _ hA]
  exact tsum_eq_sum fun n hn => shellComponent_mass_zero x hAm
    (by simpa only [Finset.mem_range, not_lt] using hn)

private theorem exists_countWindow_of_bounded {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∃ m : ℕ, A ⊆ countWindow m := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  obtain ⟨m, hm⟩ := exists_nat_gt R
  refine ⟨m, fun z hz => abs_le.mp ?_⟩
  have hzR : |z| ≤ R := by simpa only [Real.norm_eq_abs] using hR z hz
  exact hzR.trans (by linarith)

private theorem shellMeasure_naturalMass {M : ℕ → ℕ} (x : ShellCode M)
    (A : Set ℝ) (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ k : ℕ, shellMeasure x A = k := by
  obtain ⟨m, hm⟩ := exists_countWindow_of_bounded hAb
  choose k hk using fun n => (shellComponent x n).naturalMass A hA hAb
  refine ⟨∑ n ∈ Finset.range (m + 2), k n, ?_⟩
  rw [shellMeasure_apply_bounded x hA hm]
  simp_rw [hk]
  simp

private def assembleShells {M : ℕ → ℕ} (x : ShellCode M) : Configuration where
  mass := shellMeasure x
  locallyFinite := ⟨fun y => by
    refine ⟨Metric.closedBall y 1, Metric.closedBall_mem_nhds y zero_lt_one, ?_⟩
    obtain ⟨k, hk⟩ := shellMeasure_naturalMass x (Metric.closedBall y 1)
      measurableSet_closedBall Metric.isBounded_closedBall
    rw [hk]
    simp⟩
  integerOnCompacts A hA hc := shellMeasure_naturalMass x A hA
    (hc.isBounded.subset subset_closure)

private theorem integral_shellComponent_zero {M : ℕ → ℕ} (x : ShellCode M)
    (f : C_c(ℝ, ℝ)) {m n : ℕ} (hf : Function.support f ⊆ countWindow m)
    (hn : m + 2 ≤ n) : (∫ z, f z ∂(shellComponent x n).mass) = 0 := by
  apply integral_eq_zero_of_ae
  have ha : ∀ᵐ z ∂(shellComponent x n).mass, z ∈ containmentShell n :=
    ae_iff.mpr (x n).2.property.1
  filter_upwards [ha] with z hz
  by_contra hzf
  have hlow := containmentShell_abs_ge hz
  have hupp : |z| ≤ (m : ℝ) + 1 := abs_le.mpr (hf hzf)
  have hnm : (m : ℝ) + 2 ≤ n := by exact_mod_cast hn
  linarith

private theorem integral_assembleShells {M : ℕ → ℕ} (x : ShellCode M)
    (f : C_c(ℝ, ℝ)) {m : ℕ} (hf : Function.support f ⊆ countWindow m) :
    vagueTest f (assembleShells x) =
      ∑ n ∈ Finset.range (m + 2), vagueTest f (shellComponent x n) := by
  change (∫ z, f z ∂shellMeasure x) = _
  have hi : Integrable (fun z : ℝ => f z) (Measure.sum (fun n => (shellComponent x n).mass)) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      (μ := (assembleShells x).mass)
  rw [shellMeasure, integral_sum_measure hi]
  exact tsum_eq_sum fun n hn => integral_shellComponent_zero x f hf
    (by simpa only [Finset.mem_range, not_lt] using hn)

private theorem continuous_assembleShells (M : ℕ → ℕ) : Continuous (@assembleShells M) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  obtain ⟨m, hm⟩ := exists_countWindow_of_bounded
    (f.hasCompactSupport.isBounded.subset (subset_tsupport f))
  change Continuous (fun x : ShellCode M => vagueTest f (assembleShells x))
  simp_rw [integral_assembleShells _ f hm]
  exact continuous_finsetSum _ fun n _ =>
    (continuous_vagueTest f).comp (continuous_shellComponent M n)

private theorem iUnion_countWindow : (⋃ n, countWindow n) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n, hn⟩ := exists_nat_gt |z|
  exact mem_iUnion.mpr ⟨n, abs_le.mp (by linarith)⟩

private theorem disjointed_window_subset_shell (n : ℕ) :
    disjointed countWindow n ⊆ containmentShell n := by
  intro z hz
  refine ⟨disjointed_subset countWindow n hz, ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [disjointed_eq_inter_compl] at hz
    intro hi
    have hnot : z ∉ countWindow n :=
      mem_iInter.mp (mem_iInter.mp hz.2 n) (Nat.lt_succ_self n)
    apply hnot
    have hi' : z ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      simpa only [Nat.cast_succ] using hi
    exact ⟨hi'.1.le, hi'.2.le⟩

private def encodeShells {M : ℕ → ℕ} (ξ : Configuration)
    (hξ : ∀ n, ξ.mass (countWindow n) ≤ (M n : ℝ≥0∞)) : ShellCode M := by
  classical
  intro n
  let D := disjointed countWindow n
  have hD : MeasurableSet D := MeasurableSet.disjointed (fun _ => measurableSet_Icc) n
  have hDb : Bornology.IsBounded D :=
    (Metric.isBounded_Icc _ _).subset (disjointed_subset countWindow n)
  have hcount : (ξ.count D : ℝ≥0∞) ≤ (M n : ℝ≥0∞) := by
    rw [← ξ.measure_eq_count hD hDb]
    exact (measure_mono (disjointed_subset countWindow n)).trans (hξ n)
  refine ⟨⟨ξ.count D, Nat.lt_succ_of_le (by exact_mod_cast hcount)⟩,
    ξ.restrict D hD, ?_, ?_⟩
  · change ξ.mass.restrict D (containmentShell n)ᶜ = 0
    rw [Measure.restrict_apply (measurableSet_containmentShell n).compl]
    have hdis : (containmentShell n)ᶜ ∩ D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hzd⟩
      exact hz (disjointed_window_subset_shell n hzd)
    rw [hdis, measure_empty]
  · change ξ.mass.restrict D (containmentShell n) = _
    rw [Measure.restrict_apply (measurableSet_containmentShell n),
      inter_eq_right.mpr (disjointed_window_subset_shell n)]
    exact ξ.measure_eq_count hD hDb

private theorem assembleShells_encodeShells {M : ℕ → ℕ} (ξ : Configuration)
    (hξ : ∀ n, ξ.mass (countWindow n) ≤ (M n : ℝ≥0∞)) :
    assembleShells (encodeShells ξ hξ) = ξ := by
  apply ext_mass
  change Measure.sum (fun n => ξ.mass.restrict (disjointed countWindow n)) = ξ.mass
  rw [← Measure.restrict_iUnion (disjoint_disjointed countWindow)
    (fun n => MeasurableSet.disjointed (fun _ => measurableSet_Icc) n),
    iUnion_disjointed, iUnion_countWindow, Measure.restrict_univ]

/-- Uniform deterministic local count bounds place a configuration family inside a compact set. -/
theorem exists_isCompact_superset_of_counts_le (A : Set Configuration) (M : ℕ → ℕ)
    (hA : ∀ ξ ∈ A, ∀ n, ξ.mass (countWindow n) ≤ (M n : ℝ≥0∞)) :
    ∃ K : Set Configuration, IsCompact K ∧ A ⊆ K := by
  refine ⟨range (@assembleShells M), isCompact_range (continuous_assembleShells M), ?_⟩
  intro ξ hξ
  exact ⟨encodeShells ξ (hA ξ hξ), assembleShells_encodeShells ξ (hA ξ hξ)⟩

/-- A family with uniform deterministic counts in each exhausting window has compact closure. -/
theorem isCompact_closure_of_counts_le (A : Set Configuration) (M : ℕ → ℕ)
    (hA : ∀ ξ ∈ A, ∀ n, ξ.mass (countWindow n) ≤ (M n : ℝ≥0∞)) :
    IsCompact (closure A) := by
  obtain ⟨K, hK, hAK⟩ := exists_isCompact_superset_of_counts_le A M hA
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hAK hK.isClosed)

/-- Uniform finite expected counts give a common compact set with arbitrarily small
mass outside it. The proof uses Markov's inequality and a countable union bound. -/
theorem exists_isCompact_measure_compl_le_of_countWindow_bound
    {ι : Type*} (P : ι → Measure Configuration) (B : ℕ → ℝ≥0∞)
    (hB : ∀ n, B n < ⊤)
    (hInt : ∀ i n, (∫⁻ ξ, ξ.mass (countWindow n) ∂P i) ≤ B n)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Configuration, IsCompact K ∧ ∀ i, P i Kᶜ ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne' B
    (fun n => (hB n).ne)
  choose M hM using fun n => ENNReal.exists_nat_gt
    (ENNReal.inv_ne_top.mpr (ENNReal.coe_pos.mpr (hδ n)).ne')
  let A : Set Configuration := {ξ | ∀ n, ξ.mass (countWindow n) ≤ (M n : ℝ≥0∞)}
  obtain ⟨K, hK, hAK⟩ := exists_isCompact_superset_of_counts_le A M (fun _ h => h)
  refine ⟨K, hK, fun i => ?_⟩
  have hcover : Kᶜ ⊆ ⋃ n, {ξ : Configuration | (M n : ℝ≥0∞) ≤ ξ.mass (countWindow n)} := by
    intro ξ hξ
    have hn : ∃ n, (M n : ℝ≥0∞) < ξ.mass (countWindow n) := by
      by_contra! h
      exact hξ (hAK h)
    obtain ⟨n, hn⟩ := hn
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hEach (n : ℕ) :
      P i {ξ : Configuration | (M n : ℝ≥0∞) ≤ ξ.mass (countWindow n)} ≤
        B n * (δ n : ℝ≥0∞) := by
    have hMzero : (M n : ℝ≥0∞) ≠ 0 :=
      ne_of_gt ((ENNReal.inv_pos.mpr ENNReal.coe_ne_top).trans (hM n))
    have hmark := meas_ge_le_lintegral_div (μ := P i)
      (measurable_configuration_mass_apply (A := countWindow n) measurableSet_Icc).aemeasurable
      hMzero (ENNReal.natCast_ne_top (M n))
    apply hmark.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul' (hInt i n) (ENNReal.inv_le_iff_inv_le.mpr (hM n).le)
  exact ((measure_mono hcover).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum hEach))).trans hδsum.le

/-- Uniform finite bounds on expected local particle counts make the law family tight
for the vague topology. No extra moment or compactness premise is assumed. -/
theorem isTightMeasureSet_of_countWindow_lintegral_bound
    {ι : Type*} (P : ι → Measure Configuration) (B : ℕ → ℝ≥0∞)
    (hB : ∀ n, B n < ⊤)
    (hInt : ∀ i n, (∫⁻ ξ, ξ.mass (countWindow n) ∂P i) ≤ B n) :
    IsTightMeasureSet (range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hPK⟩ :=
    exists_isCompact_measure_compl_le_of_countWindow_bound P B hB hInt hε
  refine ⟨K, hK, ?_⟩
  rintro μ ⟨i, rfl⟩
  exact hPK i

end Configuration
end
end InfiniteDyson
