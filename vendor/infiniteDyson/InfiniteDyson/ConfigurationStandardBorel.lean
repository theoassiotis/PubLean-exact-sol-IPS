module

public import InfiniteDyson.ConfigurationBorel
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Standard Borel coding of the configuration space, by compatible
finite configurations on compact boxes. The finite-support and coding arguments
are narrow ports from SineBetaDLR. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped ENNReal BigOperators CompactlySupported

namespace InfiniteDyson.Configuration
noncomputable section

local instance (ξ : Configuration) : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite

@[ext] theorem ext_mass {ξ η : Configuration} (h : ξ.mass = η.mass) : ξ = η := by
  cases ξ
  cases η
  cases h
  rfl

/-- The compact-closure condition supplies natural mass on every bounded Borel set. -/
theorem naturalMass (ξ : Configuration) (A : Set ℝ) (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) : ∃ n : ℕ, ξ.mass A = n :=
  ξ.integerOnCompacts A hA (Metric.isCompact_of_isClosed_isBounded isClosed_closure hAb.closure)

def count (ξ : Configuration) (A : Set ℝ) : ℕ := ⌊(ξ.mass A).toReal⌋₊

theorem measure_eq_count (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) : ξ.mass A = ξ.count A := by
  obtain ⟨n, hn⟩ := ξ.naturalMass A hA hAb
  simp [count, hn]

def Inside (A : Set ℝ) : Set Configuration := {ξ | ξ.mass Aᶜ = 0}

def fibre (A : Set ℝ) (n : ℕ) : Set Configuration :=
  {ξ | ξ ∈ Inside A ∧ ξ.mass A = n}

/-- Restriction preserves the locally finite integer-valued configuration type. -/
def restrict (ξ : Configuration) (A : Set ℝ) (hA : MeasurableSet A) : Configuration where
  mass := ξ.mass.restrict A
  locallyFinite := inferInstance
  integerOnCompacts B hB hBc := by
    rw [Measure.restrict_apply hB]
    exact ξ.naturalMass (B ∩ A) (hB.inter hA)
      (hBc.isBounded.subset (inter_subset_left.trans subset_closure))

theorem measurable_restrict {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ξ : Configuration => ξ.restrict A hA) := by
  apply measurable_configuration_iff_evaluations.mpr
  intro B hB
  simpa only [restrict, Measure.restrict_apply hB] using
    measurable_configuration_mass_apply (hB.inter hA)

theorem measurable_count {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ξ : Configuration => ξ.count A) :=
  (measurable_configuration_mass_apply hA).ennreal_toReal.nat_floor

theorem restrict_inside (ξ : Configuration) {A : Set ℝ} (hA : MeasurableSet A) :
    ξ.restrict A hA ∈ Inside A := by
  simp [Inside, restrict, Measure.restrict_apply hA.compl]

theorem restrict_fibre (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ξ.restrict A hA ∈ fibre A (ξ.count A) := by
  refine ⟨ξ.restrict_inside hA, ?_⟩
  change ξ.mass.restrict A A = _
  rw [Measure.restrict_apply_self]
  exact ξ.measure_eq_count hA hAb

/-- A finite tuple defines a configuration, including repeated atoms. -/
def ofTuple {n : ℕ} (x : Fin n → ℝ) : Configuration where
  mass := ∑ i, Measure.dirac (x i)
  locallyFinite := inferInstance
  integerOnCompacts A hA _ := by
    classical
    refine ⟨∑ i, if x i ∈ A then 1 else 0, ?_⟩
    rw [Measure.finsetSum_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x i ∈ A <;> simp [Measure.dirac_apply' _ hA, hx]

theorem ofTuple_mem_fibre {A : Set ℝ} {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ A) : ofTuple x ∈ fibre A n := by
  constructor
  · change (∑ i, Measure.dirac (x i)) Aᶜ = 0
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [Measure.dirac_apply, hx i]
  · change (∑ i, Measure.dirac (x i)) A = n
    simp [Measure.finsetSum_apply, Measure.dirac_apply_of_mem, hx]

/-- Integer-valued local mass forces every point of the topological support to
carry at least one particle. -/
theorem one_le_measure_singleton_of_mem_support (γ : Configuration) {x : ℝ}
    (hx : x ∈ γ.mass.support) : 1 ≤ γ.mass {x} := by
  have hlim := tendsto_measure_biInter_gt (μ := γ.mass) (a := (0 : ℝ))
    (s := fun r => Metric.closedBall x r)
    (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ _ hij => Metric.closedBall_subset_closedBall hij)
    (by
      obtain ⟨n, hn⟩ := γ.naturalMass (Metric.closedBall x 1)
        measurableSet_closedBall Metric.isBounded_closedBall
      exact ⟨1, zero_lt_one, by simp [hn]⟩)
  have heq : (⋂ r > (0 : ℝ), Metric.closedBall x r) = {x} := by
    rw [Metric.biInter_gt_closedBall, Metric.closedBall_zero]
  rw [heq] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨n, hn⟩ := γ.naturalMass (Metric.closedBall x r)
    measurableSet_closedBall Metric.isBounded_closedBall
  have hpos : 0 < γ.mass (Metric.closedBall x r) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.closedBall_mem_nhds x hr)
  change 1 ≤ γ.mass (Metric.closedBall x r)
  rw [hn] at hpos ⊢
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hpos))

/-- A configuration carried by a measurable set of finite natural mass has
finite support. Simplicity is not needed. -/
theorem finite_support_of_inside (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Inside s) (hn : γ.mass s = n) :
    γ.mass.support.Finite := by
  have hu : γ.mass univ = n := by
    rw [← measure_add_measure_compl hs, show γ.mass sᶜ = 0 from hi, add_zero, hn]
  by_contra hf
  obtain ⟨X, hX, hc⟩ := Set.Infinite.exists_subset_card_eq hf (n + 1)
  have hle : (X.card : ℝ≥0∞) ≤ γ.mass (X : Set ℝ) := by
    rw [← sum_measure_singleton]
    simpa using Finset.sum_le_sum (fun x hx => γ.one_le_measure_singleton_of_mem_support (hX hx))
  have hbound := hle.trans (measure_mono (subset_univ _))
  rw [hu, hc] at hbound
  have : n + 1 ≤ n := by exact_mod_cast hbound
  omega

/-- The support of a carried configuration is contained in the carrying set,
even when that set is not closed. -/
theorem support_subset_of_inside (γ : Configuration) {s : Set ℝ}
    (hi : γ ∈ Inside s) : γ.mass.support ⊆ s := by
  intro x hx
  by_contra hxs
  have hz : γ.mass {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hxs) hi
  have hone := γ.one_le_measure_singleton_of_mem_support hx
  simp [hz] at hone

/-- A multiplicity-aware finite representation. The coefficients are the natural
singleton masses of the configuration. -/
theorem exists_finset_sum_smul_dirac_of_inside (γ : Configuration)
    {s : Set ℝ} {n : ℕ} (hs : MeasurableSet s)
    (hi : γ ∈ Inside s) (hn : γ.mass s = n) :
    ∃ X : Finset ℝ, (↑X : Set ℝ) ⊆ s ∧
      (∀ x ∈ X, ∃ k : ℕ, 0 < k ∧ γ.mass {x} = k) ∧
      γ.mass = ∑ x ∈ X, γ.mass {x} • Measure.dirac x := by
  classical
  let hf := γ.finite_support_of_inside hs hi hn
  refine ⟨hf.toFinset, ?_, ?_, ?_⟩
  · simpa using γ.support_subset_of_inside hi
  · intro x hx
    obtain ⟨k, hk⟩ := γ.naturalMass {x} (measurableSet_singleton x)
      (Bornology.isBounded_singleton)
    refine ⟨k, ?_, hk⟩
    have hone := γ.one_le_measure_singleton_of_mem_support (hf.mem_toFinset.mp hx)
    rw [hk] at hone
    exact_mod_cast hone
  · apply Measure.ae_mem_finset_iff.mp
    simpa using (Measure.support_mem_ae (μ := γ.mass))


instance vague_t2Space : T2Space Configuration := by
  apply (t2Space_iff Configuration).mpr
  intro γ η hne
  obtain ⟨f, hdiff⟩ : ∃ f : ℝ →C_c ℝ, (∫ x, f x ∂γ.mass) ≠ ∫ x, f x ∂η.mass := by
    by_contra! h
    exact hne (ext_mass (Measure.ext_of_integral_eq_on_compactlySupported h))
  obtain ⟨U, V, hU, hV, hγ, hη, hUV⟩ := t2_separation hdiff
  let G := fun ζ : Configuration => ∫ x, f x ∂ζ.mass
  have hG : Continuous G := continuous_vagueTest f
  exact ⟨G ⁻¹' U, G ⁻¹' V, hU.preimage hG, hV.preimage hG, hγ, hη, hUV.preimage G⟩

theorem integral_ofTuple {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin n → ℝ) (f : ℝ → E) :
    (∫ y, f y ∂(ofTuple x).mass) = ∑ i, f (x i) := by
  change (∫ y, f y ∂(∑ i, Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp

theorem continuous_ofTuple (n : ℕ) : Continuous (@ofTuple n) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  simp_rw [Function.comp_def, vagueTest, integral_ofTuple]
  exact continuous_finsetSum _ (fun i _ => f.continuous.comp (continuous_apply i))

/-- A configuration in the fibre has a tuple representative, including when
several labels coincide. -/
theorem exists_tuple_of_mem_fibre {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) {γ : Configuration} (hγ : γ ∈ fibre s n) :
    ∃ x : Fin n → s, ofTuple (fun i => (x i : ℝ)) = γ := by
  obtain ⟨X, hXs, hNat, hRep⟩ :=
    γ.exists_finset_sum_smul_dirac_of_inside hs hγ.1 hγ.2
  choose k _hkpos hk using fun x : X => hNat x x.property
  have hRep' : γ.mass = ∑ x : X, (k x : ℝ≥0∞) • Measure.dirac (x : ℝ) := by
    calc
      γ.mass = ∑ x : X, γ.mass {(x : ℝ)} • Measure.dirac (x : ℝ) := by
        exact hRep.trans (Finset.sum_coe_sort X
          (fun x : ℝ => γ.mass {x} • Measure.dirac x)).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [hk x]
  have hMass : γ.mass univ = n := by
    rw [← measure_add_measure_compl hs, hγ.2, show γ.mass sᶜ = 0 from hγ.1, add_zero]
  have hCard : Fintype.card (Σ x : X, Fin (k x)) = n := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have h := congrArg (fun μ : Measure ℝ => μ univ) hRep'
    simp only [hMass, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] at h
    exact_mod_cast h.symm
  let e : Fin n ≃ (Σ x : X, Fin (k x)) := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => ⟨(e i).1, hXs (e i).1.property⟩, ext_mass ?_⟩
  change (∑ i, Measure.dirac ((e i).1 : ℝ)) = γ.mass
  rw [hRep']
  calc
    (∑ i, Measure.dirac ((e i).1 : ℝ)) = ∑ a : (Σ x : X, Fin (k x)),
        Measure.dirac (a.1 : ℝ) :=
      e.sum_comp (fun a => Measure.dirac (a.1 : ℝ))
    _ = _ := by simp [Fintype.sum_sigma, Nat.cast_smul_eq_nsmul]

/-- Labelling the particles maps a compact tuple space continuously and
surjectively to the fixed-count fibre with its vague topology. -/
def fibreTuple {s : Set ℝ} {n : ℕ} (x : Fin n → s) : fibre s n :=
  ⟨ofTuple (fun i => x i), ofTuple_mem_fibre _ (fun i => (x i).property)⟩

theorem continuous_fibreTuple (s : Set ℝ) (n : ℕ) : Continuous (@fibreTuple s n) := by
  apply Continuous.subtype_mk
  exact (continuous_ofTuple n).comp
    (continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i)))

theorem surjective_fibreTuple {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    Function.Surjective (@fibreTuple s n) := by
  intro γ
  obtain ⟨x, hx⟩ := exists_tuple_of_mem_fibre hs γ.property
  exact ⟨x, Subtype.ext hx⟩

theorem isQuotientMap_fibreTuple {s : Set ℝ} (hs : MeasurableSet s)
    (hc : IsCompact s) (n : ℕ) : IsQuotientMap (@fibreTuple s n) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hc
  apply IsClosedMap.isQuotientMap _ (continuous_fibreTuple s n) (surjective_fibreTuple hs n)
  intro t ht
  exact (ht.isCompact.image (continuous_fibreTuple s n)).isClosed

private def codingBox (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)

private theorem measurableSet_codingBox (n : ℕ) : MeasurableSet (codingBox n) := measurableSet_Icc

private theorem codingBox_mono : Monotone codingBox := by
  intro n m h
  exact Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)

private theorem iUnion_codingBox : (⋃ n, codingBox n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩

private instance codingFibre_compact (n k : ℕ) : CompactSpace (fibre (codingBox n) k) := by
  let : CompactSpace (codingBox n) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Function.Surjective.compactSpace (continuous_fibreTuple (codingBox n) k)
    (surjective_fibreTuple measurableSet_Icc k)

private instance codingFibre_polish (n k : ℕ) : PolishSpace (fibre (codingBox n) k) := by
  let : MetricSpace (fibre (codingBox n) k) := metrizableSpaceMetric _
  infer_instance

private structure BoxCode (n : ℕ) where
  data : Σ k : ℕ, fibre (codingBox n) k

private instance (n : ℕ) : TopologicalSpace (BoxCode n) := .induced BoxCode.data inferInstance
private instance (n : ℕ) : MeasurableSpace (BoxCode n) := borel _
private instance (n : ℕ) : BorelSpace (BoxCode n) := ⟨rfl⟩
private instance (n : ℕ) : PolishSpace (BoxCode n) := by
  let e : BoxCode n ≃ (Σ k : ℕ, fibre (codingBox n) k) :=
    ⟨BoxCode.data, BoxCode.mk, by intro x; rfl, by intro x; rfl⟩
  exact e.polishSpace_induced

private def boxValue {n : ℕ} (x : BoxCode n) : Configuration := x.data.2.val

private theorem measurable_boxValue (n : ℕ) : Measurable (@boxValue n) := by
  apply Continuous.measurable
  have hc : Continuous (fun y : (Σ k : ℕ, fibre (codingBox n) k) => y.2.val) :=
    continuous_sigma (fun _ => continuous_subtype_val)
  exact hc.comp continuous_induced_dom

private def boxEncode (γ : Configuration) (n : ℕ) : BoxCode n :=
  ⟨⟨γ.count (codingBox n), γ.restrict (codingBox n) measurableSet_Icc,
    γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)⟩⟩

private theorem measurable_boxEncode (n : ℕ) : Measurable (fun γ => boxEncode γ n) := by
  let t (k : ℕ) : Set Configuration := {γ | γ.count (codingBox n) = k}
  have ht (k : ℕ) : MeasurableSet (t k) :=
    measurableSet_eq_fun (measurable_count (measurableSet_codingBox n)) measurable_const
  let f (k : ℕ) (γ : t k) : BoxCode n :=
    ⟨⟨k, γ.val.restrict (codingBox n) measurableSet_Icc,
      by
        have hc : γ.val.count (codingBox n) = k := γ.property
        refine ⟨γ.val.restrict_inside measurableSet_Icc, ?_⟩
        change γ.val.mass.restrict (codingBox n) (codingBox n) = (k : ℝ≥0∞)
        rw [Measure.restrict_apply_self, γ.val.measure_eq_count (measurableSet_codingBox n) (Metric.isBounded_Icc _ _)]
        exact congrArg (fun j : ℕ => (j : ℝ≥0∞)) hc⟩⟩
  have hf (k : ℕ) : Measurable (f k) := by
    have hm : Measurable (fun x : fibre (codingBox n) k => (⟨⟨k, x⟩⟩ : BoxCode n)) := by
      apply Continuous.measurable
      apply continuous_induced_rng.mpr
      change Continuous (fun x : fibre (codingBox n) k => (⟨k,x⟩ : Σ k : ℕ, fibre (codingBox n) k))
      exact continuous_sigmaMk (σ := fun j : ℕ => fibre (codingBox n) j) (i := k)
    apply hm.comp
    exact ((measurable_restrict (measurableSet_codingBox n)).comp measurable_subtype_coe).subtype_mk
  have he (k : ℕ) (γ : t k) : f k γ = boxEncode γ.val n := by
    obtain ⟨γ, hγ⟩ := γ
    change γ.count (codingBox n) = k at hγ
    subst k
    rfl
  intro s hs
  have hp : (fun γ => boxEncode γ n) ⁻¹' s = ⋃ k, Subtype.val '' ((f k) ⁻¹' s) := by
    ext γ
    constructor
    · intro hγ
      refine mem_iUnion.mpr ⟨γ.count (codingBox n), ?_⟩
      refine ⟨⟨γ, rfl⟩, ?_, rfl⟩
      simpa only [mem_preimage, he] using hγ
    · intro hγ
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.mp hγ
      simpa only [mem_preimage, he] using hx
  rw [hp]
  exact MeasurableSet.iUnion fun k => (ht k).subtype_image (hf k hs)

private abbrev ConfigurationCode := ∀ n : ℕ, BoxCode n

private def configurationEncode (γ : Configuration) : ConfigurationCode := boxEncode γ

private theorem measurable_configurationEncode : Measurable configurationEncode :=
  measurable_pi_iff.mpr measurable_boxEncode

private def CoherentCode (x : ConfigurationCode) : Prop :=
  ∀ n m : ℕ, n ≤ m → (boxValue (x m)).restrict (codingBox n) measurableSet_Icc = boxValue (x n)

private theorem measurableSet_coherentCode : MeasurableSet {x | CoherentCode x} := by
  have : MeasurableEq Configuration := inferInstance
  simp only [CoherentCode, ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _hnm
  exact measurableSet_eq_fun
    ((measurable_restrict measurableSet_Icc).comp ((measurable_boxValue m).comp (measurable_pi_apply m)))
    ((measurable_boxValue n).comp (measurable_pi_apply n))

private def codingShell (n : ℕ) : Set ℝ := disjointed codingBox n

private theorem measurableSet_codingShell (n : ℕ) : MeasurableSet (codingShell n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Icc) n

private theorem boxValue_restrict_self {n : ℕ} (x : BoxCode n) :
    (boxValue x).mass.restrict (codingBox n) = (boxValue x).mass := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr x.data.2.property.1

private def assembledMeasure (x : ConfigurationCode) : Measure ℝ :=
  Measure.sum fun n => (boxValue (x n)).mass.restrict (codingShell n)

private theorem assembledMeasure_restrict (x : ConfigurationCode) (hx : CoherentCode x) (n : ℕ) :
    (assembledMeasure x).restrict (codingBox n) = (boxValue (x n)).mass := by
  have hterm (m : ℕ) :
      ((boxValue (x m)).mass.restrict (codingShell m)).restrict (codingBox n) =
        (boxValue (x n)).mass.restrict (codingShell m) := by
    by_cases hmn : m ≤ n
    · have hco : (boxValue (x n)).mass.restrict (codingBox m) = (boxValue (x m)).mass :=
        congrArg Configuration.mass (hx m n hmn)
      have hS : codingShell m ⊆ codingBox n :=
        (disjointed_subset codingBox m).trans (codingBox_mono hmn)
      rw [Measure.restrict_restrict (measurableSet_codingBox n)]
      rw [inter_eq_right.mpr hS]
      rw [← hco]
      exact Measure.restrict_restrict_of_subset (show codingShell m ⊆ codingBox m from disjointed_subset codingBox m)
    · have hnm : n < m := Nat.lt_of_not_ge hmn
      have hdis : Disjoint (codingShell m) (codingBox n) := by
        apply Set.disjoint_left.mpr
        intro z hz hzN
        rw [codingShell, disjointed_eq_inter_compl] at hz
        exact (mem_iInter.mp (mem_iInter.mp hz.2 n) hnm) hzN
      have hzero : codingShell m ∩ codingBox n = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdis
      rw [Measure.restrict_restrict (measurableSet_codingBox n), inter_comm, hzero, Measure.restrict_empty]
      rw [← boxValue_restrict_self (x n), Measure.restrict_restrict (measurableSet_codingShell m), hzero, Measure.restrict_empty]
  unfold assembledMeasure
  rw [Measure.restrict_sum _ (measurableSet_codingBox n)]
  simp_rw [hterm]
  have hdis : Pairwise (fun i j => Disjoint (codingShell i) (codingShell j)) := disjoint_disjointed codingBox
  rw [← Measure.restrict_iUnion hdis measurableSet_codingShell,
    show (⋃ m, codingShell m) = univ by
      simpa only [codingShell, iUnion_disjointed] using iUnion_codingBox,
    Measure.restrict_univ]

private theorem exists_codingBox_of_bounded {s : Set ℝ} (hs : Bornology.IsBounded s) :
    ∃ n : ℕ, s ⊆ codingBox n := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun x hx => abs_le.mp ?_⟩
  have hxR : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hR x hx
  exact hxR.trans hn.le

private theorem assembledMeasure_naturalMass (x : ConfigurationCode) (hx : CoherentCode x)
    (s : Set ℝ) (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    ∃ k : ℕ, assembledMeasure x s = k := by
  obtain ⟨n, hn⟩ := exists_codingBox_of_bounded hb
  obtain ⟨k, hk⟩ := (boxValue (x n)).naturalMass s hs hb
  refine ⟨k, ?_⟩
  rw [← assembledMeasure_restrict x hx n, Measure.restrict_apply hs,
    inter_eq_left.mpr hn] at hk
  exact hk

private def decodeCoherent (x : {x : ConfigurationCode | CoherentCode x}) : Configuration where
  mass := assembledMeasure x.val
  locallyFinite := ⟨fun y => by
    refine ⟨Metric.closedBall y 1, Metric.closedBall_mem_nhds y zero_lt_one, ?_⟩
    obtain ⟨k, hk⟩ := assembledMeasure_naturalMass x.val x.property
      (Metric.closedBall y 1) measurableSet_closedBall Metric.isBounded_closedBall
    rw [hk]
    simp⟩
  integerOnCompacts s hs hc := assembledMeasure_naturalMass x.val x.property s hs
    (hc.isBounded.subset subset_closure)

private theorem coherent_configurationEncode (γ : Configuration) :
    CoherentCode (configurationEncode γ) := by
  intro n m hnm
  apply ext_mass
  exact Measure.restrict_restrict_of_subset (codingBox_mono hnm)

private theorem configurationEncode_injective : Function.Injective configurationEncode := by
  intro γ η h
  apply ext_mass
  have hr (n : ℕ) : γ.mass.restrict (codingBox n) = η.mass.restrict (codingBox n) :=
    congrArg (fun x : ConfigurationCode => (boxValue (x n)).mass) h
  have hU := Measure.restrict_iUnion_congr.mpr hr
  rwa [iUnion_codingBox, Measure.restrict_univ, Measure.restrict_univ] at hU

private theorem boxEncode_decodeCoherent (x : {x : ConfigurationCode | CoherentCode x}) :
    configurationEncode (decodeCoherent x) = x.val := by
  funext n
  have hinj : Function.Injective (@BoxCode.data n) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  apply hinj
  have hc : boxValue (boxEncode (decodeCoherent x) n) = boxValue (x.val n) := by
    apply ext_mass
    exact assembledMeasure_restrict x.val x.property n
  have hk : (decodeCoherent x).count (codingBox n) = (x.val n).data.1 := by
    have hm := congrArg (fun γ : Configuration => γ.mass (codingBox n)) hc
    change (decodeCoherent x).mass.restrict (codingBox n) (codingBox n) = _ at hm
    rw [Measure.restrict_apply_self,
      (decodeCoherent x).measure_eq_count (measurableSet_codingBox n) (Metric.isBounded_Icc _ _)] at hm
    change ((decodeCoherent x).count (codingBox n) : ℝ≥0∞) =
      (x.val n).data.2.val.mass (codingBox n) at hm
    rw [(x.val n).data.2.property.2] at hm
    exact_mod_cast hm
  apply Sigma.ext hk
  apply (Subtype.heq_iff_coe_eq (fun γ => ?_)).mpr hc
  change γ ∈ fibre (codingBox n) ((decodeCoherent x).count (codingBox n)) ↔ _
  rw [hk]

private theorem measurable_decodeCoherent : Measurable decodeCoherent := by
  apply measurable_configuration_iff_mass.mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun x : {x : ConfigurationCode | CoherentCode x} => assembledMeasure x.val s)
  simp only [assembledMeasure, Measure.sum_apply _ hs, Measure.restrict_apply hs]
  apply Measurable.tsum
  intro n
  exact (measurable_configuration_mass_apply (hs.inter (measurableSet_codingShell n))).comp
    ((measurable_boxValue n).comp ((measurable_pi_apply n).comp measurable_subtype_coe))

private def coherentCodeEquiv : Configuration ≃ᵐ {x : ConfigurationCode | CoherentCode x} where
  toFun γ := ⟨configurationEncode γ, coherent_configurationEncode γ⟩
  invFun := decodeCoherent
  left_inv _γ := configurationEncode_injective (boxEncode_decodeCoherent _)
  right_inv x := Subtype.ext (boxEncode_decodeCoherent x)
  measurable_toFun := measurable_configurationEncode.subtype_mk
  measurable_invFun := measurable_decodeCoherent

/-- The existing evaluation sigma-field on configurations is standard Borel.
The coding uses compatible finite counting configurations on compact intervals;
labellings occur only in the compactness proof and allow multiplicities. -/
instance standardBorelSpace : StandardBorelSpace Configuration := by
  let : StandardBorelSpace {x : ConfigurationCode | CoherentCode x} :=
    measurableSet_coherentCode.standardBorel
  let u := upgradeStandardBorel {x : ConfigurationCode | CoherentCode x}
  let : TopologicalSpace {x : ConfigurationCode | CoherentCode x} := u.toTopologicalSpace
  let : BorelSpace {x : ConfigurationCode | CoherentCode x} := u.toBorelSpace
  let : PolishSpace {x : ConfigurationCode | CoherentCode x} := u.toPolishSpace
  let e := coherentCodeEquiv
  let : TopologicalSpace Configuration := TopologicalSpace.induced e inferInstance
  have : PolishSpace Configuration := e.toEquiv.polishSpace_induced
  have : BorelSpace Configuration := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm
  infer_instance

end
end InfiniteDyson.Configuration
