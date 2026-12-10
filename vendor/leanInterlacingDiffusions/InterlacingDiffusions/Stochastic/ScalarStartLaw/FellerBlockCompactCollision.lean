module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityGlobalStartBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityCJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest
public import InterlacingDiffusions.Analysis.BlockCollisionRowBound

/-! An interior Y collision kills the tested determinant even if the
reflected X coordinates approach physical endpoints. The X rows use
global interior bounds and only the Y rows require compactness. -/

@[expose] public section
noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {A : Type*} [MetricSpace A] [CompactSpace A] {nx ny : ℕ}
  (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)
local notation "xpR" => (fun z j => (xp z j).val)
local notation "ypR" => (fun z j => (yp z j).val)

/-- The literal lower row evaluated at a single dual start. -/
def actualFellerBlockDualRow (t x : ℝ) (z : A) : (Fin nx ⊕ Fin ny) → ℝ :=
  Sum.elim (fun j => -(mhat x)⁻¹ * deriv (fun u => p t u (xpR z j)) x)
    (fun j => phat t x (ypR z j))

include hxp hyp in
omit [CompactSpace A] in
/-- Joint continuity of the actual C and D values on the interior, with no
endpoint assumption on either diffusion. -/
theorem continuousOn_actualFellerBlockDualRow (j : Fin nx ⊕ Fin ny) :
    ContinuousOn (fun q : (ℝ × ℝ) × A =>
      actualFellerBlockDualRow F G R hNull hc hk xp yp q.1.1 q.1.2 q.2 j) (D₀ ×ˢ univ) := by
  cases j with
  | inl j =>
    obtain ⟨JC,_⟩ := exists_actualLifetimeRegularDensityReal_CEntry_joint_jets F R hNull hc hk
    exact (JC.comp_terminal (fun z => xp z j) (hxp j)).value
  | inr j =>
    obtain ⟨JD,_,_⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets G R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
    exact (JD.comp_terminal (fun z => yp z j) (hyp j)).value

include hxp hyp in
set_option maxHeartbeats 1100000 in
/-- Actual A and B bounds on a compact terminal carrier and a compact
positive time band, for every interior starting point. -/
theorem exists_actualFellerBlock_primal_row_bound
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ K, ∀ x ∈ I, ∀ z i j,
      |diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z) (.inl i) t x j| ≤ C := by
  by_cases hNonempty : K.Nonempty
  swap
  · exact ⟨1,le_rfl,fun t ht => (hNonempty ⟨t,ht⟩).elim⟩
  let ε := sInf K
  let T := sSup K
  have hε : 0 < ε := hKpos (hK.sInf_mem hNonempty)
  have hKT : K ⊆ Icc ε T := fun t ht => ⟨csInf_le hK.bddBelow ht,le_csSup hK.bddAbove ht⟩
  let KX := ⋃ j, Set.range (fun z : A => xpR z j)
  let KY := ⋃ j, Set.range (fun z : A => ypR z j)
  have hKX : IsCompact KX := isCompact_iUnion (fun j => isCompact_range (continuous_subtype_val.comp (hxp j)))
  have hKY : IsCompact KY := isCompact_iUnion (fun j => isCompact_range (continuous_subtype_val.comp (hyp j)))
  have hKXI : KX ⊆ I := by
    rintro _ hz
    obtain ⟨j,⟨z,rfl⟩⟩ := mem_iUnion.mp hz
    exact (xp z j).property
  have hKYI : KY ⊆ I := by
    rintro _ hz
    obtain ⟨j,⟨z,rfl⟩⟩ := mem_iUnion.mp hz
    exact (yp z j).property
  obtain ⟨M,hM⟩ := F.exists_actualDensityReal_bound_all_interior_starts R hNull hc hk hKX hKXI (T := T) hε
  obtain ⟨N,hN⟩ := hKY.exists_bound_of_continuousOn ((R.scaleDensity_continuousOn hc k).mono hKYI)
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun ij : Fin nx × Fin ny => |rank ij.1 ij.2|)
  let A₀ := max (M : ℝ) 1
  let B₀ := max N 0*(1+max L 0)
  refine ⟨max A₀ B₀,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro t ht x hx z i j
  cases j with
  | inl j =>
    exact (hM t (hKT ht) x hx (xpR z j) (mem_iUnion.mpr ⟨j,mem_range_self z⟩)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  | inr j =>
    have hz : ypR z j ∈ KY := mem_iUnion.mpr ⟨j,mem_range_self z⟩
    have hcm := F.absorbedRealCDF_mem_unitInterval (t := t.toNNReal) (y := ypR z j) hx
    have hcdf : |cdf t x (ypR z j)| ≤ 1 := by simpa only [abs_of_nonneg hcm.1] using hcm.2
    have hRank := hL (mem_range_self (i,j))
    have hdiff : |cdf t x (ypR z j)-rank i j| ≤ 1+max L 0 := by
      apply (abs_sub _ _).trans
      exact add_le_add hcdf (hRank.trans (le_max_left _ _))
    have hs : |mhat (ypR z j)| ≤ max N 0 :=
      ((by simpa only [Real.norm_eq_abs] using hN _ hz : |mhat (ypR z j)| ≤ N)).trans (le_max_left _ _)
    change |mhat (ypR z j) * (cdf t x (ypR z j) - rank i j)| ≤ max A₀ B₀
    rw [abs_mul]
    exact (mul_le_mul hs hdiff (abs_nonneg _) (le_max_right _ _)).trans (le_max_right _ _)

include hxp hyp in
/-- Uniform all-entry bound with only the dual starts restricted to a
compact set. The bound is independent of all primal starting values. -/
theorem exists_actualFellerBlock_entry_bound_of_compact_dual_start
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J) (hKpos : K ⊆ Ioi 0) (hJI : J ⊆ I) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ K, ∀ x y, (∀ i, x i ∈ I) → (∀ j, y j ∈ J) →
      ∀ z i j, |diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z)
        i t (Sum.elim x y i) j| ≤ C := by
  obtain ⟨M,hM,hPrimal⟩ :=
    exists_actualFellerBlock_primal_row_bound F G R hNull hc hk rank xp yp hxp hyp hK hKpos
  let U := actualFellerBlockDualRow F G R hNull hc hk xp yp
  let D := (K ×ˢ J) ×ˢ (univ : Set A)
  have hDc : IsCompact D := (hK.prod hJ).prod isCompact_univ
  have hD : D ⊆ D₀ ×ˢ univ := prod_mono (prod_mono hKpos hJI) Subset.rfl
  have hBound (j : Fin nx ⊕ Fin ny) :
      ∃ C : ℝ, ∀ v ∈ D, ‖U v.1.1 v.1.2 v.2 j‖ ≤ C :=
    hDc.exists_bound_of_continuousOn
      ((continuousOn_actualFellerBlockDualRow F G R hNull hc hk xp yp hxp hyp j).mono hD)
  choose C hC using hBound
  obtain ⟨N,hN⟩ := Finite.bddAbove_range C
  refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
  intro t ht x y hx hy z i j
  cases i with
  | inl i => exact (hPrimal t ht (x i) (hx i) z i j).trans (le_max_left _ _)
  | inr i =>
    have h := hC j ((t,y i),z) ⟨⟨ht,hy i⟩,mem_univ _⟩
    have hAbs : |U t (y i) z j| ≤ C j := by simpa only [Real.norm_eq_abs] using h
    have he : diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z)
        (.inr i) t (Sum.elim x y (.inr i)) j = U t (y i) z j := by cases j <;> rfl
    rw [he]
    exact hAbs.trans ((hN (mem_range_self j)).trans (le_max_right _ _))

section Terminal
variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsFiniteMeasure μ]

include hxp hyp in
/-- Two dual rows can coalesce while the primal coordinates approach any
physical endpoint. The actual tested determinant tends to zero from the
interior because the other rows remain uniformly bounded. -/
theorem tendsto_actualFellerBlockTest_zero_of_compact_dual_collision_gap
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ)
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J) (hKθ : K ⊆ Iio θ) (hJI : J ⊆ I)
    (i j : Fin ny) (hij : i ≠ j)
    (s : ℕ → ℝ) (w : ℕ → ((Fin nx ⊕ Fin ny) → ℝ))
    (hTrace : ∀ᶠ n in atTop, s n ∈ K ∧ (∀ l, w n (.inl l) ∈ I) ∧ ∀ l, w n (.inr l) ∈ J)
    (hGap : Tendsto (fun n => dist (w n (.inr i)) (w n (.inr j))) atTop (𝓝 0)) :
    Tendsto (fun n => actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ (s n) (w n))
      atTop (𝓝 0) := by
  let L := (fun r => θ-r) '' K
  have hL : IsCompact L := hK.image (continuous_const.sub continuous_id)
  have hLpos : L ⊆ Ioi 0 := by
    rintro _ ⟨r,hr,rfl⟩
    exact sub_pos.mpr (hKθ hr)
  obtain ⟨C,hC,hBound⟩ := exists_actualFellerBlock_entry_bound_of_compact_dual_start
    F G R hNull hc hk rank xp yp hxp hyp hL hJ hLpos hJI
  let M (n : ℕ) (z : A) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
    fun i j => diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z) i (θ-s n) (w n i) j
  have hM : ∀ᶠ n in atTop, ∀ z i j, |M n z i j| ≤ C := by
    filter_upwards [hTrace] with n hn z i j
    have h := hBound (θ-s n) ⟨s n,hn.1,rfl⟩ (fun l => w n (.inl l)) (fun l => w n (.inr l))
      hn.2.1 hn.2.2 z i j
    cases i <;> exact h
  let U := actualFellerBlockDualRow F G R hNull hc hk xp yp
  have hU (j : Fin nx ⊕ Fin ny) :
      ContinuousOn (fun q : (ℝ × ℝ) × A => U q.1.1 q.1.2 q.2 j) ((L ×ˢ J) ×ˢ univ) :=
    (continuousOn_actualFellerBlockDualRow F G R hNull hc hk xp yp hxp hyp j).mono
      (prod_mono (prod_mono hLpos hJI) Subset.rfl)
  have hClose (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ z l,
      |M n z (.inr i) l-M n z (.inr j) l| ≤ δ := by
    have hLTrace : ∀ᶠ n in atTop, θ-s n ∈ L ∧ w n (.inr i) ∈ J ∧ w n (.inr j) ∈ J :=
      hTrace.mono (fun n hn => ⟨⟨s n,hn.1,rfl⟩,hn.2.2 i,hn.2.2 j⟩)
    have h := eventually_uniform_row_close_of_compact_collision_gap hL hJ U hU
      (fun n => θ-s n) (fun n => w n (.inr i)) (fun n => w n (.inr j)) hLTrace hGap hδ
    exact h.mono (fun n hn z l => by
      cases l with
      | inl l => exact hn z (.inl l)
      | inr l => exact hn z (.inr l))
  have hfi : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have h := tendsto_weighted_det_zero_of_uniform_close_rows μ f hfi M
    (show (Sum.inr i : Fin nx ⊕ Fin ny) ≠ .inr j from fun he => hij (Sum.inr.inj he)) hC hM hClose
  simpa only [actualFellerBlockTest,C12Block.test_eq_rowKernelDet,rowKernelDet,M] using h

end Terminal
end InterlacingDiffusions.Stochastic.ScalarStartLaw
