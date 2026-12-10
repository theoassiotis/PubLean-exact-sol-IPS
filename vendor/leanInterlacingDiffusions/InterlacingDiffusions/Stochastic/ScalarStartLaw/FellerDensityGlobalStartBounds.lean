module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJointJets

/-! Actual scalar density bounds uniformly over all interior starts, compact
interior targets, and times bounded away from zero. No physical endpoint
classification is needed. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option maxHeartbeats 950000 in
/-- A compact terminal set and a compact positive time band bound the actual
density uniformly for every interior start, including starts arbitrarily
close to a physical endpoint. -/
theorem exists_actualDensityReal_bound_all_interior_starts
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    {ε T : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc ε T, ∀ x ∈ I, ∀ y ∈ K,
      |actualLifetimeRegularDensityReal F R hNull hc hk t x y| ≤ (M : ℝ) := by
  by_cases hNonempty : K.Nonempty
  swap
  · refine ⟨0,fun _ _ _ _ y hy => ?_⟩
    exact (hNonempty ⟨y,hy⟩).elim
  let m := sInf K
  let M := sSup K
  have hmK : m ∈ K := hK.sInf_mem hNonempty
  have hMK : M ∈ K := hK.sSup_mem hNonempty
  have hmM : m ≤ M := le_csSup hK.bddAbove hmK
  obtain ⟨l,L,hlm,hmL,hlin⟩ := scalar_open_interval_margin R.isOpen (hKI hmK)
  obtain ⟨U,r,hUM,hMr,hrin⟩ := scalar_open_interval_margin R.isOpen (hKI hMK)
  let qL := (l+m)/2
  let qR := (M+r)/2
  have hlqL : l < qL := by dsimp [qL]; linarith
  have hqLm : qL < m := by dsimp [qL]; linarith
  have hMqR : M < qR := by dsimp [qR]; linarith
  have hqRr : qR < r := by dsimp [qR]; linarith
  have hqLR : qL ≤ qR := hqLm.le.trans (hmM.trans hMqR.le)
  have hlinI : l ∈ I := hlin ⟨le_rfl,(hlm.trans hmL).le⟩
  have hrinI : r ∈ I := hrin ⟨(hUM.trans hMr).le,le_rfl⟩
  have hJ : Icc l r ⊆ I := R.ordConnected.out hlinI hrinI
  have hqLI : qL ∈ I := hJ ⟨hlqL.le,(hqLR.trans hqRr.le)⟩
  have hqRI : qR ∈ I := hJ ⟨(hlqL.le.trans hqLR),hqRr.le⟩
  let dL := (m-qL)/2
  let dR := (qR-M)/2
  let δ := min dL dR
  have hdL : 0 < dL := half_pos (sub_pos.mpr hqLm)
  have hdR : 0 < dR := half_pos (sub_pos.mpr hMqR)
  have hδ : 0 < δ := lt_min hdL hdR
  let W := Ioo (qL+dL) (qR-dR)
  have hWo : IsOpen W := isOpen_Ioo
  have hWleft : W ⊆ Ioi qL := fun _ h => (lt_add_of_pos_right _ hdL).trans h.1
  have hWright : W ⊆ Iio qR := fun _ h => h.2.trans (sub_lt_self _ hdR)
  have hWK : K ⊆ W := by
    intro y hy
    have hmy : m ≤ y := csInf_le hK.bddBelow hy
    have hyM : y ≤ M := le_csSup hK.bddAbove hy
    change qL+dL < y ∧ y < qR-dR
    dsimp [dL,dR]
    constructor <;> linarith
  have hWJ : W ⊆ Icc qL qR := fun y h => ⟨(hWleft h).le,(hWright h).le⟩
  obtain ⟨C,hC⟩ := exists_actualDensity_envelope_separated_on_Icc
    F R hNull hc hk hlqL hqLR hqRr hJ hδ
  have hLeftEnv (s : ℝ≥0) (hs : 0 < s) (z : ℝ) (hz : z ∈ W) :
      actualLifetimeRegularDensity F R hNull hc hk s qL z ≤ (C : ℝ) := by
    have hs' : δ ≤ |z-qL| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hWleft hz).le)]
      exact (min_le_left _ _).trans (le_sub_iff_add_le.mpr (add_comm qL dL ▸ hz.1.le))
    exact (le_abs_self _).trans (hC s hs ⟨qL,hqLI⟩
      ⟨z,hJ (Icc_subset_Icc hlqL.le hqRr.le (hWJ hz))⟩ ⟨le_rfl,hqLR⟩ (hWJ hz) hs')
  have hRightEnv (s : ℝ≥0) (hs : 0 < s) (z : ℝ) (hz : z ∈ W) :
      actualLifetimeRegularDensity F R hNull hc hk s qR z ≤ (C : ℝ) := by
    have hZd : z < qR-dR := hz.2
    have hs' : δ ≤ |z-qR| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hWright hz).le)]
      exact (min_le_right _ _).trans (by linarith)
    exact (le_abs_self _).trans (hC s hs ⟨qR,hqRI⟩
      ⟨z,hJ (Icc_subset_Icc hlqL.le hqRr.le (hWJ hz))⟩ ⟨hqLR,le_rfl⟩ (hWJ hz) hs')
  let p := actualLifetimeRegularDensityReal F R hNull hc hk
  let J := Icc ε T ×ˢ (Icc qL qR ×ˢ K)
  have hJc : IsCompact J := isCompact_Icc.prod (isCompact_Icc.prod hK)
  have hp : ContinuousOn (fun z : ℝ × ℝ × ℝ => p z.1 z.2.1 z.2.2) J := by
    intro z hz
    exact (actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk
      (z := z) (hε.trans_le hz.1.1)
      (hJ (Icc_subset_Icc hlqL.le hqRr.le hz.2.1)) (hKI hz.2.2)).continuousWithinAt
  obtain ⟨D,hD⟩ := hJc.exists_bound_of_continuousOn hp
  refine ⟨max C D.toNNReal,?_⟩
  intro t ht x hx y hy
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr (hε.trans_le ht.1)
  have hpnonneg : 0 ≤ p t x y :=
    (actualLifetimeRegularDensity_properties F R hNull hc hk ht').2.1 ⟨x,hx⟩ y
  by_cases hmid : x ∈ Icc qL qR
  · have hB := hD (t,x,y) ⟨ht,hmid,hy⟩
    exact ((by simpa only [Real.norm_eq_abs] using hB : |p t x y| ≤ D).trans
      (Real.le_coe_toNNReal D)).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  rw [abs_of_nonneg hpnonneg]
  have hFar : x < qL ∨ qR < x := by simpa only [mem_Icc,not_and_or,not_le] using hmid
  have hBound : p t x y ≤ (C : ℝ) := by
    rcases hFar with hLeft | hRight
    · exact (F.actualDensity_le_hitAnchor_of_upperEnvelope R hNull hc hk ⟨x,hx⟩ ⟨qL,hqLI⟩ hLeft
        ht' le_rfl hWo hWleft ⟨y,hKI hy⟩ (hWK hy) C (fun s hs _ z hz => hLeftEnv s hs z hz)).trans
        (mul_le_of_le_one_right C.coe_nonneg measureReal_le_one)
    · exact (F.actualDensity_le_hitAnchor_of_lowerEnvelope R hNull hc hk ⟨x,hx⟩ ⟨qR,hqRI⟩ hRight
        ht' le_rfl hWo hWright ⟨y,hKI hy⟩ (hWK hy) C (fun s hs _ z hz => hRightEnv s hs z hz)).trans
        (mul_le_of_le_one_right C.coe_nonneg measureReal_le_one)
  exact hBound.trans (NNReal.coe_le_coe.mpr (le_max_left _ _))

/-- Full absorbed CDF values, including endpoint atoms, are probabilities. -/
theorem absorbedRealCDF_mem_unitInterval {t : ℝ≥0} {x y : ℝ} (hx : x ∈ I) :
    F.absorbedRealCDF t x y ∈ Icc 0 1 := by
  rw [F.absorbedRealCDF_apply hx]
  let : IsProbabilityMeasure ((F.interior ⟨x,hx⟩).absorbedLaw t) :=
    (F.interior ⟨x,hx⟩).absorbedLaw_probability t
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
