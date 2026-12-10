module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeInitialError
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeInitialMeasurable
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeInitialDiagonal
public import InterlacingDiffusions.Kernel.StrictBlockInitialError
import Mathlib.Tactic

/-! Actual moving-start strict initial trace of the edge determinant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BigOperators
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t,s≤t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {n : ℕ} (b : Fin (n+1) → ℝ → ℝ)
  (families : ∀i,LifetimeScalarKernelFamily a (b i) E hB ℱ hBa hind)
  (regular : ∀i,ScalarDiffusionRegularOn a (b i) I)
  (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c∈I) {k : ℝ} (hk : 0<k)
  (A D : Fin (n+1) → ℝ) (hA : ∀i,0≤A i) (hD : ∀i,0≤D i)
  (ha : ∀i z,z∈I → a z≤A i*(1+z^2))
  (hb : ∀i z,z∈I → |b i z|≤D i*(1+|z|))
  (haS : ContDiffOn ℝ ∞ a I) (hbS : ∀i,ContDiffOn ℝ ∞ (b i) I)

local notation "p" => (fun i r => actualLifetimeRegularDensity (families i) (regular i) hNull hc hk (Real.toNNReal r))

include hA hD ha hb haS hbS

theorem tendsto_actualEdgeLower_initial_trace_of_tendsto
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠt in L,0<τ t)
    {l v w u M : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M)
    (x : Fin (n+1) → I) (ξ : T → Fin (n+1) → I)
    (hξ : ∀i,Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hStart : ∀ᶠt in L,∀i,(ξ t i).val∈Icc v w)
    (hStrict : StrictMono (fun i => (x i).val))
    (W : Set (Fin (n+1) → ℝ)) (hW : MeasurableSet W)
    (hKW : W⊆Set.univ.pi (fun _ : Fin (n+1) => Icc v w))
    (hMon : ∀z∈W,Monotone z)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0≤C) (hfB : ∀z,|f z|≤C)
    (hWtrace : W∈𝓝 (fun i => (x i).val) ∨ ∀z,z∉W → f z=0) :
    Tendsto (fun t => ∫z in W,f z*edgeDeterminant
      (fun i => edgeLowerScalarEntry I (p i)) (τ t) (fun i => (ξ t i).val) z
      ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) L (𝓝 (f (fun i => (x i).val))) := by
  let μ := Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))
  let K := Set.univ.pi (fun _ : Fin (n+1) => Icc v w)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKI : Icc v w⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
  let xt (t : T) (i : Fin (n+1)) := (ξ t i).val
  let det (t : T) (z : Fin (n+1) → ℝ) := edgeDeterminant (fun i => edgeLowerScalarEntry I (p i)) (τ t) (xt t) z
  let diag (t : T) (z : Fin (n+1) → ℝ) := ∏i,actualLifetimeRegularDensity (families i) (regular i) hNull hc hk (τ t) (xt t i) (z i)
  let Q (t : T) := ∫z in W,f z*det t z ∂μ
  let Diag (t : T) := ∫z in W,f z*diag t z ∂μ
  have hDiag : Tendsto Diag L (𝓝 (f (fun i => (x i).val))) := by
    rcases hWtrace with hWx|hfzero
    · exact tendsto_actualEdgeRankDensity_diagonal_of_tendsto b families regular hNull hc hk hτ hPos x ξ hξ
        W hW hWx f hf.measurable hf.continuousAt hC hfB
    · have hh := tendsto_actualEdgeRankDensity_diagonal_of_tendsto b families regular hNull hc hk hτ hPos x ξ hξ
        Set.univ MeasurableSet.univ univ_mem f hf.measurable hf.continuousAt hC hfB
      have he (t : T) : Diag t=∫z,f z*diag t z ∂μ := by
        change (∫z in W,f z*diag t z ∂μ)=_
        rw [← integral_indicator hW]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hz : z∈W
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]
            dsimp only
            rw [hfzero z hz,zero_mul]
      have hh' : Tendsto (fun t => ∫z,f z*diag t z ∂μ) L (𝓝 (f (fun i => (x i).val))) := by
        simpa only [Measure.restrict_univ,diag,μ,xt] using hh
      exact hh'.congr (fun t => (he t).symm)
  obtain ⟨δ,hδ,hδx⟩ := strictMono_exists_small_separation (fun i => (x i).val) hStrict
  have hxT (i : Fin (n+1)) : Tendsto (fun t => xt t i) L (𝓝 (x i).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hξ i)
  have hGap : ∀ᶠt in L,∀i j : Fin (n+1),i < j → 2*δ<xt t j-xt t i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (((hxT j).sub (hxT i)).eventually (Ioi_mem_nhds (hδx i j hij))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨R₀,hR₀,hErr⟩ := actualEdgeLower_compact_initial_error_of_gap b families regular hNull hc hk
    A D hA hD ha hb haS hbS hlv hvw hwu hJ hM hchartM hδ
  have hLt : ∀ᶠt in L,τ t<1 := hτ.eventually (Iio_mem_nhds zero_lt_one)
  have hfAbs : Integrable (fun z => |f z|) (μ.restrict W) :=
    (hf.abs.continuousOn.integrableOn_compact hK).mono_set hKW
  have hEstimate : ∀ᶠt in L,|Q t-Diag t|≤R₀*(τ t:ℝ)*(∫z in W,|f z| ∂μ) := by
    filter_upwards [hPos,hLt,hStart,hGap] with t ht ht1 hxt hgap
    have hDetMeas : AEStronglyMeasurable (det t) (μ.restrict W) := by
      dsimp only [det,edgeDeterminant,rowKernelDet,edgeKernelRow]
      simp only [Matrix.det_apply']
      apply Finset.aestronglyMeasurable_fun_sum
      intro σ hσ
      apply aestronglyMeasurable_const.mul
      apply Finset.aestronglyMeasurable_fun_prod
      intro j hj
      exact (actualEdge_entries_aestronglyMeasurable_terminal (families (σ j)) (regular (σ j))
        haS (hbS (σ j)) hNull hc hk μ hW hKI hKW (ξ t (σ j)) (τ t) ht ((σ j).val-j.val) j).1
    have hDC : ContinuousOn (fun z => f z*diag t z) K := by
      apply hf.continuousOn.mul
      apply continuousOn_finsetProd
      intro i hi
      exact (actualLifetimeRegularDensity_continuousOn_terminal (families i) (regular i) hNull hc hk ht (ξ t i)).comp
        (continuous_apply i).continuousOn (fun z hz => hKI (Set.mem_univ_pi.mp hz i))
    have hDI : Integrable (fun z => f z*diag t z) (μ.restrict W) :=
      (hDC.integrableOn_compact hK).mono_set hKW
    have hAE : ∀ᵐz ∂μ.restrict W,‖f z*det t z-f z*diag t z‖≤R₀*(τ t:ℝ)*|f z| := by
      filter_upwards [ae_restrict_mem hW] with z hz
      have hh := hErr (τ t) ht ht1.le (xt t) z hxt (Set.mem_univ_pi.mp (hKW hz)) hgap (hMon z hz)
      rw [←mul_sub,Real.norm_eq_abs,abs_mul,mul_comm (R₀*(τ t:ℝ))]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have hDiffI : Integrable (fun z => f z*det t z-f z*diag t z) (μ.restrict W) :=
      (hfAbs.const_mul (R₀*(τ t:ℝ))).mono'
        ((hf.aestronglyMeasurable.mul hDetMeas).sub hDI.aestronglyMeasurable) hAE
    have hQI : Integrable (fun z => f z*det t z) (μ.restrict W) := by
      convert hDiffI.add hDI using 1
      ext z
      simp
    calc
      |Q t-Diag t| = ‖∫z in W,f z*det t z-f z*diag t z ∂μ‖ := by rw [integral_sub hQI hDI,Real.norm_eq_abs]
      _ ≤ ∫z in W,R₀*(τ t:ℝ)*|f z| ∂μ := norm_integral_le_of_norm_le (hfAbs.const_mul _) hAE
      _ = _ := integral_const_mul _ _
  have hT : Tendsto (fun t => (τ t:ℝ)) L (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hτ
  have hTo : Tendsto (fun t => R₀*(τ t:ℝ)*(∫z in W,|f z| ∂μ)) L (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hT.const_mul R₀).mul_const (∫z in W,|f z| ∂μ)
  have hZero : Tendsto (fun t => Q t-Diag t) L (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTo
      (Eventually.of_forall fun _ => abs_nonneg _) hEstimate
  simpa only [sub_add_cancel,zero_add,Q,Diag,det,xt,μ] using hZero.add hDiag

theorem tendsto_actualEdgeUpper_initial_trace_of_tendsto
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠt in L,0<τ t)
    {l v w u M : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M)
    (x : Fin (n+1) → I) (ξ : T → Fin (n+1) → I)
    (hξ : ∀i,Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hStart : ∀ᶠt in L,∀i,(ξ t i).val∈Icc v w)
    (hStrict : StrictAnti (fun i => (x i).val))
    (W : Set (Fin (n+1) → ℝ)) (hW : MeasurableSet W)
    (hKW : W⊆Set.univ.pi (fun _ : Fin (n+1) => Icc v w))
    (hMon : ∀z∈W,Antitone z)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0≤C) (hfB : ∀z,|f z|≤C)
    (hWtrace : W∈𝓝 (fun i => (x i).val) ∨ ∀z,z∉W → f z=0) :
    Tendsto (fun t => ∫z in W,f z*edgeDeterminant
      (fun i => edgeUpperScalarEntry I (p i)) (τ t) (fun i => (ξ t i).val) z
      ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) L (𝓝 (f (fun i => (x i).val))) := by
  let μ := Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))
  let K := Set.univ.pi (fun _ : Fin (n+1) => Icc v w)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKI : Icc v w⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
  let xt (t : T) (i : Fin (n+1)) := (ξ t i).val
  let det (t : T) (z : Fin (n+1) → ℝ) := edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) (τ t) (xt t) z
  let diag (t : T) (z : Fin (n+1) → ℝ) := ∏i,actualLifetimeRegularDensity (families i) (regular i) hNull hc hk (τ t) (xt t i) (z i)
  let Q (t : T) := ∫z in W,f z*det t z ∂μ
  let Diag (t : T) := ∫z in W,f z*diag t z ∂μ
  have hDiag : Tendsto Diag L (𝓝 (f (fun i => (x i).val))) := by
    rcases hWtrace with hWx|hfzero
    · exact tendsto_actualEdgeRankDensity_diagonal_of_tendsto b families regular hNull hc hk hτ hPos x ξ hξ
        W hW hWx f hf.measurable hf.continuousAt hC hfB
    · have hh := tendsto_actualEdgeRankDensity_diagonal_of_tendsto b families regular hNull hc hk hτ hPos x ξ hξ
        Set.univ MeasurableSet.univ univ_mem f hf.measurable hf.continuousAt hC hfB
      have he (t : T) : Diag t=∫z,f z*diag t z ∂μ := by
        change (∫z in W,f z*diag t z ∂μ)=_
        rw [← integral_indicator hW]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hz : z∈W
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]
            dsimp only
            rw [hfzero z hz,zero_mul]
      have hh' : Tendsto (fun t => ∫z,f z*diag t z ∂μ) L (𝓝 (f (fun i => (x i).val))) := by
        simpa only [Measure.restrict_univ,diag,μ,xt] using hh
      exact hh'.congr (fun t => (he t).symm)
  obtain ⟨δ,hδ,hδx'⟩ := strictMono_exists_small_separation (fun i => -(x i).val)
    (fun i j hij => neg_lt_neg (hStrict hij))
  have hδx : ∀i j : Fin (n+1),i < j → 2*δ<(x i).val-(x j).val := by
    intro i j hij
    simpa only [neg_sub_neg] using hδx' i j hij
  have hxT (i : Fin (n+1)) : Tendsto (fun t => xt t i) L (𝓝 (x i).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hξ i)
  have hGap : ∀ᶠt in L,∀i j : Fin (n+1),i < j → 2*δ<xt t i-xt t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (((hxT i).sub (hxT j)).eventually (Ioi_mem_nhds (hδx i j hij))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨R₀,hR₀,hErr⟩ := actualEdgeUpper_compact_initial_error_of_gap b families regular hNull hc hk
    A D hA hD ha hb haS hbS hlv hvw hwu hJ hM hchartM hδ
  have hLt : ∀ᶠt in L,τ t<1 := hτ.eventually (Iio_mem_nhds zero_lt_one)
  have hfAbs : Integrable (fun z => |f z|) (μ.restrict W) :=
    (hf.abs.continuousOn.integrableOn_compact hK).mono_set hKW
  have hEstimate : ∀ᶠt in L,|Q t-Diag t|≤R₀*(τ t:ℝ)*(∫z in W,|f z| ∂μ) := by
    filter_upwards [hPos,hLt,hStart,hGap] with t ht ht1 hxt hgap
    have hDetMeas : AEStronglyMeasurable (det t) (μ.restrict W) := by
      dsimp only [det,edgeDeterminant,rowKernelDet,edgeKernelRow]
      simp only [Matrix.det_apply']
      apply Finset.aestronglyMeasurable_fun_sum
      intro σ hσ
      apply aestronglyMeasurable_const.mul
      apply Finset.aestronglyMeasurable_fun_prod
      intro j hj
      exact (actualEdge_entries_aestronglyMeasurable_terminal (families (σ j)) (regular (σ j))
        haS (hbS (σ j)) hNull hc hk μ hW hKI hKW (ξ t (σ j)) (τ t) ht ((σ j).val-j.val) j).2
    have hDC : ContinuousOn (fun z => f z*diag t z) K := by
      apply hf.continuousOn.mul
      apply continuousOn_finsetProd
      intro i hi
      exact (actualLifetimeRegularDensity_continuousOn_terminal (families i) (regular i) hNull hc hk ht (ξ t i)).comp
        (continuous_apply i).continuousOn (fun z hz => hKI (Set.mem_univ_pi.mp hz i))
    have hDI : Integrable (fun z => f z*diag t z) (μ.restrict W) :=
      (hDC.integrableOn_compact hK).mono_set hKW
    have hAE : ∀ᵐz ∂μ.restrict W,‖f z*det t z-f z*diag t z‖≤R₀*(τ t:ℝ)*|f z| := by
      filter_upwards [ae_restrict_mem hW] with z hz
      have hh := hErr (τ t) ht ht1.le (xt t) z hxt (Set.mem_univ_pi.mp (hKW hz)) hgap (hMon z hz)
      rw [←mul_sub,Real.norm_eq_abs,abs_mul,mul_comm (R₀*(τ t:ℝ))]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have hDiffI : Integrable (fun z => f z*det t z-f z*diag t z) (μ.restrict W) :=
      (hfAbs.const_mul (R₀*(τ t:ℝ))).mono'
        ((hf.aestronglyMeasurable.mul hDetMeas).sub hDI.aestronglyMeasurable) hAE
    have hQI : Integrable (fun z => f z*det t z) (μ.restrict W) := by
      convert hDiffI.add hDI using 1
      ext z
      simp
    calc
      |Q t-Diag t| = ‖∫z in W,f z*det t z-f z*diag t z ∂μ‖ := by rw [integral_sub hQI hDI,Real.norm_eq_abs]
      _ ≤ ∫z in W,R₀*(τ t:ℝ)*|f z| ∂μ := norm_integral_le_of_norm_le (hfAbs.const_mul _) hAE
      _ = _ := integral_const_mul _ _
  have hT : Tendsto (fun t => (τ t:ℝ)) L (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hτ
  have hTo : Tendsto (fun t => R₀*(τ t:ℝ)*(∫z in W,|f z| ∂μ)) L (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hT.const_mul R₀).mul_const (∫z in W,|f z| ∂μ)
  have hZero : Tendsto (fun t => Q t-Diag t) L (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTo
      (Eventually.of_forall fun _ => abs_nonneg _) hEstimate
  simpa only [sub_add_cancel,zero_add,Q,Diag,det,xt,μ] using hZero.add hDiag

theorem tendsto_actualEdgeLower_initial_trace_of_support
    {l v w u M : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M)
    (x : Fin (n+1) → I) (hx : ∀i,(x i).val∈Icc v w)
    (hStrict : StrictMono (fun i => (x i).val))
    (W : Set (Fin (n+1) → ℝ)) (hW : MeasurableSet W)
    (hKW : W⊆Set.univ.pi (fun _ : Fin (n+1) => Icc v w))
    (hMon : ∀z∈W,Monotone z)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0≤C) (hfB : ∀z,|f z|≤C) (hfzero : ∀z,z∉W → f z=0) :
    Tendsto (fun t : ℝ≥0 => ∫z in W,f z*edgeDeterminant
      (fun i => edgeLowerScalarEntry I (p i)) t (fun i => (x i).val) z
      ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 (f (fun i => (x i).val))) := by
  exact tendsto_actualEdgeLower_initial_trace_of_tendsto b families regular hNull hc hk A D hA hD ha hb haS hbS
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
    hlv hvw hwu hJ hM hchartM x (fun _ => x) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => hx) hStrict W hW hKW hMon f hf hC hfB (Or.inr hfzero)

theorem tendsto_actualEdgeUpper_initial_trace_of_support
    {l v w u M : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M)
    (x : Fin (n+1) → I) (hx : ∀i,(x i).val∈Icc v w)
    (hStrict : StrictAnti (fun i => (x i).val))
    (W : Set (Fin (n+1) → ℝ)) (hW : MeasurableSet W)
    (hKW : W⊆Set.univ.pi (fun _ : Fin (n+1) => Icc v w))
    (hMon : ∀z∈W,Antitone z)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0≤C) (hfB : ∀z,|f z|≤C) (hfzero : ∀z,z∉W → f z=0) :
    Tendsto (fun t : ℝ≥0 => ∫z in W,f z*edgeDeterminant
      (fun i => edgeUpperScalarEntry I (p i)) t (fun i => (x i).val) z
      ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 (f (fun i => (x i).val))) := by
  exact tendsto_actualEdgeUpper_initial_trace_of_tendsto b families regular hNull hc hk A D hA hD ha hb haS hbS
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
    hlv hvw hwu hJ hM hchartM x (fun _ => x) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => hx) hStrict W hW hKW hMon f hf hC hfB (Or.inr hfzero)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
