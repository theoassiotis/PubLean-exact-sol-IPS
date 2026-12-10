module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeBlockError
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeDiagonal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
import Mathlib.Tactic

/-! The strict initial trace of the actual two-level block determinant
on compact interior terminal sets. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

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
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k
local notation "Fc" => F.absorbedRealCDF
local notation "hkdual" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "pd" => actualLifetimeRegularDensity G R.dual hNull hc hkdual

/-- At fixed positive time the actual block density is continuous in the
interior terminal coordinates. -/
theorem actualLifetimeBlock_continuousOn_terminal
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny) (s : Matrix (Fin nx) (Fin ny) ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    ContinuousOn (fun z => diffusionBlockDensity s (p t) (Fc t) (pd t) mhat
      x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j))))
      (Set.univ.pi fun _ : Fin m => I) := by
  let K := Set.univ.pi fun _ : Fin m => I
  let M (z : Fin m → ℝ) := diffusionBlockMatrix s (p t) (Fc t) (pd t) mhat
    x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j)))
  have hCoord (i : Fin m) : MapsTo (fun z : Fin m → ℝ => z i) K I :=
    fun _ hz => Set.mem_univ_pi.mp hz i
  have hMatrix : ContinuousOn M K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    refine (continuousOn_iff_continuous_domRestrict (f := fun z => M z i j)).mp ?_
    rcases i with i|i <;> rcases j with j|j
    · change ContinuousOn (fun z => p t (x i) (z (rnk.symm (.inl j)))) K
      exact (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩).comp
        (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z =>
        mhat (z (rnk.symm (.inr j))) * (Fc t (x i) (z (rnk.symm (.inr j)))-s i j)) K
      apply ContinuousOn.mul
      · exact (R.scaleDensity_continuousOn hc k).comp
          (continuous_apply _).continuousOn (hCoord _)
      · apply ContinuousOn.sub _ continuousOn_const
        have hCDF : ContinuousOn (Fc t (x i)) I := fun r hr =>
          (actual_absorbedCDF_terminal_deriv F R hNull hc hk ht ⟨x i,hx i⟩ ⟨r,hr⟩).continuousAt.continuousWithinAt
        exact hCDF.comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => -(mhat (y i))⁻¹ *
        deriv (fun u => p t u (z (rnk.symm (.inl j)))) (y i)) K
      apply ContinuousOn.mul continuousOn_const
      exact (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp
        (continuous_const.prodMk (continuous_apply _)).continuousOn (fun z hz => ⟨hy i,hCoord _ hz⟩)
    · change ContinuousOn (fun z => pd t (y i) (z (rnk.symm (.inr j)))) K
      exact (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkdual
        ht ⟨y i,hy i⟩).comp (continuous_apply _).continuousOn (hCoord _)
  exact continuous_id.matrix_det.comp_continuousOn hMatrix

/-- The actual initial trace with time and source coordinates tending
jointly to zero and a strictly interlacing configuration. -/
theorem tendsto_actualLifetimeBlock_initial_trace_of_tendsto
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠ t in L, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l v w r : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r) (hJ : Icc l r ⊆ I)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) L (𝓝 (y j)))
    (hStartK : ∀ᶠ t in L, (∀ i, (ξ t i).val ∈ Icc v w) ∧ (∀ j, (η t j).val ∈ Icc v w))
    (hStrict : StrictMono (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (W : Set (Fin m → ℝ)) (hW : MeasurableSet W)
    (hWz : W ∈ 𝓝 (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (hKW : W ⊆ Set.univ.pi fun _ : Fin m => Icc v w) (hMon : ∀ z ∈ W, Monotone z)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |f z| ≤ C) :
    let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
    Tendsto (fun t => ∫ z in W, f z * diffusionBlockDensity s (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      L (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let K := Set.univ.pi fun _ : Fin m => Icc v w
  let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
  let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
  let X (z : Fin m → ℝ) (i : Fin nx) := z (rnk.symm (.inl i))
  let Y (z : Fin m → ℝ) (j : Fin ny) := z (rnk.symm (.inr j))
  let z₀ := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let xt (t : T) (i : Fin nx) := (ξ t i).val
  let yt (t : T) (j : Fin ny) := (η t j).val
  let zt (t : T) := Sum.elim (xt t) (yt t) ∘ rnk
  let det (t : T) (z : Fin m → ℝ) :=
    diffusionBlockDensity s (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat (xt t) (X z) (yt t) (Y z)
  let diag (t : T) (z : Fin m → ℝ) :=
    (∏ i, p (τ t) (xt t i) (X z i))*(∏ j, pd (τ t) (yt t j) (Y z j))
  let Q (t : T) := ∫ z in W, f z * det t z ∂μ
  let D (t : T) := ∫ z in W, f z * diag t z ∂μ
  have hKI : Icc v w ⊆ I := (Icc_subset_Icc hlv.le hwr.le).trans hJ
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKsub : K ⊆ Set.univ.pi fun _ : Fin m => I := fun _ hz =>
    Set.mem_univ_pi.mpr fun i => hKI (Set.mem_univ_pi.mp hz i)
  have hProj (z : Fin m → ℝ) (i : Fin m) : Sum.elim (X z) (Y z) (rnk i) = z i := by
    have he : rnk.symm (rnk i) = i := rnk.symm_apply_apply i
    rcases h : rnk i with j|j
    · simpa only [h,Sum.elim_inl,X] using congrArg z he
    · simpa only [h,Sum.elim_inr,Y] using congrArg z he
  have hDiag : Tendsto D L (𝓝 (f z₀)) :=
    tendsto_actualLifetimeBlock_rank_diagonal_of_tendsto F G R hNull hc hk hτ hPos
      rnk x y ξ η hξ hη W hW hWz f hf.measurable hf.continuousAt hC hb
  obtain ⟨δ,hδ,hδz⟩ := strictMono_exists_small_separation z₀ hStrict
  have hzT (i : Fin m) : Tendsto (fun t => zt t i) L (𝓝 (z₀ i)) := by
    rcases h : rnk i with j|j
    · simpa only [zt,z₀,xt,Function.comp_def,h,Sum.elim_inl] using
        continuous_subtype_val.continuousAt.tendsto.comp (hξ j)
    · simpa only [zt,z₀,yt,Function.comp_def,h,Sum.elim_inr] using
        continuous_subtype_val.continuousAt.tendsto.comp (hη j)
  have hGap : ∀ᶠ t in L, ∀ i j : Fin m, i < j → 2*δ < zt t j-zt t i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((hzT j).sub (hzT i)).eventually (Ioi_mem_nhds (hδz i j hij)) |>.mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨A,hA,hBound⟩ := actualLifetimeBlock_compact_initial_error_of_gap
    F G R hNull hc hk rnk hlv hvw hwr hJ hδ
  have hLt : ∀ᶠ t in L, τ t < 1 := hτ.eventually (Iio_mem_nhds zero_lt_one)
  have hfAbs : Integrable (fun z => |f z|) (μ.restrict W) :=
    (hf.abs.continuousOn.integrableOn_compact hK).mono_set hKW
  have hEstimate : ∀ᶠ t in L,
      |Q t-D t| ≤ A*(τ t:ℝ)*(∫ z in W, |f z| ∂μ) := by
    filter_upwards [hPos,hLt,hStartK,hGap] with t ht ht₁ hKₜ hgₜ
    have hQ : Integrable (fun z => f z * det t z) (μ.restrict W) :=
      ((hf.continuousOn.mul
        ((actualLifetimeBlock_continuousOn_terminal F G R hNull hc hk rnk s ht (xt t) (yt t)
          (fun i => hKI (hKₜ.1 i)) (fun j => hKI (hKₜ.2 j))).mono hKsub)).integrableOn_compact hK).mono_set hKW
    have hDcont : ContinuousOn (diag t) K := by
      dsimp only [diag]
      apply ContinuousOn.mul <;> apply continuousOn_finsetProd <;> intro i _
      · exact (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk
          ht (ξ t i)).comp (continuous_apply _).continuousOn
            (fun _ hz => Set.mem_univ_pi.mp (hKsub hz) _)
      · exact (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkdual
          ht (η t i)).comp (continuous_apply _).continuousOn
            (fun _ hz => Set.mem_univ_pi.mp (hKsub hz) _)
    have hD : Integrable (fun z => f z * diag t z) (μ.restrict W) :=
      ((hf.continuousOn.mul hDcont).integrableOn_compact hK).mono_set hKW
    have hAE : ∀ᵐ z ∂μ.restrict W, ‖f z*det t z-f z*diag t z‖ ≤ A*(τ t:ℝ)*|f z| := by
      filter_upwards [ae_restrict_mem hW] with z hz
      have hKz := Set.mem_univ_pi.mp (hKW hz)
      have hMon' : Monotone (Sum.elim (X z) (Y z) ∘ rnk) := by
        rw [show Sum.elim (X z) (Y z) ∘ rnk = z from funext (hProj z)]
        exact hMon z hz
      have hErr : |det t z-diag t z| ≤ A*(τ t:ℝ) :=
        hBound (τ t) ht ht₁.le (xt t) (yt t) hKₜ.1 hKₜ.2 hgₜ
          (X z) (Y z) (fun _ => hKz _) (fun _ => hKz _) hMon'
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_comm (A*(τ t:ℝ))]
      exact mul_le_mul_of_nonneg_left hErr (abs_nonneg _)
    calc
      |Q t-D t| = ‖∫ z in W, f z*det t z-f z*diag t z ∂μ‖ := by
        rw [integral_sub hQ hD,Real.norm_eq_abs]
      _ ≤ ∫ z in W, A*(τ t:ℝ)*|f z| ∂μ :=
        norm_integral_le_of_norm_le (hfAbs.const_mul _) hAE
      _ = _ := integral_const_mul _ _
  have hT : Tendsto (fun t => (τ t:ℝ)) L (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hτ
  have hTBound :
      Tendsto (fun t => A*(τ t:ℝ)*(∫ z in W, |f z| ∂μ)) L (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul hT).mul tendsto_const_nhds
  have hErr : Tendsto (fun t => Q t-D t) L (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTBound
      (Eventually.of_forall fun _ => abs_nonneg _) hEstimate
  simpa only [sub_add_cancel,zero_add,Q,det,X,Y,s,μ,xt,yt,z₀] using hErr.add hDiag

/-- For a strictly interlacing starting point, the exact block density
has initial trace the unit mass at that point on any measurable sorted
terminal neighbourhood contained in a compact interior product. -/
theorem tendsto_actualLifetimeBlock_initial_trace
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l v w r : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r) (hJ : Icc l r ⊆ I)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hx : ∀ i, x i ∈ Icc v w) (hy : ∀ i, y i ∈ Icc v w)
    (hStrict : StrictMono (Sum.elim x y ∘ rnk))
    (W : Set (Fin m → ℝ)) (hW : MeasurableSet W) (hWz : W ∈ 𝓝 (Sum.elim x y ∘ rnk))
    (hKW : W ⊆ Set.univ.pi fun _ : Fin m => Icc v w) (hMon : ∀ z ∈ W, Monotone z)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |f z| ≤ C) :
    let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
    Tendsto (fun t : ℝ≥0 => ∫ z in W, f z * diffusionBlockDensity s (p t) (Fc t) (pd t) mhat
        x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f (Sum.elim x y ∘ rnk))) := by
  have hKI : Icc v w ⊆ I := (Icc_subset_Icc hlv.le hwr.le).trans hJ
  let X (i : Fin nx) : I := ⟨x i,hKI (hx i)⟩
  let Y (i : Fin ny) : I := ⟨y i,hKI (hy i)⟩
  exact tendsto_actualLifetimeBlock_initial_trace_of_tendsto F G R hNull hc hk
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin rnk hlv hvw hwr hJ
    X Y (fun _ => X) (fun _ => Y) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => ⟨hx,hy⟩) hStrict W hW hWz hKW hMon f hf hC hb

end InterlacingDiffusions.Stochastic.ScalarStartLaw
