module

public import InterlacingDiffusions.Kernel.StrictBlockInitialError
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSmallTimeRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLifetimeBlockInitialTrace

/-! The strict compact initial trace of the literal one-wall continued
determinant in the source coordinate rank. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => (fun t => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v)
local notation "Fc" => F.absorbedRealCDF
local notation "mhat" => scalarScaleDensity a b c k
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "pd" => actualLifetimeRegularDensity G R.dual hNull hc hkhat

include U q₀ huv hEnd in
/-- The actual continued determinant differs from its diagonal product
by a uniform (O(t)) on compact interior coordinates with a strict
lower gap on the initial rank. -/
theorem actualOneWallBlock_compact_initial_error_of_gap
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l α β r : ℝ} (hl : l < α) (hαβ : α ≤ β) (hr : β < r) (hJ : Icc l r ⊆ I)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (x : Fin nx → ℝ) (y : Fin ny → ℝ),
      (∀ i, x i ∈ Icc α β) → (∀ i, y i ∈ Icc α β) →
      (∀ i j : Fin m, i < j → 2*δ < Sum.elim x y (rnk j)-Sum.elim x y (rnk i)) →
      ∀ (xp : Fin nx → ℝ) (yp : Fin ny → ℝ),
      (∀ i, xp i ∈ Icc α β) → (∀ i, yp i ∈ Icc α β) → Monotone (Sum.elim xp yp ∘ rnk) →
      let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
      |diffusionBlockDensity s (p t) (Fc t) (pd t) mhat x xp y yp -
        (∏ i, p t (x i) (xp i))*(∏ j, pd t (y j) (yp j))| ≤ C*(t:ℝ) := by
  have hK := (Icc_subset_Icc hl.le hr.le).trans hJ
  obtain ⟨A,hA,AC,hAC,hPrime⟩ := F.actualOneWallBlockA_local_separated_small_time_bounds
    U G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hl hαβ hr hJ hδ
  obtain ⟨D₁,hD₁,DC,hDC,hDual⟩ := F.actualOneWallBlockCD_local_separated_small_time_bounds
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hl hαβ hr hJ hδ
  obtain ⟨B₀,hB₀,BC,hBC,hUpper,hUpperS⟩ :=
    F.absorbedRealCDF_B_entry_bounds_insertWall U R D hc (k := k) hαβ hK hδ
  let H := A+D₁+B₀
  let d := 2*(m-1)+1
  let S := AC d+DC d+BC d
  have hH : 0 ≤ H := add_nonneg (add_nonneg hA hD₁) hB₀
  have hS : 0 ≤ S := add_nonneg (add_nonneg (hAC d) (hDC d)) (hBC d)
  have hAH : A ≤ H := by dsimp [H]; linarith
  have hDH : D₁ ≤ H := by dsimp [H]; linarith
  have hBH : B₀ ≤ H := by dsimp [H]; linarith
  have hAS : AC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  have hDS : DC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  have hBS : BC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  refine ⟨m.factorial * (H^(m-1)*S),by positivity,?_⟩
  intro t ht ht₁ x y hx hy hGap xp yp hxp hyp hMon
  let τ : ℝ := t
  have hT : 0 < τ := NNReal.coe_pos.mpr ht
  have hT₁ : τ ≤ 1 := by exact_mod_cast ht₁
  let L₀ := H/τ^2
  let N := S*τ^d
  have hL₀ : 0 ≤ L₀ := div_nonneg hH (by positivity)
  have hN : 0 ≤ N := mul_nonneg hS (by positivity)
  have hBL : B₀ ≤ L₀ := by
    apply (le_div_iff₀ (pow_pos hT 2)).mpr
    exact (mul_le_of_le_one_right hB₀ (pow_le_one₀ hT.le hT₁)).trans hBH
  have hAEntry (i j : Fin nx) : |p t (x i) (xp j)| ≤ L₀ :=
    ((hPrime t ht ht₁ ⟨x i,hK (hx i)⟩ ⟨xp j,hK (hxp j)⟩ (hx i) (hxp j)).1).trans
      (div_le_div_of_nonneg_right hAH (by positivity))
  have hBEntry (i : Fin nx) (j : Fin ny) (e : ℝ) (he : e=0 ∨ e=1) :
      |mhat (yp j)*(Fc t (x i) (yp j)-e)| ≤ L₀ :=
    (hUpper t ⟨x i,hK (hx i)⟩ (hx i) (yp j) (hyp j) e he).trans hBL
  have hCEntry (i : Fin ny) (j : Fin nx) : |BlockFormula.C (p t) mhat y xp i j| ≤ L₀ :=
    ((hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨xp j,hK (hxp j)⟩ (hy i) (hxp j)).1).trans
      (div_le_div_of_nonneg_right hDH (by positivity))
  have hDEntry (i j : Fin ny) : |pd t (y i) (yp j)| ≤ L₀ :=
    ((hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨yp j,hK (hyp j)⟩ (hy i) (hyp j)).2.1).trans
      (div_le_div_of_nonneg_right hDH (by positivity))
  have hAsep (i j : Fin nx) (hsep : δ ≤ |xp j-x i|) : |p t (x i) (xp j)| ≤ N :=
    ((hPrime t ht ht₁ ⟨x i,hK (hx i)⟩ ⟨xp j,hK (hxp j)⟩ (hx i) (hxp j)).2 hsep d).trans
      (mul_le_mul_of_nonneg_right hAS (by positivity))
  have hBsep (i : Fin nx) (j : Fin ny) (hsep : δ ≤ |yp j-x i|) :
      |mhat (yp j)*(Fc t (x i) (yp j)-(if x i ≤ yp j then 1 else 0))| ≤ N :=
    (hUpperS t ⟨x i,hK (hx i)⟩ (hx i) (yp j) (hyp j) hsep d).trans
      (mul_le_mul_of_nonneg_right hBS (by positivity))
  have hCsep (i : Fin ny) (j : Fin nx) (hsep : δ ≤ |xp j-y i|) :
      |BlockFormula.C (p t) mhat y xp i j| ≤ N :=
    (((hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨xp j,hK (hxp j)⟩ (hy i) (hxp j)).2.2 hsep d).1).trans
      (mul_le_mul_of_nonneg_right hDS (by positivity))
  have hDsep (i j : Fin ny) (hsep : δ ≤ |yp j-y i|) : |pd t (y i) (yp j)| ≤ N :=
    (((hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨yp j,hK (hyp j)⟩ (hy i) (hyp j)).2.2 hsep d).2).trans
      (mul_le_mul_of_nonneg_right hDS (by positivity))
  have hEstimate := abs_diffusionBlockDensity_sub_diagonal_le_of_rank rnk
    (p t) (Fc t) (pd t) mhat x xp y yp hδ.le hL₀ hN hMon hGap
    hAEntry hBEntry hCEntry hDEntry hAsep hBsep hCsep hDsep
  refine hEstimate.trans_eq ?_
  dsimp [L₀,N,d,τ]
  rw [div_pow,← pow_mul,pow_add,pow_one]
  field_simp [hT.ne']

private theorem continuousOn_fixed_start_slice {Q : ℝ≥0 → ℝ → ℝ → ℝ} {J K : Set ℝ}
    (hQ : ContinuousOn (fun w : ℝ × ℝ × ℝ => Q w.1.toNNReal w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (J ×ˢ K))) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ J) :
    ContinuousOn (Q t x) K := by
  let g (y : ℝ) := ((t : ℝ),x,y)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def,g,Real.toNNReal_coe] using
    hQ.comp hg.continuousOn (fun y hy => ⟨NNReal.coe_pos.mpr ht,hx,hy⟩)

include q₀ huv hEnd in
/-- At a fixed positive time the actual continued block is continuous
in every interior terminal coordinate. -/
theorem actualOneWallBlock_continuousOn_terminal
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny) (s : Matrix (Fin nx) (Fin ny) ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    ContinuousOn (fun z => diffusionBlockDensity s (p t) (Fc t) (pd t) mhat
      x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j))))
      (univ.pi fun _ : Fin m => I) := by
  let K := univ.pi fun _ : Fin m => I
  let M (z : Fin m → ℝ) := diffusionBlockMatrix s (p t) (Fc t) (pd t) mhat
    x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j)))
  have hCoord (i : Fin m) : MapsTo (fun z : Fin m → ℝ => z i) K I :=
    fun _ hz => mem_univ_pi.mp hz i
  have hA (x : ℝ) (hx : x ∈ I) : ContinuousOn (p t x) I :=
    F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      ht u v ⟨x,hx⟩ huv.le
  have hB (x : ℝ) (hx : x ∈ I) : ContinuousOn (Fc t x) I := fun z hz =>
    (F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd ht
      u v ⟨x,hx⟩ ⟨z,hz⟩ huv).continuousAt.continuousWithinAt
  have hC (y : ℝ) (hy : y ∈ I) : ContinuousOn (diffusionTerminalC (p t) mhat y) I :=
    continuousOn_fixed_start_slice (Q := fun t => diffusionTerminalC (p t) mhat)
      (F.diffusionTerminalC_joint_continuousOn G hNull R D L hb hρ hNoise hc hk
        q₀.property hEnd u v huv) ht hy
  have hMatrix : ContinuousOn M K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    refine (continuousOn_iff_continuous_domRestrict (f := fun z => M z i j)).mp ?_
    rcases i with i|i <;> rcases j with j|j
    · change ContinuousOn (fun z => p t (x i) (z (rnk.symm (.inl j)))) K
      exact (hA (x i) (hx i)).comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => mhat (z (rnk.symm (.inr j))) *
        (Fc t (x i) (z (rnk.symm (.inr j)))-s i j)) K
      have hs : ContinuousOn (fun z => mhat z * (Fc t (x i) z-s i j)) I :=
        (R.scaleDensity_continuousOn hc k).mul ((hB (x i) (hx i)).sub continuousOn_const)
      exact hs.comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => diffusionTerminalC (p t) mhat (y i) (z (rnk.symm (.inl j)))) K
      exact (hC (y i) (hy i)).comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => pd t (y i) (z (rnk.symm (.inr j)))) K
      exact (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkhat
        ht ⟨y i,hy i⟩).comp (continuous_apply _).continuousOn (hCoord _)
  exact continuous_id.matrix_det.comp_continuousOn hMatrix

include U q₀ huv hEnd in
/-- For the actual continued determinant, the strict compact initial
trace holds jointly with time and moving interior starts. -/
theorem tendsto_actualOneWallBlock_initial_trace_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l α β r : ℝ} (hlv : l < α) (hvw : α ≤ β) (hwr : β < r) (hJ : Icc l r ⊆ I)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) S (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) S (𝓝 (y j)))
    (hStartK : ∀ᶠ t in S, (∀ i, (ξ t i).val ∈ Icc α β) ∧ (∀ j, (η t j).val ∈ Icc α β))
    (hStrict : StrictMono (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (J : Set (Fin m → ℝ)) (hW : MeasurableSet J)
    (hWz : J ∈ 𝓝 (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (hKW : J ⊆ Set.univ.pi fun _ : Fin m => Icc α β) (hMon : ∀ z ∈ J, Monotone z)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hTest : ∀ z, |f z| ≤ C) :
    let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
    Tendsto (fun t => ∫ z in J, f z * diffusionBlockDensity s (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      S (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let K := Set.univ.pi fun _ : Fin m => Icc α β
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
  let Q (t : T) := ∫ z in J, f z * det t z ∂μ
  let Qdiag (t : T) := ∫ z in J, f z * diag t z ∂μ
  have hKI : Icc α β ⊆ I := (Icc_subset_Icc hlv.le hwr.le).trans hJ
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKsub : K ⊆ Set.univ.pi fun _ : Fin m => I := fun _ hz =>
    Set.mem_univ_pi.mpr fun i => hKI (Set.mem_univ_pi.mp hz i)
  have hProj (z : Fin m → ℝ) (i : Fin m) : Sum.elim (X z) (Y z) (rnk i) = z i := by
    have he : rnk.symm (rnk i) = i := rnk.symm_apply_apply i
    rcases h : rnk i with j|j
    · simpa only [h,Sum.elim_inl,X] using congrArg z he
    · simpa only [h,Sum.elim_inr,Y] using congrArg z he
  have hDiag : Tendsto Qdiag S (𝓝 (f z₀)) :=
    F.tendsto_actualOneWallBlock_rank_diagonal_of_tendsto U G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd hτ hPos rnk x y ξ η hξ hη J hW hWz
      (hKW.trans hKsub) f hf.measurable hf.continuousAt hC hTest
  obtain ⟨δ,hδ,hδz⟩ := strictMono_exists_small_separation z₀ hStrict
  have hzT (i : Fin m) : Tendsto (fun t => zt t i) S (𝓝 (z₀ i)) := by
    rcases h : rnk i with j|j
    · simpa only [zt,z₀,xt,Function.comp_def,h,Sum.elim_inl] using
        continuous_subtype_val.continuousAt.tendsto.comp (hξ j)
    · simpa only [zt,z₀,yt,Function.comp_def,h,Sum.elim_inr] using
        continuous_subtype_val.continuousAt.tendsto.comp (hη j)
  have hGap : ∀ᶠ t in S, ∀ i j : Fin m, i < j → 2*δ < zt t j-zt t i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((hzT j).sub (hzT i)).eventually (Ioi_mem_nhds (hδz i j hij)) |>.mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨A,hA,hBound⟩ := F.actualOneWallBlock_compact_initial_error_of_gap
    U G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd rnk hlv hvw hwr hJ hδ
  have hLt : ∀ᶠ t in S, τ t < 1 := hτ.eventually (Iio_mem_nhds zero_lt_one)
  have hfAbs : Integrable (fun z => |f z|) (μ.restrict J) :=
    (hf.abs.continuousOn.integrableOn_compact hK).mono_set hKW
  have hEstimate : ∀ᶠ t in S,
      |Q t-Qdiag t| ≤ A*(τ t:ℝ)*(∫ z in J, |f z| ∂μ) := by
    filter_upwards [hPos,hLt,hStartK,hGap] with t ht ht₁ hKₜ hgₜ
    have hQ : Integrable (fun z => f z * det t z) (μ.restrict J) :=
      ((hf.continuousOn.mul
        ((F.actualOneWallBlock_continuousOn_terminal G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd rnk s ht (xt t) (yt t)
          (fun i => hKI (hKₜ.1 i)) (fun j => hKI (hKₜ.2 j))).mono hKsub)).integrableOn_compact hK).mono_set hKW
    have hDcont : ContinuousOn (diag t) K := by
      dsimp only [diag]
      apply ContinuousOn.mul <;> apply continuousOn_finsetProd <;> intro i _
      · exact (F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hNoise hc hk
          q₀.property hEnd ht u v (ξ t i) huv.le).comp (continuous_apply _).continuousOn
            (fun _ hz => Set.mem_univ_pi.mp (hKsub hz) _)
      · exact (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkhat
          ht (η t i)).comp (continuous_apply _).continuousOn
            (fun _ hz => Set.mem_univ_pi.mp (hKsub hz) _)
    have hD : Integrable (fun z => f z * diag t z) (μ.restrict J) :=
      ((hf.continuousOn.mul hDcont).integrableOn_compact hK).mono_set hKW
    have hAE : ∀ᵐ z ∂μ.restrict J, ‖f z*det t z-f z*diag t z‖ ≤ A*(τ t:ℝ)*|f z| := by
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
      |Q t-Qdiag t| = ‖∫ z in J, f z*det t z-f z*diag t z ∂μ‖ := by
        rw [integral_sub hQ hD,Real.norm_eq_abs]
      _ ≤ ∫ z in J, A*(τ t:ℝ)*|f z| ∂μ :=
        norm_integral_le_of_norm_le (hfAbs.const_mul _) hAE
      _ = _ := integral_const_mul _ _
  have hT : Tendsto (fun t => (τ t:ℝ)) S (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hτ
  have hTBound :
      Tendsto (fun t => A*(τ t:ℝ)*(∫ z in J, |f z| ∂μ)) S (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul hT).mul tendsto_const_nhds
  have hErr : Tendsto (fun t => Q t-Qdiag t) S (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTBound
      (Eventually.of_forall fun _ => abs_nonneg _) hEstimate
  simpa only [sub_add_cancel,zero_add,Q,det,X,Y,s,μ,xt,yt,z₀] using hErr.add hDiag

include U q₀ huv hEnd in
/-- The initial trace against a continuous compact test on the chamber.
Its compact support lies in the physical interior product. Every
coordinate of the limiting start is strictly ordered. -/
theorem tendsto_actualOneWallBlock_initial_trace_compact_test_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) S (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) S (𝓝 (y j)))
    (hStrict : StrictMono (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ scalarInteriorProduct I m) :
    let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
    Tendsto (fun t => ∫ z in weakChamber m, f z *
      diffusionBlockDensity s (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      S (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let z₀ := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let K₀ := insert z₀ (tsupport f)
  let K := ⋃ i : Fin m, (fun z => z i) '' K₀
  have hzI : z₀ ∈ scalarInteriorProduct I m := by
    intro i
    rcases h : rnk i with j|j
    · simpa only [z₀,Function.comp_apply,h,Sum.elim_inl] using (x j).property
    · simpa only [z₀,Function.comp_apply,h,Sum.elim_inr] using (y j).property
  have hK₀I : K₀ ⊆ scalarInteriorProduct I m :=
    insert_subset_iff.mpr ⟨hzI,hfI⟩
  have hK : IsCompact K :=
    isCompact_iUnion (fun i => (hfC.isCompact.insert z₀).image (continuous_apply i))
  have hKI : K ⊆ I := by
    intro z hz
    obtain ⟨i,β,hw,rfl⟩ := mem_iUnion.mp hz
    exact hK₀I hw i
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
  let α := E.lower N
  let β := E.upper N
  have hvw : α < β := (E.lower_initial N).trans (E.upper_initial N)
  obtain ⟨M,hM⟩ := E.eventually_contains_compact (K := Icc α β) isCompact_Icc (E.inside N)
  let l := E.lower M
  let r := E.upper M
  have hlv : l < α := (hM M le_rfl ⟨le_rfl,hvw.le⟩).1
  have hwr : β < r := (hM M le_rfl ⟨hvw.le,le_rfl⟩).2
  have hK₀vw (z : Fin m → ℝ) (hz : z ∈ K₀) (i : Fin m) : z i ∈ Ioo α β :=
    hN N le_rfl (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩)
  have hz₀ (i : Fin m) : z₀ i ∈ Ioo α β := hK₀vw z₀ (mem_insert _ _) i
  have hx (i : Fin nx) : (x i).val ∈ Ioo α β := by
    simpa only [z₀,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using
      hz₀ (rnk.symm (.inl i))
  have hy (j : Fin ny) : (y j).val ∈ Ioo α β := by
    simpa only [z₀,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] using
      hz₀ (rnk.symm (.inr j))
  have hξK (i : Fin nx) : ∀ᶠ t in S, (ξ t i).val ∈ Icc α β :=
    ((continuous_subtype_val.continuousAt.tendsto.comp (hξ i)).eventually
      (Ioo_mem_nhds (hx i).1 (hx i).2)).mono (fun _ h => Ioo_subset_Icc_self h)
  have hηK (j : Fin ny) : ∀ᶠ t in S, (η t j).val ∈ Icc α β :=
    ((continuous_subtype_val.continuousAt.tendsto.comp (hη j)).eventually
      (Ioo_mem_nhds (hy j).1 (hy j).2)).mono (fun _ h => Ioo_subset_Icc_self h)
  let C := Set.univ.pi (fun _ : Fin m => Icc α β)
  let J := weakChamber m ∩ C
  have hWeak : MeasurableSet (weakChamber m) := by
    have h : IsClosed (weakChamber m) := by
      change IsClosed {z : Fin m → ℝ | ∀ i j, i ≤ j → z i ≤ z j}
      simp only [ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      apply isClosed_iInter
      intro _
      exact isClosed_le (continuous_apply i) (continuous_apply j)
    exact h.measurableSet
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hW : MeasurableSet J := hWeak.inter hC
  have hWz : J ∈ 𝓝 z₀ := by
    apply Filter.mem_of_superset
      (((isOpen_strictChamber m).inter (isOpen_scalarInteriorProduct isOpen_Ioo m)).mem_nhds
        ⟨hStrict,hz₀⟩)
    exact fun _ h => ⟨h.1.monotone,Set.mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (h.2 i)⟩
  obtain ⟨A,hA⟩ := hf.bounded_above_of_compact_support hfC
  have hAbs (z : Fin m → ℝ) : |f z| ≤ A := by simpa only [Real.norm_eq_abs] using hA z
  have h₀ : 0 ≤ A := (abs_nonneg _).trans (hAbs z₀)
  have hTrace := F.tendsto_actualOneWallBlock_initial_trace_of_tendsto U G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd hτ hPos
    rnk hlv hvw.le hwr (E.inside M) x y ξ η hξ hη
    ((eventually_all.mpr hξK).and (eventually_all.mpr hηK))
    hStrict J hW hWz (fun _ h => h.2) (fun _ h => h.1) f hf h₀ hAbs
  apply hTrace.congr'
  apply Eventually.of_forall
  intro t
  dsimp only [J]
  rw [inter_comm,← Measure.restrict_restrict hC]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hzero : f z = 0 := by
    by_contra hne
    have hzin : z ∈ K₀ := mem_insert_of_mem _ (subset_tsupport f hne)
    exact hz (Set.mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hK₀vw z hzin i))
  rw [hzero,zero_mul]

include U q₀ huv hEnd in
/-- Joint strict initial trace for the actual unequal-size determinant
in equation (12), with the weak ordered terminal chamber. -/
theorem tendsto_actualOneWallUnequalBlock_initial_trace_compact_test
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {n : ℕ} (x : Fin (n+1) → I) (y : Fin n → I)
    (ξ : T → Fin (n+1) → I) (η : T → Fin n → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) S (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) S (𝓝 (y j)))
    (hStrict : ∀ i, (x i.castSucc).val < (y i).val ∧ (y i).val < (x i.succ).val)
    (f : (Fin (2*n+1) → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ scalarInteriorProduct I (2*n+1)) :
    let rnk := unequalFlowRankEquiv n
    Tendsto (fun t => ∫ z in weakChamber (2*n+1), f z *
      BlockFormula.unequalDensity (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin (2*n+1) => (volume : Measure ℝ)))
      S (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  have h := F.tendsto_actualOneWallBlock_initial_trace_compact_test_of_tendsto
    U G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hτ hPos (unequalFlowRankEquiv n) x y ξ η hξ hη
    (strictMono_unequalFlowRankEquiv _ _ hStrict) f hf hfC hfI
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,
    unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
