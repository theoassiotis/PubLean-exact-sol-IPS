module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLifetimeBlockInitialTrace

/-! The true two-wall determinant has the strict compact initial trace
of the diffusion block in equation (12). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R

variable {c d : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  {D' : ScalarInteriorExhaustion (Ioo l u) d}
  (U : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D' hB ℱ hBa hind)
  (hd : d ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "Fc" => F.reflectedClosedRealCDF hlu
local notation "mhat" => scalarScaleDensity a b ((l+u)/2) 1
local notation "shat" => scalarScaleDensity E.diffusion E.dualDrift d k
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "pd" => actualLifetimeRegularDensity G Rd hNull hd hk

/-- The literal C and D rows have the killed-dual inverse-square
envelope and off-diagonal decay on compact interior windows. -/
theorem twoRegularBlockCD_local_separated_small_time_bounds
    {v α β w ε : ℝ} (hv : v < α) (hαβ : α ≤ β) (hw : β < w)
    (hJ : Icc v w ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (y z : I), y.val ∈ Icc α β → z.val ∈ Icc α β →
        |diffusionTerminalC (p t) mhat y.val z.val| ≤ M/(t:ℝ)^2 ∧
        |pd t y.val z.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |z.val-y.val| → ∀ n,
          |diffusionTerminalC (p t) mhat y.val z.val| ≤ C n*(t:ℝ)^n ∧
          |pd t y.val z.val| ≤ C n*(t:ℝ)^n) := by
  let Cdual (t : ℝ≥0) (z y : ℝ) := scalarBlockCEntry E.diffusion E.dualDrift d k
    (fun (s w : ℝ) => pd s.toNNReal w y) (t : ℝ) z
  obtain ⟨A,hA,A₀,hA₀,hTail⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    G Rd hNull hd hk hv hαβ hw hJ hε
  have hK := (Icc_subset_Icc hv.le hw.le).trans hJ
  have hScale : ContinuousOn shat (Icc α β) :=
    (((dualInteriorRegular (E := E)).scaleDensity_continuousOn hd k).mono hK)
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hScale
  have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  have hMInv : ContinuousOn (fun z => (mhat z)⁻¹) (Icc α β) :=
    ((R.scaleDensity_continuousOn hc 1).mono hK).inv₀
      (fun z _ => (scalarScaleDensity_pos a b ((l+u)/2) (by norm_num) z).ne')
  obtain ⟨T,hT⟩ := isCompact_Icc.exists_bound_of_continuousOn hMInv
  let K := 1+max S 0*max T 0
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hTransfer (t : ℝ≥0) (ht : 0 < t) (y z : I)
      (hy : y.val ∈ Icc α β) (hz : z.val ∈ Icc α β) :
      |diffusionTerminalC (p t) mhat y.val z.val| ≤ K*|Cdual t z.val y.val| := by
    have hEq := F.twoRegular_diffusionTerminalC_eq_dual_deriv hlu hNull L hb R G hd hk ht mhat y z
    have hp := scalarScaleDensity_pos E.diffusion E.dualDrift d hk z.val
    have hEq' : |deriv (fun w => pd t w y.val) z.val| = |shat z.val| * |Cdual t z.val y.val| := by
      simp only [Cdual,scalarBlockCEntry,Real.toNNReal_coe,abs_mul,abs_neg,abs_inv,abs_of_pos hp]
      rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    have hSb : |shat z.val| ≤ max S 0 := (hS _ hz).trans (le_max_left _ _)
    have hTb : |(mhat y.val)⁻¹| ≤ max T 0 := (hT _ hy).trans (le_max_left _ _)
    rw [hEq,div_eq_mul_inv,abs_mul,hEq']
    calc
      _ = (|shat z.val| * |(mhat y.val)⁻¹|) * |Cdual t z.val y.val| := by ring
      _ ≤ (max S 0*max T 0) * |Cdual t z.val y.val| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSb hTb (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
      _ ≤ K * |Cdual t z.val y.val| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  refine ⟨K*A,mul_nonneg hK₀ hA,fun n => K*A₀ n,fun n => mul_nonneg hK₀ (hA₀ n),?_⟩
  intro t ht ht₁ y z hy hz
  have hC := hTransfer t ht y z hy hz
  have hB := (hTail t ht ht₁ z y hz hy).2.1
  have hD := (hTail t ht ht₁ y z hy hz).1
  refine ⟨hC.trans ?_, hD.trans ?_, ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hB hK₀
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hA hK₁) (by positivity)
  · intro hSep n
    have hSep' : ε ≤ |y.val-z.val| := by rwa [abs_sub_comm]
    have hC' := ((hTail t ht ht₁ z y hz hy).2.2 hSep' n).2
    have hD' := ((hTail t ht ht₁ y z hy hz).2.2 hSep n).1
    exact ⟨hC.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC' hK₀),
      hD'.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hA₀ n) hK₁) (by positivity))⟩

include U in
/-- The actual continued determinant differs from its diagonal product
by a uniform (O(t)) on compact interior coordinates with a strict
lower gap on the initial rank. -/
theorem twoRegularBlock_compact_initial_error_of_gap
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {v α β w : ℝ} (hv : v < α) (hαβ : α ≤ β) (hw : β < w) (hJ : Icc v w ⊆ I)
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
  have hK := (Icc_subset_Icc hv.le hw.le).trans hJ
  obtain ⟨A,hA,AC,hAC,hPrime⟩ := F.reflectedLebesgueDensity_local_separated_small_time_bounds
    hlu hNull L hb R U hv hαβ hw hJ hδ
  obtain ⟨D₁,hD₁,DC,hDC,hDual⟩ := F.twoRegularBlockCD_local_separated_small_time_bounds
    hlu hNull L hb R G hd hk hv hαβ hw hJ hδ
  obtain ⟨B₀,hB₀,BC,hBC,hUpper,hUpperS⟩ :=
    F.reflectedClosedRealCDF_B_entry_bounds hlu hNull R U
      (show (l+u)/2 ∈ I from ⟨by linarith,by linarith⟩) (k := 1) hαβ hK hδ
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

/-- At a fixed positive time the actual continued block is continuous
in every interior terminal coordinate. -/
theorem twoRegularBlock_continuousOn_terminal
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny) (s : Matrix (Fin nx) (Fin ny) ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hy : ∀ i, y i ∈ I) :
    ContinuousOn (fun z => diffusionBlockDensity s (p t) (Fc t) (pd t) mhat
      x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j))))
      (univ.pi fun _ : Fin m => I) := by
  let K := univ.pi fun _ : Fin m => I
  let M (z : Fin m → ℝ) := diffusionBlockMatrix s (p t) (Fc t) (pd t) mhat
    x (fun i => z (rnk.symm (.inl i))) y (fun j => z (rnk.symm (.inr j)))
  have hCoord (i : Fin m) : MapsTo (fun z : Fin m → ℝ => z i) K I :=
    fun _ hz => mem_univ_pi.mp hz i
  have hA (x : ℝ) : ContinuousOn (p t x) I :=
    F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R ht x
  have hB (x : ℝ) : ContinuousOn (Fc t x) I := fun z hz =>
    (F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull L hb R ht x ⟨z,hz⟩).continuousAt.continuousWithinAt
  have hC (y : ℝ) (hy : y ∈ I) : ContinuousOn (diffusionTerminalC (p t) mhat y) I := by
    have hC : ContinuousOn (fun z => deriv (fun w => pd t w y) z / mhat y) I :=
      ((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G Rd hNull hd hk ht).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hy⟩)).div_const _
    exact hC.congr (fun z hz =>
      F.twoRegular_diffusionTerminalC_eq_dual_deriv hlu hNull L hb R G hd hk ht
        mhat ⟨y,hy⟩ ⟨z,hz⟩)
  have hMatrix : ContinuousOn M K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    refine (continuousOn_iff_continuous_domRestrict (f := fun z => M z i j)).mp ?_
    rcases i with i|i <;> rcases j with j|j
    · change ContinuousOn (fun z => p t (x i) (z (rnk.symm (.inl j)))) K
      exact (hA (x i)).comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => mhat (z (rnk.symm (.inr j))) *
        (Fc t (x i) (z (rnk.symm (.inr j)))-s i j)) K
      have hs : ContinuousOn (fun z => mhat z * (Fc t (x i) z-s i j)) I :=
        (R.scaleDensity_continuousOn (show (l+u)/2 ∈ I from ⟨by linarith,by linarith⟩) 1).mul ((hB (x i)).sub continuousOn_const)
      exact hs.comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => diffusionTerminalC (p t) mhat (y i) (z (rnk.symm (.inl j)))) K
      exact (hC (y i) (hy i)).comp (continuous_apply _).continuousOn (hCoord _)
    · change ContinuousOn (fun z => pd t (y i) (z (rnk.symm (.inr j)))) K
      exact (actualLifetimeRegularDensity_continuousOn_terminal G Rd hNull hd hk
        ht ⟨y i,hy i⟩).comp (continuous_apply _).continuousOn (hCoord _)
  exact continuous_id.matrix_det.comp_continuousOn hMatrix

include U in
/-- The actual continued A rows and killed D rows have a diagonal product
approximate identity on any measurable interior neighbourhood of the
ranked initial point. -/
theorem tendsto_twoRegularBlock_rank_diagonal_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) S (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) S (𝓝 (y j)))
    (J : Set (Fin m → ℝ)) (hJ : MeasurableSet J)
    (hJz : J ∈ 𝓝 (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (hJI : J ⊆ univ.pi (fun _ : Fin m => I))
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f)
    (hfz : ContinuousAt f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    {C : ℝ} (hC : 0 ≤ C) (hb₀ : ∀ v, |f v| ≤ C) :
    Tendsto (fun t => ∫ w in J, f w *
      ((∏ i, p (τ t) (ξ t i).val (w (rnk.symm (.inl i)))) *
        (∏ j, pd (τ t) (η t j).val (w (rnk.symm (.inr j))))) ∂
        Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) S
      (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let z := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let μ (t : T) (i : Fin m) : Measure ℝ :=
    Sum.elim (fun j => κ (τ t) (ξ t j).val) (fun j => G.kernel Rd (η t j,τ t)) (rnk i)
  let d (t : T) (i : Fin m) : ℝ → ℝ := Sum.elim
    (fun j => (Ioo l u).indicator (p (τ t) (ξ t j).val)) (fun j => pd (τ t) (η t j).val) (rnk i)
  have hMass (t : T) (i : Fin m) : μ t i univ ≤ 1 := by
    rcases h : rnk i with j|j
    · simp only [μ,h,Sum.elim_inl]
      exact F.ambientReflectedTimeKernel_mass_le_one hlu hNull L hb (τ t) (ξ t j).val
    · simpa only [μ,h,Sum.elim_inr] using G.kernel_mass_le_one Rd (η t j,τ t)
  have hBall (i : Fin m) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t => (μ t i).real (Metric.ball (z i) δ)) S (𝓝 1) := by
    rcases h : rnk i with j|j
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inl] using
        F.ambientReflectedTimeKernel_real_ball_tendsto_one_of_tendsto hlu hNull L hb R U (hξ j) hτ hδ
    · simpa only [μ,z,Function.comp_def,h,Sum.elim_inr] using
        lifetime_kernel_real_ball_tendsto_one_of_tendsto G Rd (hη j) hτ hδ
  have hProp (t : T) (ht : 0 < τ t) (i : Fin m) :
      Measurable (d t i) ∧ (∀ w, 0 ≤ d t i w) ∧
        μ t i = volume.withDensity (fun w => ENNReal.ofReal (d t i w)) := by
    rcases h : rnk i with j|j
    · have hP := F.indicator_reflectedLebesgueDensity_properties hlu hNull L hb R ht (ξ t j).val
      simpa only [μ,d,h,Sum.elim_inl] using And.intro hP.1 ⟨hP.2.1,hP.2.2.2⟩
    · have hM := (actualLifetimeRegularDensity_measurable G Rd hNull hd hk).comp
        (measurable_const.prodMk measurable_id :
          Measurable (fun w : ℝ => ((η t j,⟨τ t,ht⟩),w)))
      have hP := actualLifetimeRegularDensity_properties G Rd hNull hd hk ht
      simpa only [μ,d,h,Sum.elim_inr,Function.comp_def] using
        And.intro hM ⟨hP.2.1 (η t j), (hP.1 (η t j)).2⟩
  have hLimit := tendsto_diagonal_density_integral_of_subprobability μ d z hMass hBall
    (hPos.mono fun t ht i => (hProp t ht i).2.2)
    (hPos.mono fun t ht i => (hProp t ht i).1) (hPos.mono fun t ht i => (hProp t ht i).2.1)
    J hJ hJz f hf hfz hC hb₀
  apply hLimit.congr'
  apply Eventually.of_forall
  intro t
  apply setIntegral_congr_fun hJ
  intro w hw
  have hProd : (∏ i, d t i (w i)) =
      (∏ i, p (τ t) (ξ t i).val (w (rnk.symm (.inl i)))) *
        (∏ j, pd (τ t) (η t j).val (w (rnk.symm (.inr j)))) := by
    calc
      _ = ∏ i : Fin nx ⊕ Fin ny, Sum.elim (fun j => (Ioo l u).indicator (p (τ t) (ξ t j).val))
          (fun j => pd (τ t) (η t j).val) i (w (rnk.symm i)) :=
        Fintype.prod_equiv rnk _ _ (fun i => by simp [d])
      _ = _ := by
        rw [Fintype.prod_sum_type]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        exact indicator_of_mem (mem_univ_pi.mp (hJI hw) _) _
  exact congrArg (fun r => f w*r) hProd

include U in
/-- For the actual continued determinant, the strict compact initial
trace holds jointly with time and moving interior starts. -/
theorem tendsto_twoRegularBlock_initial_trace_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {v α β w : ℝ} (hlv : v < α) (hvw : α ≤ β) (hwr : β < w) (hJ : Icc v w ⊆ I)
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
    F.tendsto_twoRegularBlock_rank_diagonal_of_tendsto hlu hNull L hb R U G hd hk hτ hPos rnk x y ξ η hξ hη J hW hWz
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
  obtain ⟨A,hA,hBound⟩ := F.twoRegularBlock_compact_initial_error_of_gap
    hlu hNull L hb R U G hd hk rnk hlv hvw hwr hJ hδ
  have hLt : ∀ᶠ t in S, τ t < 1 := hτ.eventually (Iio_mem_nhds zero_lt_one)
  have hfAbs : Integrable (fun z => |f z|) (μ.restrict J) :=
    (hf.abs.continuousOn.integrableOn_compact hK).mono_set hKW
  have hEstimate : ∀ᶠ t in S,
      |Q t-Qdiag t| ≤ A*(τ t:ℝ)*(∫ z in J, |f z| ∂μ) := by
    filter_upwards [hPos,hLt,hStartK,hGap] with t ht ht₁ hKₜ hgₜ
    have hQ : Integrable (fun z => f z * det t z) (μ.restrict J) :=
      ((hf.continuousOn.mul
        ((F.twoRegularBlock_continuousOn_terminal hlu hNull L hb R G hd hk rnk s ht (xt t) (yt t)
          (fun j => hKI (hKₜ.2 j))).mono hKsub)).integrableOn_compact hK).mono_set hKW
    have hDcont : ContinuousOn (diag t) K := by
      dsimp only [diag]
      apply ContinuousOn.mul <;> apply continuousOn_finsetProd <;> intro i _
      · exact (F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R ht (ξ t i).val).comp (continuous_apply _).continuousOn
            (fun _ hz => Set.mem_univ_pi.mp (hKsub hz) _)
      · exact (actualLifetimeRegularDensity_continuousOn_terminal G Rd hNull hd hk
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

include U in
/-- The initial trace against a continuous compact test on the chamber.
Its compact support lies in the physical interior product. Every
coordinate of the limiting start is strictly ordered. -/
theorem tendsto_twoRegularBlock_initial_trace_compact_test_of_tendsto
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
  obtain ⟨N,hN⟩ := D.eventually_contains_compact hK hKI
  let α := D.lower N
  let β := D.upper N
  have hvw : α < β := (D.lower_initial N).trans (D.upper_initial N)
  obtain ⟨M,hM⟩ := D.eventually_contains_compact (K := Icc α β) isCompact_Icc (D.inside N)
  let v := D.lower M
  let w := D.upper M
  have hlv : v < α := (hM M le_rfl ⟨le_rfl,hvw.le⟩).1
  have hwr : β < w := (hM M le_rfl ⟨hvw.le,le_rfl⟩).2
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
  have hTrace := F.tendsto_twoRegularBlock_initial_trace_of_tendsto hlu hNull L hb R U G hd hk hτ hPos
    rnk hlv hvw.le hwr (D.inside M) x y ξ η hξ hη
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

include U in
/-- Joint strict initial trace for the actual unequal-size determinant
in equation (12), with the weak ordered terminal chamber. -/
theorem tendsto_actualTwoRegularUnequalBlock_initial_trace_compact_test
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
  have h := F.tendsto_twoRegularBlock_initial_trace_compact_test_of_tendsto
    hlu hNull L hb R U G hd hk hτ hPos (unequalFlowRankEquiv n) x y ξ η hξ hη
    (strictMono_unequalFlowRankEquiv _ _ hStrict) f hf hfC hfI
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,
    unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight] using h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
