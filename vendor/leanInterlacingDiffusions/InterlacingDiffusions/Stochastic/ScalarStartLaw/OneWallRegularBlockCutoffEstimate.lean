module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockRowTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAColumnMass
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointFlux

/-! Uniform and vanishing positive-time estimates for the actual regular one-wall block test. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "khat" => (1/(a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "phatR" => actualLifetimeRegularDensityReal G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "pR" => fun (t x y : ℝ) => p t.toNNReal u v x y
local notation "cdfR" => fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

/-- The time-elapsed signed test for the actual regular block. The primal
start is in the physical half-closed state and the dual starts are open. -/
def actualProductBlockTest (μ : Measure (ι → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (ι → ℝ) → ℝ) (θ : ℝ) (s : ℝ≥0) (w : ι → ℝ) : ℝ :=
  productBlockTest μ rank pR cdfR phatR mhat f (θ-s) w

/-- A sequence eventually smaller than every positive tolerance times
one fixed finite constant converges to zero. -/
theorem tendsto_zero_of_eventually_norm_le_mul {U : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ δ > 0, ∀ᶠ n in atTop, ‖U n‖ ≤ δ*C) :
    Tendsto U atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := ε / (C+1)
  have hδ : 0 < δ := div_pos hε hC'
  filter_upwards [h δ hδ] with n hn
  have hStrict : δ*C < ε := calc
    δ*C < δ*(C+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hC'.ne'
  simpa only [Real.dist_eq,sub_zero,← Real.norm_eq_abs] using hn.trans_lt hStrict

private theorem eventually_uniform_two_starts_close {K J H : Set ℝ}
    (hK : IsCompact K) (hJ : IsCompact J) (hH : IsCompact H)
    (U : ℝ → ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun v : ℝ × ℝ × ℝ => U v.1 v.2.1 v.2.2) (K ×ˢ (J ×ˢ H)))
    (t x y : ℕ → ℝ)
    (hTrace : ∀ᶠ j in atTop, t j ∈ K ∧ x j ∈ J ∧ y j ∈ J)
    (hGap : Tendsto (fun j => dist (x j) (y j)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ z ∈ H, |U (t j) (x j) z-U (t j) (y j) z| ≤ δ := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let U' (s a : ℝ) (z : H) (_ : Unit) := U s a z.val
  have hC (k : Unit) :
      ContinuousOn (fun v : (ℝ × ℝ) × H => U' v.1.1 v.1.2 v.2 k) ((K ×ˢ J) ×ˢ univ) := by
    let e (v : (ℝ × ℝ) × H) : ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2.val)
    have he : Continuous e :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
    exact hU.comp he.continuousOn (fun v hv => ⟨hv.1.1,hv.1.2,v.2.property⟩)
  have hh := eventually_uniform_row_close_of_compact_collision_gap hK hJ U' hC t x y hTrace hGap hδ
  exact hh.mono fun j hj z hz => hj ⟨z,hz⟩ ()

include G hc hk q₀ huv hEnd in
set_option maxHeartbeats 1300000 in
/-- A single finite bound applies along every half-closed primal path and
every open dual path in the same positive remaining-time band. The tested
determinant vanishes on the two physical death faces, or when two lower
coordinates coalesce in a compact interior trace. The opposite wall
trace uses its own primal Feller Sigma hypothesis. -/
theorem actualProductBlockTest_bound_and_death_of_opposite_sigma
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ᵐ z ∂μ, |f z| ≤ Mf)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : ℕ → ℝ≥0) (w : ℕ → ι → ℝ),
      (∀ j, θ-(s j : ℝ) ∈ Icc ε θ) →
      (∀ j i, w j (.inl i) ∈ insert wall I) →
      (∀ j i, w j (.inr i) ∈ I) →
      let U := fun j => F.actualProductBlockTest G R D hNull hc hk L hb hρ hNoise u v μ rank f θ (s j) (w j)
      (∀ j, ‖U j‖ ≤ M) ∧
      (((∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, w j (.inr i) ∈ J) ∧
          ∃ i k : Fin ny, i ≠ k ∧ Tendsto (fun j => dist (w j (.inr i)) (w j (.inr k))) atTop (𝓝 0)) ∨
        (∃ i : Fin ny, Tendsto (fun j => (w j (.inr i) : EReal)) atTop (𝓝 (wall : EReal))) ∨
        ((if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
          else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∧
          ∃ i : Fin ny, Tendsto (fun j => (w j (.inr i) : EReal)) atTop
            (𝓝 (if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I)))) →
        Tendsto U atTop (𝓝 0)) := by
  classical
  obtain ⟨MC,hMC⟩ := F.exists_actualOneWallBlockC_bound_all_interior_starts
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hKX hKXI (T := θ) hε
  obtain ⟨MD,hMD⟩ := exists_actualBlockD_bound_all_interior_starts G R hNull hc hk
    hKY hKYI (T := θ) hε
  obtain ⟨MB,hMB⟩ := hKY.exists_bound_of_continuousOn ((R.scaleDensity_continuousOn hc k).mono hKYI)
  let C := max 1 (max MB (max (MC : ℝ) MD))
  have hC : 1 ≤ C := le_max_left _ _
  have hCK : (MC : ℝ) ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDK : (MD : ℝ) ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBK : MB ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  let L₀ := productBlockEnvelope nx ny KX KY Mf C
  have hL₀ : 0 ≤ L₀ := by
    unfold L₀ productBlockEnvelope
    exact mul_nonneg (mul_nonneg hMf (determinantEnvelope_nonneg zero_le_one))
      (pow_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hC)
        (measureReal_nonneg.trans (le_max_left _ _))) (Nat.cast_nonneg _)) _)
  refine ⟨L₀,hL₀,?_⟩
  intro s w hs hX hY U
  let t (j : ℕ) : ℝ := θ-(s j : ℝ)
  let M (j : ℕ) := productBlockMatrix rank pR cdfR phatR mhat (t j) (w j)
  have ht (j : ℕ) : 0 < (t j).toNNReal := Real.toNNReal_pos.mpr (hε.trans_le (hs j).1)
  have htT (j : ℕ) : (t j).toNNReal ≤ θ.toNNReal := Real.toNNReal_mono (hs j).2
  have hbnd (j : ℕ) :
      ‖U j‖ ≤ L₀ ∧
        (∀ (i : ι) (δ : ℝ), 0 < δ →
          (∀ z ∈ blockTerminalBox nx ny KX KY, ∀ k, |M j z i k| ≤ δ) → ‖U j‖ ≤ δ*L₀) ∧
        (∀ i k : ι, i ≠ k → ∀ (δ : ℝ), 0 < δ →
          (∀ z ∈ blockTerminalBox nx ny KX KY, ∀ l, |M j z i l-M j z k l| ≤ δ) → ‖U j‖ ≤ δ*L₀) := by
    apply productBlockTest_bound_and_row_elimination KX KY hKX hKY μ hμ rank pR cdfR phatR mhat f
      (t j) (w j) hMf hC hf
    · intro i
      exact F.integrableOn_abs_averagedDensity_and_integral_le_one G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd hKX hKXI (ht j) (hX j i)
    · intro i k z hz
      have hProb := F.absorbedRealCDF_mem_unitInterval_insertWall (t := (t j).toNNReal)
        (y := z) (hX j i)
      have hbz : |mhat z| ≤ MB := by simpa only [Real.norm_eq_abs] using hMB z hz
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sub_le_one_of_mem_unitInterval hProb (hRank i k))
        (abs_nonneg _)).trans (by simpa only [mul_one] using hbz.trans hBK)
    · exact fun i z hz => (hMC (t j) (hs j) (w j (.inr i)) (hY j i) z hz).trans hCK
    · exact fun i z hz => (hMD (t j) (hs j) (w j (.inr i)) (hY j i) z hz).trans hDK
  refine ⟨fun j => (hbnd j).1,?_⟩
  intro hDeath
  apply tendsto_zero_of_eventually_norm_le_mul hL₀
  intro δ hδ
  rcases hDeath with ⟨J,hJ,hJI,hTrace,i,k,hik,hDist⟩ | hWall | hOpp
  · let CRow (t y z : ℝ) := diffusionTerminalC (p t.toNNReal u v) mhat y z
    have hContC := F.diffusionTerminalC_joint_continuousOn G hNull R D L hb hρ hNoise
      hc hk q₀.property hEnd u v huv
    have hContD : ContinuousOn (fun q : ℝ × ℝ × ℝ => phatR q.1 q.2.1 q.2.2)
        (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := fun q hq =>
      (actualLifetimeRegularDensityReal_continuousAt G R.dual hNull hc hkhat
        hq.1 hq.2.1 hq.2.2).continuousWithinAt
    have hBand : Icc ε θ ⊆ Ioi (0 : ℝ) := fun _ h => hε.trans_le h.1
    have hHist : ∀ᶠ j in atTop, t j ∈ Icc ε θ ∧ w j (.inr i) ∈ J ∧ w j (.inr k) ∈ J :=
      hTrace.mono fun j hj => ⟨hs j,hj i,hj k⟩
    have hCloseC := eventually_uniform_two_starts_close isCompact_Icc hJ hKX CRow
      (hContC.mono (prod_mono hBand (prod_mono hJI hKXI))) t (fun j => w j (.inr i))
      (fun j => w j (.inr k)) hHist hDist hδ
    have hCloseD := eventually_uniform_two_starts_close isCompact_Icc hJ hKY phatR
      (hContD.mono (prod_mono hBand (prod_mono hJI hKYI))) t (fun j => w j (.inr i))
      (fun j => w j (.inr k)) hHist hDist hδ
    filter_upwards [hCloseC,hCloseD] with j hC' hD'
    apply (hbnd j).2.2 (.inr i) (.inr k) (fun h => hik (Sum.inr.inj h)) δ hδ
    intro z hz l
    have hZ := mem_univ_pi.mp hz
    cases l with
    | inl l => exact hC' (z (.inl l)) (hZ (.inl l))
    | inr l => exact hD' (z (.inr l)) (hZ (.inr l))
  · obtain ⟨i,hi⟩ := hWall
    let Y (j : ℕ) : I := ⟨w j (.inr i),hY j i⟩
    have hYt : Tendsto Y atTop (scalarEndpointStartFilter I (wall : EReal)) :=
      tendsto_comap_iff.mpr hi
    have hTrace := F.eventually_actualOneWallBlockCD_abs_lt_compact_at_regularReflectingWall
      G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hKX hKXI hKY hKYI θ.toNNReal hδ
    filter_upwards [hYt.eventually hTrace] with j hj
    apply (hbnd j).2.1 (.inr i) δ hδ
    intro z hz k
    have hZ := mem_univ_pi.mp hz
    obtain ⟨hCt,hDt⟩ := hj _ (ht j) (htT j)
    cases k with
    | inl k => exact (hCt (z (.inl k)) (hZ (.inl k))).le
    | inr k => exact (hDt (z (.inr k)) (hZ (.inr k))).le
  · obtain ⟨hSigma,i,hi⟩ := hOpp
    let e : EReal := if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I
    let Y (j : ℕ) : I := ⟨w j (.inr i),hY j i⟩
    have hYt : Tendsto Y atTop (scalarEndpointStartFilter I e) := tendsto_comap_iff.mpr hi
    have hTrace : ∀ᶠ y : I in scalarEndpointStartFilter I e,
        (∀ t : ℝ≥0, 0 < t → t ≤ θ.toNNReal → ∀ z ∈ KX,
          |diffusionTerminalC (p t u v) mhat y.val z| < δ) ∧
        (∀ t : ℝ≥0, 0 < t → t ≤ θ.toNNReal → ∀ z ∈ KY, |phat t y.val z| < δ) := by
      by_cases h : isLower = true
      · simp only [e,ite_eq_left h]
        have hUpper : scalarFellerUpperSigma a b I c k q₀ = ⊤ := by simpa only [ite_eq_left h] using hSigma
        exact (F.eventually_actualOneWallBlockC_abs_lt_compact_physUpper_of_primalSigma G R D hNull hc hk
          L hb hρ hNoise q₀ u v huv hEnd hUpper hKX hKXI θ.toNNReal hδ).and
          (eventually_actualBlockD_abs_lt_compact_physUpper_of_primalSigma G R hNull hc hk
            hKY hKYI q₀ hUpper θ.toNNReal hδ)
      · simp only [e,ite_eq_right h]
        have hLower : scalarFellerLowerSigma a b I c k q₀ = ⊤ := by simpa only [ite_eq_right h] using hSigma
        exact (F.eventually_actualOneWallBlockC_abs_lt_compact_physLower_of_primalSigma G R D hNull hc hk
          L hb hρ hNoise q₀ u v huv hEnd hLower hKX hKXI θ.toNNReal hδ).and
          (eventually_actualBlockD_abs_lt_compact_physLower_of_primalSigma G R hNull hc hk
            hKY hKYI q₀ hLower θ.toNNReal hδ)
    filter_upwards [hYt.eventually hTrace] with j hj
    apply (hbnd j).2.1 (.inr i) δ hδ
    intro z hz k
    have hZ := mem_univ_pi.mp hz
    cases k with
    | inl k => exact (hj.1 _ (ht j) (htT j) (z (.inl k)) (hZ (.inl k))).le
    | inr k => exact (hj.2 _ (ht j) (htT j) (z (.inr k)) (hZ (.inr k))).le

include G hc hk q₀ huv hEnd in
set_option maxHeartbeats 1300000 in
/-- The three death traces when the opposite primal boundary has infinite
Feller Sigma. -/
theorem actualProductBlockTest_bound_and_death
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ᵐ z ∂μ, |f z| ≤ Mf)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : ℕ → ℝ≥0) (w : ℕ → ι → ℝ),
      (∀ j, θ-(s j : ℝ) ∈ Icc ε θ) →
      (∀ j i, w j (.inl i) ∈ insert wall I) →
      (∀ j i, w j (.inr i) ∈ I) →
      let U := fun j => F.actualProductBlockTest G R D hNull hc hk L hb hρ hNoise u v μ rank f θ (s j) (w j)
      (∀ j, ‖U j‖ ≤ M) ∧
      (((∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, w j (.inr i) ∈ J) ∧
          ∃ i k : Fin ny, i ≠ k ∧ Tendsto (fun j => dist (w j (.inr i)) (w j (.inr k))) atTop (𝓝 0)) ∨
        (∃ i : Fin ny, Tendsto (fun j => (w j (.inr i) : EReal)) atTop (𝓝 (wall : EReal))) ∨
        (∃ i : Fin ny, Tendsto (fun j => (w j (.inr i) : EReal)) atTop
          (𝓝 (if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I)))) →
        Tendsto U atTop (𝓝 0)) := by
  obtain ⟨M,hM,h⟩ := F.actualProductBlockTest_bound_and_death_of_opposite_sigma
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hKX hKXI hKY hKYI μ hμ rank hRank
    f hMf hf θ hε
  refine ⟨M,hM,?_⟩
  intro s w hs hX hY
  obtain ⟨hb,hd⟩ := h s w hs hX hY
  refine ⟨hb,?_⟩
  rintro (hColl | hWall | hOpp)
  · exact hd (Or.inl hColl)
  · exact hd (Or.inr (Or.inl hWall))
  · exact hd (Or.inr (Or.inr ⟨hSigma,hOpp⟩))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
