module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedCD
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFTime
public import InterlacingDiffusions.Analysis.C12IntegralOn

/-! The weighted two-wall determinant has a continuous positive-time extension
on the compact observation box. Its lower rows vanish at both physical
endpoints and agree at repeated lower coordinates. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Matrix Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {nx ny : ℕ}
local notation "Idx" => Fin nx ⊕ Fin ny

/-- Replace the lower two entries by prescribed continuations on the
closed starting interval, keeping the literal upper rows. -/
def closedProductBlockMatrix (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf cEntry dEntry : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (t : ℝ) (w z : Idx → ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => match i, j with
    | .inl _, .inl k => p t (w i) (z (.inl k))
    | .inl r, .inr k => mhat (z (.inr k)) * (cdf t (w i) (z (.inr k)) - rank r k)
    | .inr _, .inl k => cEntry t (w i) (z (.inl k))
    | .inr _, .inr k => dEntry t (w i) (z (.inr k))

/-- Weighted test against the block continued at the two lower killed
starting endpoints. -/
def closedProductBlockTest (μ : Measure (Idx → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf cEntry dEntry : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (f : (Idx → ℝ) → ℝ) (t : ℝ) (w : Idx → ℝ) : ℝ :=
  ∫ z, f z * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat t w z).det ∂μ

theorem closedProductBlockTest_eq_zero_of_lower_death
    (μ : Measure (Idx → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf cEntry dEntry : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (f : (Idx → ℝ) → ℝ) (t l u : ℝ) (w : Idx → ℝ)
    (hC : ∀ e, e = l ∨ e = u → ∀ z, cEntry t e z = 0)
    (hD : ∀ e, e = l ∨ e = u → ∀ z, dEntry t e z = 0)
    (hDead : (¬ Injective (fun k : Fin ny => w (.inr k))) ∨
      ∃ k : Fin ny, w (.inr k) = l ∨ w (.inr k) = u) :
    closedProductBlockTest μ rank p cdf cEntry dEntry mhat f t w = 0 := by
  unfold closedProductBlockTest
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun z => by
    let M := closedProductBlockMatrix rank p cdf cEntry dEntry mhat t w z
    suffices hm : M.det = 0 by
      change f z * M.det = 0
      rw [hm,mul_zero]
    rcases hDead with hRep | ⟨k,hk⟩
    · obtain ⟨i,j,hw,hij⟩ := not_injective_iff.mp hRep
      apply Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr j) (fun h => hij (Sum.inr.inj h))
      funext k
      cases k with
      | inl k =>
        change cEntry t (w (.inr i)) (z (.inl k)) = cEntry t (w (.inr j)) (z (.inl k))
        rw [hw]
      | inr k =>
        change dEntry t (w (.inr i)) (z (.inr k)) = dEntry t (w (.inr j)) (z (.inr k))
        rw [hw]
    · apply Matrix.det_eq_zero_of_row_eq_zero (.inr k)
      intro j
      cases j with
      | inl j => exact hC _ hk _
      | inr j => exact hD _ hk _

/-- Compact terminal integration preserves continuity in the real remaining
time and every closed starting coordinate. -/
theorem closedProductBlockTest_continuousOn
    {l u : ℝ} {KX KY : Set ℝ}
    (hKX : IsCompact KX) (hKXI : KX ⊆ Ioo l u)
    (hKY : IsCompact KY) (hKYI : KY ⊆ Ioo l u)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (p cdf cEntry dEntry : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hA : ContinuousOn (fun q : ℝ × ℝ × ℝ => p q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)))
    (hB : ContinuousOn (fun q : ℝ × ℝ × ℝ => cdf q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)))
    (hC : ContinuousOn (fun q : ℝ × ℝ × ℝ => cEntry q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)))
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ => dEntry q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)))
    (hmhat : ContinuousOn mhat (Ioo l u)) :
    ContinuousOn (uncurry (closedProductBlockTest μ rank p cdf cEntry dEntry mhat f))
      (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => Icc l u)) := by
  let S := Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => Icc l u)
  let K := blockTerminalBox nx ny KX KY
  have hK : IsCompact K := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume))⟩
  let ν : Measure K := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hK
  have hres : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hK.measurableSet))
  let g (q : ℝ × (Idx → ℝ)) (z : K) :=
    f z.val * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat q.1 q.2 z.val).det
  have hcont : ContinuousOn (uncurry g) (S ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let V := S ×ˢ (univ : Set K)
    let w (v : V) (i : Idx) := v.val.1.2 i
    let z (v : V) (i : Idx) := v.val.2.val i
    have hw (i : Idx) : Continuous (fun v : V => w v i) :=
      (continuous_apply i).comp continuous_subtype_val.fst.snd
    have hz (i : Idx) : Continuous (fun v : V => z v i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val.snd)
    have hzI (v : V) (i : Idx) : z v i ∈ Ioo l u := by
      have h := mem_univ_pi.mp v.val.2.property i
      cases i with
      | inl i => exact hKXI h
      | inr i => exact hKYI h
    let σ (i j : Idx) (v : V) : ℝ × ℝ × ℝ := (v.val.1.1,w v i,z v j)
    have hσ (i j : Idx) : Continuous (σ i j) :=
      continuous_subtype_val.fst.fst.prodMk ((hw i).prodMk (hz j))
    have hσm (i j : Idx) (v : V) :
        σ i j v ∈ Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u) :=
      ⟨v.property.1.1,mem_univ_pi.mp v.property.1.2 i,hzI v j⟩
    change Continuous (fun v : V =>
      f v.val.2.val * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat
        v.val.1.1 v.val.1.2 v.val.2.val).det)
    apply (hf.comp (continuous_subtype_val.comp continuous_subtype_val.snd)).mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hA.comp_continuous (hσ (.inl i) (.inl j)) (hσm (.inl i) (.inl j))
    · exact (hmhat.comp_continuous (hz (.inr j)) (fun v => hzI v (.inr j))).mul
        ((hB.comp_continuous (hσ (.inl i) (.inr j)) (hσm (.inl i) (.inr j))).sub continuous_const)
    · exact hC.comp_continuous (hσ (.inr i) (.inl j)) (hσm (.inr i) (.inl j))
    · exact hD.comp_continuous (hσ (.inr i) (.inr j)) (hσm (.inr i) (.inr j))
  refine (CompactParametricIntegral.continuousOn_integral ν hcont).congr (fun q _ => ?_)
  change (∫ z, f z * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat q.1 q.2 z).det ∂μ) =
    (∫ z : K, f z.val * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat q.1 q.2 z.val).det ∂ν)
  symm
  simpa only [hres] using integral_subtype_comap (μ := μ) hK.measurableSet
    (fun z => f z * (closedProductBlockMatrix rank p cdf cEntry dEntry mhat q.1 q.2 z).det)

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "mhat" => scalarScaleDensity a b ((l+u)/2) 1
local notation "hk" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "p" => (fun r => F.reflectedLebesgueDensity hlu hNull Lb hb R r.toNNReal)
local notation "Q" => (fun r => F.reflectedClosedRealCDF hlu r.toNNReal)
local notation "C" => (fun (t y z : ℝ) =>
  closedActualDualTerminalDerivative G hNull hc hk t y z / mhat c)
local notation "Dclose" => closedActualDualDensity G hNull hc hk

variable {nx ny : ℕ}
local notation "Idx" => Fin nx ⊕ Fin ny

/-- The actual compact terminal test continued at the absorbing lower
starting endpoints. The remaining time is `θ-s`. -/
def actualTwoRegularClosedProductBlockTest
    (μ : Measure (Idx → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (Idx → ℝ) → ℝ) (θ : ℝ) (s : ℝ≥0) (w : Idx → ℝ) : ℝ :=
  closedProductBlockTest μ rank p Q C Dclose mhat f (θ-s) w

/-- The continuation vanishes at either lower absorbing endpoint or at
an equality between two lower starting coordinates. -/
theorem actualTwoRegularClosedProductBlockTest_eq_zero_of_lower_death
    (μ : Measure (Idx → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (Idx → ℝ) → ℝ) (θ : ℝ) (s : ℝ≥0) (w : Idx → ℝ)
    (hDead : (¬ Injective (fun k : Fin ny => w (.inr k))) ∨
      ∃ k : Fin ny, w (.inr k) = l ∨ w (.inr k) = u) :
    F.actualTwoRegularClosedProductBlockTest hlu hNull Lb hb R G hc μ rank f θ s w = 0 := by
  have he (e : ℝ) (h : e = l ∨ e = u) : e ∉ I := by
    rcases h with rfl | rfl
    · exact fun h => (lt_irrefl _) h.1
    · exact fun h => (lt_irrefl _) h.2
  exact closedProductBlockTest_eq_zero_of_lower_death μ rank p Q C Dclose mhat f
    (θ-s) l u w
    (fun e he' z => by
      rw [closedActualDualTerminalDerivative_eq_zero_of_start_notMem G hNull hc hk (he e he') _ z,
        zero_div])
    (fun e he' z => closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk (he e he') _ z)
    hDead

private theorem actualTwoRegularClosedProductBlockTest_continuousOn_positive
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f) :
    ContinuousOn (uncurry (closedProductBlockTest μ rank p Q C Dclose mhat f))
      (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => Icc l u)) := by
  have hm : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  exact closedProductBlockTest_continuousOn hKX hKXI hKY hKYI μ hμ rank f hf p Q C Dclose mhat
    ((F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).mono
      (fun _ hw => ⟨hw.1,mem_univ _,hw.2.2⟩))
    ((F.reflectedClosedRealCDF_joint_continuousOn hlu hNull Lb hb).mono
      (fun _ hw => ⟨hw.1,mem_univ _,mem_univ _⟩))
    ((closedActualDualTerminalDerivative_continuousOn G hNull hc hk hlu).div continuousOn_const
      (fun _ _ => (scalarScaleDensity_pos a b ((l+u)/2) one_pos c).ne'))
    (closedActualDualDensity_continuousOn G hNull hc hk hlu)
    (R.scaleDensity_continuousOn hm 1)

/-- The continued compact terminal test is jointly continuous on the
whole observation box when the time delay remains positive. -/
theorem actualTwoRegularClosedProductBlockTest_continuousOn
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    {n : ℕ} (μ : Measure ((Fin nx ⊕ Fin (n+1)) → ℝ))
    (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (f : ((Fin nx ⊕ Fin (n+1)) → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (T : ℝ≥0) (hT : (T : ℝ) < θ) :
    ContinuousOn (uncurry (F.actualTwoRegularClosedProductBlockTest hlu hNull Lb hb R G hc
      μ rank f θ)) (TwoRegularJointStage.observationBox l u T) := by
  have h := F.actualTwoRegularClosedProductBlockTest_continuousOn_positive hlu hNull Lb hb R G hc
    hKX hKXI hKY hKYI μ hμ rank f hf
  let φ (q : ℝ≥0 × ((Fin nx ⊕ Fin (n+1)) → ℝ)) : ℝ × ((Fin nx ⊕ Fin (n+1)) → ℝ) :=
    (θ-(q.1 : ℝ),q.2)
  have hφ : Continuous φ :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd
  change ContinuousOn ((uncurry (closedProductBlockTest μ rank p Q C Dclose mhat f)) ∘ φ)
    (TwoRegularJointStage.observationBox l u T)
  refine h.comp hφ.continuousOn (fun q hq => ?_)
  change (θ-(q.1 : ℝ),q.2) ∈ Ioi (0 : ℝ) ×ˢ _
  exact ⟨sub_pos.mpr ((NNReal.coe_le_coe.mpr hq.1.2).trans_lt hT),hq.2⟩

/-- For strictly interior lower starts the closed continuation is exactly
the original weighted determinant. The upper starts may be arbitrary
because both tests use the same upper rows. -/
theorem actualTwoRegularClosedProductBlockTest_eq
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (Idx → ℝ) → ℝ)
    (θ : ℝ) (s : ℝ≥0) (hs : (s : ℝ) < θ) (w : Idx → ℝ)
    (hw : ∀ i : Fin ny, w (.inr i) ∈ I) :
    F.actualTwoRegularClosedProductBlockTest hlu hNull Lb hb R G hc μ rank f θ s w =
      F.actualTwoRegularProductBlockTest hlu hNull Lb hb R G hc μ rank f (θ-s) w := by
  have hK : IsCompact (blockTerminalBox nx ny KX KY) :=
    isCompact_univ_pi fun i => by cases i <;> assumption
  have ha : ∀ᵐ z ∂μ, z ∈ blockTerminalBox nx ny KX KY :=
    ae_mono hμ (ae_restrict_mem hK.measurableSet)
  let τ : ℝ := θ - (s : ℝ)
  have hτ : 0 < τ.toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hs)
  unfold actualTwoRegularClosedProductBlockTest closedProductBlockTest
    actualTwoRegularProductBlockTest productBlockTest
  apply integral_congr_ae
  filter_upwards [ha] with z hz
  congr 1
  apply congrArg Matrix.det
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · let x : I := ⟨w (.inr i),hw i⟩
    let y : I := ⟨z (.inl j),hKXI (mem_univ_pi.mp hz (.inl j))⟩
    change closedActualDualTerminalDerivative G hNull hc hk τ x.val y.val / mhat c =
      diffusionTerminalC (F.reflectedLebesgueDensity hlu hNull Lb hb R τ.toNNReal) mhat x.val y.val
    rw [closedActualDualTerminalDerivative_eq_of_start_mem G hNull hc hk x.property]
    change (deriv (fun v => actualLifetimeRegularDensity G (dualInteriorRegular (E := E))
      hNull hc hk τ.toNNReal x.val v / scalarSpeedDensity E.diffusion E.dualDrift
        c (1 / (E.diffusion c * 1)) v) y.val) / mhat c = _
    have hm : (l+u)/2 ∈ Icc l u := ⟨by linarith,by linarith⟩
    rw [actualNormalizedDual_terminalDeriv_eq_reversed_start G hNull hc hk hτ x y,
      twoRegular_dualSpeed_eq_sourceScale E (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self x.property),
      F.twoRegular_diffusionTerminalC_eq_dual_deriv hlu hNull Lb hb R G hc hk hτ mhat x y,
      E.scaleDensity_change_anchor hm (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self x.property),
      div_div, mul_comm (scalarScaleDensity a b c 1 x.val) (mhat c)]
  · exact closedActualDualDensity_eq_of_start_mem G hNull hc hk (hw i) τ _

/-- The literal weighted block is continuous in its positive remaining
time at every closed upper and interior lower starting array. -/
theorem actualTwoRegularProductBlockTest_continuousAt_time
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) (w : Idx → ℝ)
    (hX : ∀ i : Fin nx, w (.inl i) ∈ Icc l u) (hY : ∀ i : Fin ny, w (.inr i) ∈ I) :
    ContinuousAt (fun v => F.actualTwoRegularProductBlockTest hlu hNull Lb hb R G hc μ rank f v w)
      t := by
  have hw : w ∈ univ.pi (fun _ : Idx => Icc l u) := mem_univ_pi.mpr fun i => by
    cases i with
    | inl i => exact hX i
    | inr j => exact Ioo_subset_Icc_self (hY j)
  have hQ := F.actualTwoRegularClosedProductBlockTest_continuousOn_positive
    hlu hNull Lb hb R G hc hKX hKXI hKY hKYI μ hμ rank f hf
  have hS := hQ.comp (f := fun v : ℝ => (v,w))
    (continuous_id.prodMk continuous_const).continuousOn
    (s := Ioi (0 : ℝ)) (fun v hv => ⟨hv,hw⟩)
  have hV := (hS t ht).continuousAt (Ioi_mem_nhds ht)
  refine hV.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with v hv
  have hv' : ((0 : ℝ≥0) : ℝ) < v := by
    rw [NNReal.coe_zero]
    exact mem_Ioi.mp hv
  have hEq := F.actualTwoRegularClosedProductBlockTest_eq hlu hNull Lb hb R G hc
    hKX hKXI hKY μ hμ rank f v 0 hv' w hY
  change F.actualTwoRegularProductBlockTest hlu hNull Lb hb R G hc μ rank f v w =
    closedProductBlockTest μ rank p Q C Dclose mhat f v w
  simpa only [actualTwoRegularClosedProductBlockTest,NNReal.coe_zero,sub_zero] using hEq.symm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
