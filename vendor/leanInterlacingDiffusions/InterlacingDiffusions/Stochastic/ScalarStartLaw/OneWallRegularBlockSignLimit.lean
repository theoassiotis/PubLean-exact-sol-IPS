module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryFirstJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalPrimitive
public import InterlacingDiffusions.Kernel.FlowBlockPositivity
import Mathlib.Analysis.Convex.Topology

/-! The actual regular-wall block is the scaled differential limit of its
CDF rectangles. Fixed-time continuity admits weak and wall-contact starts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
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
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include q₀ huv hEnd in
/-- The genuine scalar derivative identities reduce the regular determinant
sign to that of sufficiently small mixed rectangles of its own full CDF. -/
theorem actualOneWallBlockDensity_nonneg_of_rectangles {nx ny : ℕ}
    (shift : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hRect : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ (flowCDFRectangleMatrix shift (F.absorbedRealCDF t) x xp (fun j => xp j+h)
        y (fun i => y i+δ) yp).det) :
    0 ≤ diffusionBlockDensity (fun i j => shift (.inl i) (.inr j)) (p t u v)
      (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  have hP (r : ℝ) (hr : r ∈ insert wall I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (F.absorbedRealCDF t r) (p t u v r s) s :=
    F.absorbedRealCDF_terminal_deriv_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht hr ⟨s,hs⟩
  have hF (i : Fin ny) (j : Fin ny) :=
    F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd ht
      ⟨y i,hy i⟩ ⟨yp j,hyp j⟩
  apply diffusionBlockDensity_nonneg_of_mixed_rectangles shift (p t u v)
    (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    (fun _ => scalarScaleDensity_pos a b c hk _) (fun _ => scalarScaleDensity_pos a b c hk _) _
    (fun i j => hP _ (hx i) _ (hxp j))
    (fun i j => hP _ (Or.inr (hy i)) _ (hxp j))
    _ (fun i j => (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht u v ⟨y i,hy i⟩ ⟨xp j,hxp j⟩ huv).differentiableAt)
    (fun i j => (hF i j).differentiableAt) hRect
  · intro i j
    exact BlockFormula.DCDF_eq _ _ _ _ _ (scalarScaleDensity_pos a b c hk _).ne' (hF i j).deriv
      (actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨yp j,hyp j⟩ ⟨y i,hy i⟩)
  · have hYevent : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, y i+δ ∈ I := by
      apply eventually_all.mpr
      intro i
      have h : ContinuousAt (fun δ : ℝ => y i+δ) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hLim : Tendsto (fun δ : ℝ => y i+δ) (𝓝[>] 0) (𝓝 (y i)) := by
        simpa only [add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
      exact hLim.eventually (R.isOpen.mem_nhds (hy i))
    exact hYevent.mono (fun δ h i j => hP _ (Or.inr (h i)) _ (hxp j))

include q₀ huv hEnd in
/-- Fixed positive-time continuity of the original block on the half-closed
primal starting space and open dual starting space. -/
theorem actualOneWallBlockDensity_continuousOn_start {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I) :
    ContinuousOn (fun w : (Fin nx ⊕ Fin ny) → ℝ =>
      diffusionBlockDensity rank (p t u v) (F.absorbedRealCDF t) (phat t) mhat
        (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp)
      (univ.pi (Sum.elim (fun _ => insert wall I) (fun _ => I))) := by
  let S := univ.pi (Sum.elim (fun _ : Fin nx => insert wall I) (fun _ : Fin ny => I))
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  have hCoord (i : Fin nx ⊕ Fin ny) : Continuous (fun w : S => w.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hState (w : S) (i : Fin nx ⊕ Fin ny) := mem_univ_pi.mp w.property i
  have hT : (t : ℝ) ∈ Ioi (0 : ℝ) := NNReal.coe_pos.mpr ht
  have hA (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun x => p t u v x z) (insert wall I) := by
    have h := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd
    let g (x : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hC := h.comp (s := insert wall I) hg.continuousOn (fun x hx => ⟨hT,hx,hz⟩)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using hC
  have hB₀ (z : ℝ) (hz : z ∈ I) :
      ContinuousOn (fun x => F.absorbedRealCDF t x z) (insert wall I) := by
    have h := F.absorbedRealCDF_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise q₀ hEnd
    let g (x : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hC := h.comp (s := insert wall I) hg.continuousOn (fun x hx => ⟨hT,hx,hz⟩)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using hC
  have hD₀ (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun y => phat t y z) I :=
    (actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc hkhat ht).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,hz⟩)
  rcases i with i | i <;> rcases j with j | j
  · change Continuous (fun w : S => p t u v (w.val (.inl i)) (xp j))
    exact (hA _ (hxp j)).comp_continuous (hCoord _) (fun w => hState w (.inl i))
  · change Continuous (fun w : S => mhat (yp j) * (F.absorbedRealCDF t (w.val (.inl i)) (yp j)-rank i j))
    exact continuous_const.mul
      (((hB₀ _ (hyp j)).comp_continuous (hCoord _) (fun w => hState w (.inl i))).sub continuous_const)
  · change Continuous (fun w : S => -(mhat (w.val (.inr i)))⁻¹ *
      deriv (fun x => p t u v x (xp j)) (w.val (.inr i)))
    have hm := (R.scaleDensity_continuousOn hc k).comp_continuous
      (hCoord (.inr i)) (fun w => hState w (.inr i))
    have hd := (F.averagedDensity_start_deriv_continuousOn_pair G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht u v huv).comp_continuous
      ((hCoord (.inr i)).prodMk continuous_const) (fun w => ⟨hState w (.inr i),hxp j⟩)
    exact (hm.inv₀ (fun _ => (scalarScaleDensity_pos a b c hk _).ne')).neg.mul hd
  · change Continuous (fun w : S => phat t (w.val (.inr i)) (yp j))
    exact (hD₀ _ (hyp j)).comp_continuous (hCoord _) (fun w => hState w (.inr i))

include q₀ huv hEnd in
/-- Approximate a weak half-closed starting array by strict arrays inside
the open interval, mixing it with its strict terminal array. This preserves
the fixed ranks in both wall orientations. -/
theorem actualOneWallBlockDensity_nonneg_weak_of_strict {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r))
    (hStrictSign : ∀ (xx : Fin nx → ℝ) (yy : Fin ny → ℝ),
      (∀ i, xx i ∈ I) → (∀ j, yy j ∈ I) → StrictMono (Sum.elim xx yy ∘ r) →
      0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
        (p t u v) (F.absorbedRealCDF t) (phat t) mhat xx xp yy yp) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  let src := Sum.elim x y
  let tgt := Sum.elim xp yp
  let blend (δ : ℝ) (i : Fin nx ⊕ Fin ny) := (1-δ)*src i+δ*tgt i
  let S := univ.pi (Sum.elim (fun _ : Fin nx => insert wall I) (fun _ : Fin ny => I))
  let rank := fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j)
  let Q (w : (Fin nx ⊕ Fin ny) → ℝ) := diffusionBlockDensity rank (p t u v)
    (F.absorbedRealCDF t) (phat t) mhat (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp
  have hsrc (i : Fin nx ⊕ Fin ny) : src i ∈ closure I := by
    cases i with
    | inl i =>
      change x i ∈ closure I
      rcases mem_insert_iff.mp (hx i) with he | hi
      · rw [he]
        exact physicalWall_mem_closure (W := W)
      · exact subset_closure hi
    | inr j => exact subset_closure (hy j)
  have htgt (i : Fin nx ⊕ Fin ny) : tgt i ∈ I := by
    cases i with
    | inl i => exact hxp i
    | inr j => exact hyp j
  have hBlend (δ : ℝ) (hδ : δ ∈ Ioo 0 1) (i : Fin nx ⊕ Fin ny) : blend δ i ∈ I := by
    have ht : tgt i ∈ interior I := R.isOpen.interior_eq.symm ▸ htgt i
    have hSeg : blend δ i ∈ openSegment ℝ (src i) (tgt i) := by
      exact ⟨1-δ,δ,sub_pos.mpr hδ.2,hδ.1,sub_add_cancel _ _,rfl⟩
    exact interior_subset (R.ordConnected.convex.openSegment_closure_interior_subset_interior (hsrc i) ht hSeg)
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with δ h₀ h₁
    exact ⟨h₀,h₁⟩
  have hNear : ∀ᶠ δ : ℝ in 𝓝[>] 0, blend δ ∈ S := hδ.mono (fun δ hδ => by
    apply mem_univ_pi.mpr
    intro i
    cases i with
    | inl i => exact Or.inr (hBlend δ hδ (.inl i))
    | inr j => exact hBlend δ hδ (.inr j))
  have hZero : blend 0 = src := by ext i; simp [blend]
  have hBlendc : Continuous blend := by
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hLim : Tendsto blend (𝓝[>] 0) (𝓝[S] src) := tendsto_nhdsWithin_iff.mpr
    ⟨hZero ▸ hBlendc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hNear⟩
  have hSr : src ∈ S := by
    apply mem_univ_pi.mpr
    intro i
    cases i with
    | inl i => exact hx i
    | inr j => exact hy j
  have hQ := F.actualOneWallBlockDensity_continuousOn_start G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd rank ht xp yp hxp hyp
  have hLimQ : Tendsto (fun δ => Q (blend δ)) (𝓝[>] 0) (𝓝 (Q src)) :=
    (hQ src hSr).tendsto.comp hLim
  change 0 ≤ Q src
  apply ge_of_tendsto hLimQ
  filter_upwards [hδ] with δ hδ
  let xx := fun i : Fin nx => blend δ (.inl i)
  let yy := fun j : Fin ny => blend δ (.inr j)
  have he : Sum.elim xx yy = blend δ := by funext i; cases i <;> rfl
  have hRnk : StrictMono (Sum.elim xx yy ∘ r) := by
    rw [he]
    intro i j hij
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hStart hij.le) (sub_nonneg.mpr hδ.2.le))
      (mul_lt_mul_of_pos_left (hTerminal hij) hδ.1)
  exact hStrictSign xx yy (fun i => hBlend δ hδ (.inl i)) (fun j => hBlend δ hδ (.inr j)) hRnk

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
