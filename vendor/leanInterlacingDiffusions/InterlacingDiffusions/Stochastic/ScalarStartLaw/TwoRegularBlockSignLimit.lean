module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalPrimitive
public import InterlacingDiffusions.Kernel.FlowBlockPositivity
import Mathlib.Analysis.Convex.Topology

/-! The two-wall block is the differential limit of its own CDF rectangles.
The fixed-time limit extends to the closed primal starting interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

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
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

/-- With the compatible multiplier the dual's speed is exactly the
original primal scale throughout the physical interval. -/
theorem twoRegular_dualSpeed_eq_sourceScale
    (E₀ : ScalarTwoRegularExtension a b l u) {c₀ z : ℝ}
    (hc₀ : c₀ ∈ J) (hz : z ∈ J) :
    scalarSpeedDensity E₀.diffusion E₀.dualDrift c₀ (1 / (E₀.diffusion c₀ * 1)) z =
      scalarScaleDensity a b c₀ 1 z := by
  change scalarSpeedDensity E₀.diffusion (fun y => deriv E₀.diffusion y - E₀.drift y)
    c₀ (1 / (E₀.diffusion c₀ * 1)) z = scalarScaleDensity a b c₀ 1 z
  rw [E₀.regular.dual_speedDensity (mem_univ c₀) (mem_univ z) one_pos,
    E₀.scaleDensity_eq hc₀ hz]

theorem twoRegular_dualDensity_source_speed_symmetry {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    phat t x.val y.val * mhat x.val = phat t y.val x.val * mhat y.val := by
  have h := (actualLifetimeRegularDensity_properties G Rd hNull hc hkhat ht).2.2.2 x y
  rw [twoRegular_dualSpeed_eq_sourceScale E (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self x.property),
    twoRegular_dualSpeed_eq_sourceScale E (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self y.property)] at h
  simpa only [mul_comm] using h

/-- The genuine scalar derivative identities reduce the block determinant
sign to that of small mixed rectangles of its own full CDF. -/
theorem actualTwoRegularBlockDensity_nonneg_of_rectangles {nx ny : ℕ}
    (shift : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hRect : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ (flowCDFRectangleMatrix shift (Q t) x xp (fun j => xp j+h)
        y (fun i => y i+δ) yp).det) :
    0 ≤ diffusionBlockDensity (fun i j => shift (.inl i) (.inr j)) (p t)
      (Q t) (phat t) mhat x xp y yp := by
  have hP (r s : ℝ) (hs : s ∈ I) : HasDerivAt (Q t r) (p t r s) s :=
    F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull Lb hb R ht r ⟨s,hs⟩
  have hF (i : Fin ny) (j : Fin ny) :=
    F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hkhat ht ⟨y i,hy i⟩ ⟨yp j,hyp j⟩
  have hD (i : Fin ny) (j : Fin ny) :
      BlockFormula.DCDF (Q t) mhat (y i) (yp j) = phat t (y i) (yp j) :=
    BlockFormula.DCDF_eq (Q t) (phat t) mhat (y i) (yp j)
      (scalarScaleDensity_pos a b c one_pos _).ne' (hF i j).deriv
      (twoRegular_dualDensity_source_speed_symmetry hNull G hc ht ⟨yp j,hyp j⟩ ⟨y i,hy i⟩)
  exact diffusionBlockDensity_nonneg_of_mixed_rectangles shift (p t) (Q t) (phat t) mhat x xp y yp
    (fun _ => scalarScaleDensity_pos a b c one_pos _) (fun _ => scalarScaleDensity_pos a b c one_pos _) hD
    (fun i j => hP _ _ (hxp j)) (fun i j => hP _ _ (hxp j))
    (Eventually.of_forall fun δ i j => hP _ _ (hxp j))
    (fun i j => (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull Lb hb R G hc hkhat ht
      ⟨y i,hy i⟩ ⟨xp j,hxp j⟩).differentiableAt)
    (fun i j => (hF i j).differentiableAt) hRect

/-- Fixed positive-time continuity of the original block on the closed
primal starting space and open dual starting space. -/
theorem actualTwoRegularBlockDensity_continuousOn_start {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I) :
    ContinuousOn (fun w : (Fin nx ⊕ Fin ny) → ℝ =>
      diffusionBlockDensity rank (p t) (Q t) (phat t) mhat
        (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp)
      (univ.pi (Sum.elim (fun _ => J) (fun _ => I))) := by
  let S := univ.pi (Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => I))
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  have hCoord (i : Fin nx ⊕ Fin ny) : Continuous (fun w : S => w.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hState (w : S) (i : Fin nx ⊕ Fin ny) := mem_univ_pi.mp w.property i
  have hT : (t : ℝ) ∈ Ioi (0 : ℝ) := NNReal.coe_pos.mpr ht
  have hA (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun x => p t x z) J := by
    let g (x : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have h := (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).comp
      (s := J) hg.continuousOn (fun _ _ => ⟨hT,mem_univ _,hz⟩)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using h
  have hB₀ (z : ℝ) : Continuous (fun x => Q t x z) := by
    have hProj : Continuous (projIcc l u hlu.le) := continuous_projIcc
    exact (F.continuous_reflectedRealCDF hlu hNull Lb hb ht z).comp hProj
  have hD₀ (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun y => phat t y z) I :=
    (actualLifetimeRegularDensity_continuousOn_pair G Rd hNull hc hkhat ht).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,hz⟩)
  rcases i with i | i <;> rcases j with j | j
  · change Continuous (fun w : S => p t (w.val (.inl i)) (xp j))
    exact (hA _ (hxp j)).comp_continuous (hCoord _) (fun w => hState w (.inl i))
  · change Continuous (fun w : S => mhat (yp j) * (Q t (w.val (.inl i)) (yp j)-rank i j))
    exact continuous_const.mul
      (((hB₀ _).comp (hCoord _)).sub continuous_const)
  · change Continuous (fun w : S => -(mhat (w.val (.inr i)))⁻¹ *
      deriv (fun x => p t x (xp j)) (w.val (.inr i)))
    have hm := (R.scaleDensity_continuousOn hc 1).comp_continuous
      (hCoord (.inr i)) (fun w => hState w (.inr i))
    have hd := (F.reflectedLebesgueDensity_start_deriv_continuousOn_pair hlu hNull Lb hb R G hc hkhat ht).comp_continuous
      ((hCoord (.inr i)).prodMk continuous_const) (fun w => ⟨hState w (.inr i),hxp j⟩)
    exact (hm.inv₀ (fun _ => (scalarScaleDensity_pos a b c one_pos _).ne')).neg.mul hd
  · change Continuous (fun w : S => phat t (w.val (.inr i)) (yp j))
    exact (hD₀ _ (hyp j)).comp_continuous (hCoord _) (fun w => hState w (.inr i))

/-- Approximate a weak closed starting array by strict arrays inside
the open interval, mixing it with its strict terminal array. This preserves
the fixed ranks in the compact interval. -/
theorem actualTwoRegularBlockDensity_nonneg_weak_of_strict {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r))
    (hStrictSign : ∀ (xx : Fin nx → ℝ) (yy : Fin ny → ℝ),
      (∀ i, xx i ∈ I) → (∀ j, yy j ∈ I) → StrictMono (Sum.elim xx yy ∘ r) →
      0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
        (p t) (Q t) (phat t) mhat xx xp yy yp) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t) (Q t) (phat t) mhat x xp y yp := by
  let src := Sum.elim x y
  let tgt := Sum.elim xp yp
  let blend (δ : ℝ) (i : Fin nx ⊕ Fin ny) := (1-δ)*src i+δ*tgt i
  let S := univ.pi (Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => I))
  let rank := fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j)
  let block (w : (Fin nx ⊕ Fin ny) → ℝ) := diffusionBlockDensity rank (p t)
    (Q t) (phat t) mhat (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp
  have hsrc (i : Fin nx ⊕ Fin ny) : src i ∈ closure I := by
    cases i with
    | inl i =>
      rw [closure_Ioo hlu.ne]
      exact hx i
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
    | inl i => exact Ioo_subset_Icc_self (hBlend δ hδ (.inl i))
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
  have hQ := F.actualTwoRegularBlockDensity_continuousOn_start hlu hNull Lb hb R G hc rank ht xp yp hxp hyp
  have hLimQ : Tendsto (fun δ => block (blend δ)) (𝓝[>] 0) (𝓝 (block src)) :=
    (hQ src hSr).tendsto.comp hLim
  change 0 ≤ block src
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

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
