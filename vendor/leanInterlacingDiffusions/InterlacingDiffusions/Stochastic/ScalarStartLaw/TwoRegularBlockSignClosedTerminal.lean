module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSign
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFTime
import Mathlib.Analysis.Convex.Topology

/-! Joint positive-time continuity and the pointwise determinant sign for
weakly interlaced interior terminal arrays. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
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

/-- The literal determinant is jointly continuous in positive time,
physical starts, and interior terminal coordinates. -/
theorem actualTwoRegularBlockDensity_continuousOn_positive {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    let Pair := (Fin nx → ℝ) × (Fin ny → ℝ)
    let S₁ : Set Pair := (univ.pi fun _ => J) ×ˢ (univ.pi fun _ => I)
    let S₂ : Set Pair := (univ.pi fun _ => I) ×ˢ (univ.pi fun _ => I)
    ContinuousOn (fun v : ℝ × Pair × Pair => diffusionBlockDensity rank
      (p v.1.toNNReal) (Q v.1.toNNReal) (phat v.1.toNNReal) mhat
      v.2.1.1 v.2.2.1 v.2.1.2 v.2.2.2) (Ioi 0 ×ˢ (S₁ ×ˢ S₂)) := by
  intro Pair S₁ S₂
  let S : Set (ℝ × Pair × Pair) := Ioi 0 ×ˢ (S₁ ×ˢ S₂)
  let t (v : S) := v.val.1
  let x (v : S) := v.val.2.1.1
  let y (v : S) := v.val.2.1.2
  let xp (v : S) := v.val.2.2.1
  let yp (v : S) := v.val.2.2.2
  have ht : Continuous t := continuous_subtype_val.fst
  have hx (i : Fin nx) : Continuous (fun v : S => x v i) :=
    (continuous_apply i).comp continuous_subtype_val.snd.fst.fst
  have hy (i : Fin ny) : Continuous (fun v : S => y v i) :=
    (continuous_apply i).comp continuous_subtype_val.snd.fst.snd
  have hxp (i : Fin nx) : Continuous (fun v : S => xp v i) :=
    (continuous_apply i).comp continuous_subtype_val.snd.snd.fst
  have hyp (i : Fin ny) : Continuous (fun v : S => yp v i) :=
    (continuous_apply i).comp continuous_subtype_val.snd.snd.snd
  have htI (v : S) : 0 < t v := v.property.1
  have hyI (v : S) (i : Fin ny) : y v i ∈ I := mem_univ_pi.mp v.property.2.1.2 i
  have hxpI (v : S) (i : Fin nx) : xp v i ∈ I := mem_univ_pi.mp v.property.2.2.1 i
  have hypI (v : S) (i : Fin ny) : yp v i ∈ I := mem_univ_pi.mp v.property.2.2.2 i
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · change Continuous (fun v : S => p (t v).toNNReal (x v i) (xp v j))
    exact (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).comp_continuous
      (ht.prodMk ((hx i).prodMk (hxp j))) (fun v => ⟨htI v,mem_univ _,hxpI v j⟩)
  · change Continuous (fun v : S => mhat (yp v j) * (Q (t v).toNNReal (x v i) (yp v j) - rank i j))
    have hm := (R.scaleDensity_continuousOn hc 1).comp_continuous (hyp j) (fun v => hypI v j)
    have hQ := (F.reflectedClosedRealCDF_joint_continuousOn hlu hNull Lb hb).comp_continuous
      (ht.prodMk ((hx i).prodMk (hyp j))) (fun v => ⟨htI v,mem_univ _,mem_univ _⟩)
    exact hm.mul (hQ.sub continuous_const)
  · change Continuous (fun v : S => diffusionTerminalC (p (t v).toNNReal) mhat (y v i) (xp v j))
    have hC := (actualLifetimeRegularDensityReal_joint_start_derivs G Rd hNull hc hkhat).1.comp_continuous
      ((ht.prodMk (hy i)).prodMk (hxp j)) (fun v => ⟨⟨htI v,hyI v i⟩,hxpI v j⟩)
    have hm := (R.scaleDensity_continuousOn hc 1).comp_continuous (hy i) (fun v => hyI v i)
    have hCD := hC.div hm (fun v => (scalarScaleDensity_pos a b c one_pos (y v i)).ne')
    convert hCD using 1
    funext v
    exact F.twoRegular_diffusionTerminalC_eq_dual_deriv hlu hNull Lb hb R G hc hkhat
      (Real.toNNReal_pos.mpr (htI v)) mhat ⟨y v i,hyI v i⟩ ⟨xp v j,hxpI v j⟩
  · change Continuous (fun v : S => phat (t v).toNNReal (y v i) (yp v j))
    have hD : ContinuousOn (fun v : ℝ × ℝ × ℝ => phat v.1.toNNReal v.2.1 v.2.2)
        (Ioi 0 ×ˢ (I ×ˢ I)) := fun v hv =>
      (actualLifetimeRegularDensityReal_continuousAt G Rd hNull hc hkhat hv.1 hv.2.1 hv.2.2).continuousWithinAt
    exact hD.comp_continuous (ht.prodMk ((hy i).prodMk (hyp j)))
      (fun v => ⟨htI v,hyI v i,hypI v j⟩)

private theorem exists_strictMono_Ioo (hlu : l < u) (m : ℕ) :
    ∃ f : Fin m → ℝ, StrictMono f ∧ ∀ i, f i ∈ Ioo l u := by
  let f (i : Fin m) := l + (u - l) * ((i.val : ℝ) + 1) / ((m : ℝ) + 1)
  have hspan : 0 < u-l := sub_pos.mpr hlu
  have hden : 0 < (m : ℝ)+1 := by positivity
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have hstep : (i.val : ℝ)+1 < (j.val : ℝ)+1 := by linarith
    dsimp only [f]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hstep hspan) hden]
  · intro i
    have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    have hi₀ : 0 < (i.val : ℝ) + 1 := by positivity
    have hp := div_pos (mul_pos hspan hi₀) hden
    have he : (u-l) * ((i.val : ℝ)+1) / ((m : ℝ)+1) < u-l := by
      apply (div_lt_iff₀ hden).mpr
      exact mul_lt_mul_of_pos_left (show (i.val : ℝ)+1 < (m : ℝ)+1 by linarith) hspan
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩

/-- The literal block remains pointwise nonnegative when both the starting
and terminal arrays satisfy weak interlacing. The terminal coordinates
are still in the physical interior where the density is defined. -/
theorem actualTwoRegularBlockDensity_nonneg_weak_terminal {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : Monotone (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t) (Q t) (phat t) mhat x xp y yp := by
  obtain ⟨w, hwMono, hwI⟩ := exists_strictMono_Ioo hlu m
  let tgt := Sum.elim xp yp
  let anchor (i : Fin nx ⊕ Fin ny) := w (r.symm i)
  let blend (δ : ℝ) (i : Fin nx ⊕ Fin ny) := (1-δ)*tgt i+δ*anchor i
  let pair (δ : ℝ) := ((fun i : Fin nx => blend δ (.inl i)), (fun j : Fin ny => blend δ (.inr j)))
  let rank := fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j)
  let Pair := (Fin nx → ℝ) × (Fin ny → ℝ)
  let S₁ : Set Pair := (univ.pi fun _ => J) ×ˢ (univ.pi fun _ => I)
  let S₂ : Set Pair := (univ.pi fun _ => I) ×ˢ (univ.pi fun _ => I)
  let S : Set (ℝ × Pair × Pair) := Ioi 0 ×ˢ (S₁ ×ˢ S₂)
  let path (δ : ℝ) : ℝ × Pair × Pair := (t,(x,y),pair δ)
  let q (v : ℝ × Pair × Pair) := diffusionBlockDensity rank (p v.1.toNNReal)
    (Q v.1.toNNReal) (phat v.1.toNNReal) mhat v.2.1.1 v.2.2.1 v.2.1.2 v.2.2.2
  have hStartI : (x,y) ∈ S₁ := ⟨mem_univ_pi.mpr hx,mem_univ_pi.mpr hy⟩
  have hTerminalI : (xp,yp) ∈ S₂ := ⟨mem_univ_pi.mpr hxp,mem_univ_pi.mpr hyp⟩
  have hT : (t : ℝ) ∈ Ioi (0 : ℝ) := NNReal.coe_pos.mpr ht
  have hPath₀ : path 0 = ((t : ℝ),(x,y),(xp,yp)) := by
    simp only [path,pair,blend,sub_zero,one_mul,zero_mul,add_zero,tgt,Sum.elim_inl,Sum.elim_inr]
  have hPathI₀ : path 0 ∈ S := hPath₀ ▸ ⟨hT,hStartI,hTerminalI⟩
  have hBlendC (i : Fin nx ⊕ Fin ny) : Continuous (fun δ => blend δ i) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hPathC : Continuous path := continuous_const.prodMk (continuous_const.prodMk
    ((continuous_pi (fun i => hBlendC (.inl i))).prodMk (continuous_pi (fun j => hBlendC (.inr j)))))
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with δ h₀ h₁
    exact ⟨h₀,h₁⟩
  have hTgt (i : Fin nx ⊕ Fin ny) : tgt i ∈ I := by
    cases i with
    | inl i => exact hxp i
    | inr j => exact hyp j
  have hBlend (δ : ℝ) (hδ : δ ∈ Ioo 0 1) (i : Fin nx ⊕ Fin ny) : blend δ i ∈ I := by
    simpa only [blend,smul_eq_mul] using (convex_Ioo (𝕜 := ℝ) l u) (hTgt i)
      (hwI (r.symm i)) (sub_nonneg.mpr hδ.2.le) hδ.1.le (sub_add_cancel 1 δ)
  have hPathI : ∀ᶠ δ : ℝ in 𝓝[>] 0, path δ ∈ S := hδ.mono (fun δ hδ =>
    ⟨hT,hStartI,mem_univ_pi.mpr (fun i => hBlend δ hδ (.inl i)),
      mem_univ_pi.mpr (fun j => hBlend δ hδ (.inr j))⟩)
  have hLimit : Tendsto path (𝓝[>] 0) (𝓝[S] (path 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨hPathC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hPathI⟩
  have hContinuous := F.actualTwoRegularBlockDensity_continuousOn_positive hlu hNull Lb hb R G hc rank
  have hQ : Tendsto (q ∘ path) (𝓝[>] 0) (𝓝 (q (path 0))) :=
    (hContinuous (path 0) hPathI₀).tendsto.comp hLimit
  have hSign : 0 ≤ q (path 0) := by
    apply ge_of_tendsto hQ
    filter_upwards [hδ] with δ hδ
    have hStrict : StrictMono (Sum.elim (pair δ).1 (pair δ).2 ∘ r) := by
      have he : Sum.elim (pair δ).1 (pair δ).2 = blend δ := by funext i; cases i <;> rfl
      rw [he]
      intro i j hij
      have h := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hTerminal hij.le) (sub_nonneg.mpr hδ.2.le))
        (mul_lt_mul_of_pos_left (hwMono hij) hδ.1)
      simpa only [Function.comp_apply,blend,anchor,Equiv.symm_apply_apply] using h
    simpa only [Function.comp_apply,q,path,Real.toNNReal_coe] using
      F.actualTwoRegularBlockDensity_nonneg_weak hlu hNull Lb hb R G hc r ht x (pair δ).1 y (pair δ).2
        hx (fun i => hBlend δ hδ (.inl i)) hy (fun j => hBlend δ hδ (.inr j)) hStart hStrict
  simpa only [hPath₀,q,Real.toNNReal_coe] using hSign

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
