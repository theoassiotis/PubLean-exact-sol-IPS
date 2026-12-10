module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedBlockDensity
public import InterlacingDiffusions.Analysis.C12BackwardBlock
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! The coalescing rectangle sign and reflecting-face derivative for
the literal absorbed block with nonregular endpoints. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

include hv hL hU in
theorem actual_absorbedBlockDensity_nonneg_strict {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j))
      (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  have hP := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  exact F.absorbedBlockDensity_nonneg_of_killed_density R hc (fun N _ hN => hNull N hN)
    r t (p t) (phat t) mhat x xp y yp hx hxp hy hyp hStart hTerminal
    (fun z => (hP.1 z).2)
    (fun z hz => actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht ⟨z,hz⟩)
    (fun z hz w _ => hP.2.1 ⟨z,hz⟩ w)
    (fun i j => actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk ht (hy i) ⟨xp j,hxp j⟩)
    (fun i j => actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU ht
      ⟨y i,hy i⟩ ⟨yp j,hyp j⟩)
    (fun i j => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨yp j,hyp j⟩ ⟨y i,hy i⟩)
    (fun i => scalarScaleDensity_pos a b c hk _) (fun j => scalarScaleDensity_pos a b c hk _)

include hv hL hU in
theorem actual_absorbedBlockDensity_reflecting_deriv_zero {nx ny : ℕ}
    (S : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hy : y j ∈ I)
    (hxp : ∀ k, xp k ∈ I) (hyp : ∀ k, yp k ∈ I) :
    HasDerivAt (fun r => diffusionBlockDensity S (p t) (F.absorbedRealCDF t) (phat t) mhat
      (Function.update x i r) xp y yp) 0 (x i) :=
  hasDerivAt_diffusionBlockDensity_reflecting S (p t) (F.absorbedRealCDF t) (phat t) mhat
    x xp y yp i j hxy (scalarScaleDensity_pos a b c hk _).ne'
    (fun k => actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk ht hy ⟨xp k,hxp k⟩)
    (fun k => actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU ht
      ⟨y j,hy⟩ ⟨yp k,hyp k⟩)
    (fun k => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨yp k,hyp k⟩ ⟨y j,hy⟩)

include hv hL hU in
theorem actual_absorbedBlockDensity_continuousOn_start {nx ny : ℕ}
    (S : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hyp : ∀ i, yp i ∈ I) :
    ContinuousOn
      (fun w : (Fin nx ⊕ Fin ny) → ℝ =>
        diffusionBlockDensity S (p t) (F.absorbedRealCDF t) (phat t) mhat
          (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp)
      {w | ∀ i, w i ∈ I} := by
  let W : Set ((Fin nx ⊕ Fin ny) → ℝ) := {w | ∀ i, w i ∈ I}
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  have hCoord (i : Fin nx ⊕ Fin ny) : Continuous (fun w : W => w.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hPr (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun x => p t x z) I :=
    (actualLifetimeRegularDensity_continuousOn_pair F R hNull hc hk ht).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hz⟩)
  have hDu (z : ℝ) (hz : z ∈ I) : ContinuousOn (fun x => phat t x z) I :=
    (actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) ht).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hz⟩)
  rcases i with i|i <;> rcases j with j|j
  · change Continuous (fun w : W => p t (w.val (.inl i)) (xp j))
    exact (hPr (xp j) (hxp j)).comp_continuous (hCoord (.inl i)) (fun w => w.property _)
  · change Continuous (fun w : W => mhat (yp j)*(F.absorbedRealCDF t (w.val (.inl i)) (yp j)-S i j))
    have hF : ContinuousOn (fun x => F.absorbedRealCDF t x (yp j)) I := fun x hx =>
      (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU ht
        ⟨x,hx⟩ ⟨yp j,hyp j⟩).continuousAt.continuousWithinAt
    exact continuous_const.mul ((hF.comp_continuous (hCoord (.inl i))
      (fun w => w.property _)).sub continuous_const)
  · change Continuous (fun w : W => -(mhat (w.val (.inr i)))⁻¹ *
        deriv (fun x => p t x (xp j)) (w.val (.inr i)))
    have hm := (R.scaleDensity_continuousOn hc k).comp_continuous
      (hCoord (.inr i)) (fun w => w.property _)
    have hD := (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp_continuous
      ((hCoord (.inr i)).prodMk continuous_const) (fun w => ⟨w.property _,hxp j⟩)
    exact (hm.inv₀ (fun _ => (scalarScaleDensity_pos a b c hk _).ne')).neg.mul hD
  · change Continuous (fun w : W => phat t (w.val (.inr i)) (yp j))
    exact (hDu (yp j) (hyp j)).comp_continuous (hCoord (.inr i)) (fun w => w.property _)

include hv hL hU in
/-- Reflection-contact starts are limits of strict starts at each positive
time. The terminal state is taken in the strict Lebesgue carrier. -/
theorem actual_absorbedBlockDensity_nonneg_weak_start {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j))
      (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  let w := Sum.elim x y
  let z (δ : ℝ) (i : Fin nx ⊕ Fin ny) := w i + δ*((r.symm i).val : ℝ)
  let S : Matrix (Fin nx) (Fin ny) ℝ :=
    fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let W : Set ((Fin nx ⊕ Fin ny) → ℝ) := {w | ∀ i, w i ∈ I}
  let Q (w : (Fin nx ⊕ Fin ny) → ℝ) := diffusionBlockDensity S (p t) (F.absorbedRealCDF t)
    (phat t) mhat (fun i => w (.inl i)) xp (fun j => w (.inr j)) yp
  have hw : w ∈ W := fun i => Sum.rec (fun k => hx k) (fun k => hy k) i
  have hz : Continuous z :=
    continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hZero : z 0 = w := by ext i; simp [z]
  have hzt : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 w) :=
    hZero ▸ (hz.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), z δ ∈ W := by
    have hi (i : Fin nx ⊕ Fin ny) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), z δ i ∈ I :=
      ((continuous_apply i).continuousAt.tendsto.comp hzt) (R.isOpen.mem_nhds (hw i))
    exact eventually_all.mpr hi
  have hQ := actual_absorbedBlockDensity_continuousOn_start F G R hNull hc hk hv hL hU S ht xp yp hxp hyp
  have hLim : Tendsto (fun δ => Q (z δ)) (𝓝[>] (0 : ℝ)) (𝓝 (Q w)) :=
    (hQ w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hzt,hNear⟩)
  change 0 ≤ Q w
  apply ge_of_tendsto hLim
  filter_upwards [hNear,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδI hδ
  let xδ (i : Fin nx) := z δ (.inl i)
  let yδ (i : Fin ny) := z δ (.inr i)
  have he : Sum.elim xδ yδ = z δ := by ext i; cases i <;> rfl
  have hStrict : StrictMono (Sum.elim xδ yδ ∘ r) := by
    rw [he]
    intro i j hij
    have hji : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    have hδR : 0 < δ := hδ
    change w (r i) + δ*(((r.symm (r i)).val : ℝ)) <
      w (r j) + δ*(((r.symm (r j)).val : ℝ))
    simp only [Equiv.symm_apply_apply]
    exact add_lt_add_of_le_of_lt (hStart hij.le) (mul_lt_mul_of_pos_left hji hδR)
  exact actual_absorbedBlockDensity_nonneg_strict F G R hNull hc hk hv hL hU r ht xδ xp yδ yp
    (fun i => hδI (.inl i)) hxp (fun i => hδI (.inr i)) hyp hStrict hTerminal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
