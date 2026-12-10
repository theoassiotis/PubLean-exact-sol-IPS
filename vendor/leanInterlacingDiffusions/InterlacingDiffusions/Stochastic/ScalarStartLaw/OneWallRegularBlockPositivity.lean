module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockSignLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRectanglePositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedBlockPositivity
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks

/-! Nonnegative actual one-wall block determinants from transposed
rectangles of the killed Siegmund dual. -/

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

private theorem eventually_perturb_rank_windows {α β : Type*} {m : ℕ}
    (r : Fin m ≃ α ⊕ β) (q : ℝ → α ⊕ β → ℝ)
    (hC : ∀ i, Continuous (fun k => q k i)) (z : α ⊕ β → ℝ)
    (hZero : q 0 = z) (hStrict : StrictMono (z ∘ r)) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ ⦃i j : Fin m⦄, i < j → q k (r i) < z (r j) := by
  have h := LifetimeScalarKernelFamily.eventually_rank_windows_separated r q hC (hZero ▸ hStrict)
  rw [hZero] at h
  exact h.mono (fun k hk _ _ hij => hk _ _ hij)

include q₀ huv hEnd in
/-- The continued primal block on strictly ranked interior arrays is
nonnegative. This uses the full killed-dual CDF rectangle, including its
endpoint conventions, and the genuine scalar jets of the primal block. -/
theorem actualOneWallBlockDensity_nonneg_strict {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  apply F.actualOneWallBlockDensity_nonneg_of_rectangles G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd (flowRankShift (fun z => (r.symm z).val)) ht x xp y yp
    (fun i => Or.inr (hx i)) hxp hy hyp
  let src (d : ℝ) := Sum.elim x (fun j => y j+d)
  let tgt (d : ℝ) := Sum.elim (fun j => xp j+d) yp
  have hSrcC (i : Fin nx ⊕ Fin ny) : Continuous (fun d => src d i) := by
    cases i with
    | inl i => exact continuous_const
    | inr j => exact continuous_const.add continuous_id
  have hTgtC (i : Fin nx ⊕ Fin ny) : Continuous (fun d => tgt d i) := by
    cases i with
    | inl i => exact continuous_const.add continuous_id
    | inr j => exact continuous_const
  have hSrc₀ : src 0 = Sum.elim x y := by funext i; cases i <;> simp [src]
  have hTgt₀ : tgt 0 = Sum.elim xp yp := by funext i; cases i <;> simp [tgt]
  have hSrc := eventually_perturb_rank_windows r src hSrcC _ hSrc₀ hStart
  have hTgt := eventually_perturb_rank_windows r tgt hTgtC _ hTgt₀ hTerminal
  have hYmem := LifetimeScalarKernelFamily.eventually_rightShift_mem_of_open R.isOpen y hy
  have hXmem := LifetimeScalarKernelFamily.eventually_rightShift_mem_of_open R.isOpen xp hxp
  filter_upwards [hSrc,hYmem,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hs hYi hδ
  filter_upwards [hTgt,hXmem,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d htgt hXi hd
  let X (i : Fin nx) : I := ⟨x i,hx i⟩
  let LX (i : Fin nx) : I := ⟨xp i,hxp i⟩
  let UX (i : Fin nx) : I := ⟨xp i+d,hXi i⟩
  let LY (j : Fin ny) : I := ⟨y j,hy j⟩
  let UY (j : Fin ny) : I := ⟨y j+δ,hYi j⟩
  let Y (j : Fin ny) : I := ⟨yp j,hyp j⟩
  have hS (i j : Fin m) (hij : i < j) : Sum.elim X UY (r i) < Sum.elim X LY (r j) := by
    change (Sum.elim X UY (r i)).val < (Sum.elim X LY (r j)).val
    cases hi : r i <;> cases hj : r j <;>
      simpa only [src,hi,hj,Sum.elim_inl,Sum.elim_inr,X,LY,UY] using hs hij
  have hT (i j : Fin m) (hij : i < j) : Sum.elim UX Y (r i) < Sum.elim LX Y (r j) := by
    change (Sum.elim UX Y (r i)).val < (Sum.elim LX Y (r j)).val
    cases hi : r i <;> cases hj : r j <;>
      simpa only [tgt,hi,hj,Sum.elim_inl,Sum.elim_inr,LX,UX,Y] using htgt hij
  have hδ' : 0 < δ := hδ
  have hd' : 0 < d := hd
  exact (F.absorbedRealCDFRectangle_det_mem_Icc_of_strict_rank_separation G R D hNull hc hk
    L hb hρ hNoise q₀ hEnd t ht r X LY UY LX UX Y
    (fun _ => le_add_of_nonneg_right hd'.le) (fun _ => le_add_of_nonneg_right hδ'.le)
    (fun {_ _} hij => hS _ _ hij) (fun {_ _} hij => hT _ _ hij)).1

include q₀ huv hEnd in
/-- The actual signed determinant is nonnegative at weakly interlacing
half-closed starts and strict interior terminals. -/
theorem actualOneWallBlockDensity_nonneg_weak {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp :=
  F.actualOneWallBlockDensity_nonneg_weak_of_strict G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd r ht x xp y yp hx hxp hy hyp hStart hTerminal
    (fun xx yy hxx hyy hStrict => F.actualOneWallBlockDensity_nonneg_strict G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd r ht xx xp yy yp hxx hxp hyy hyp hStrict hTerminal)

include q₀ huv hEnd in
theorem actualOneWallUnequalDensity_ae_nonneg_on_inverseFibre {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hz : ∀ j, z j ∈ I)
    (hStart : unequalInterlaces x y) :
    ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict (inverseFibre z)),
      0 ≤ BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y z := by
  filter_upwards [ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (inverseFibre z),
    ae_strictMono_unequalFlowRankEquiv_on_inverseFibre I z] with xp hxp hTerminal
  have h := F.actualOneWallBlockDensity_nonneg_weak G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
    (unequalFlowRankEquiv n) ht x xp y z hx hxp hy hz (monotone_unequalFlowRankEquiv hStart) hTerminal
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,unequalFlowRankEquiv_symm_val,
    unequalFlowRankShift_upperRight] using h

include q₀ huv hEnd in
theorem actualOneWallEqualDensity_ae_nonneg_on_inverseFibre {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hz : ∀ j, z j ∈ I)
    (hStart : equalInterlaces x y) :
    ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
      0 ≤ BlockFormula.equalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y z := by
  filter_upwards [ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (equalInverseFibre z),
    ae_strictMono_equalFlowRankEquiv_on_inverseFibre I z] with xp hxp hTerminal
  have h := F.actualOneWallBlockDensity_nonneg_weak G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
    (equalFlowRankEquiv n) ht x xp y z hx hxp hy hz (monotone_equalFlowRankEquiv hStart) hTerminal
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity,equalFlowRankEquiv_symm_val,
    equalFlowRankShift_upperRight] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
