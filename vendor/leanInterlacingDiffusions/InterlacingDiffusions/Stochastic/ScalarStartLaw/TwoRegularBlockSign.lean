module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignRectangle
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedBlockPositivity
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks

/-! Nonnegative actual two-wall block determinants from transposed
rectangles of the absorbed Siegmund dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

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
local notation "kd" => (1 / (E.diffusion c * 1))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

private theorem eventually_perturb_rank_windows {α β : Type*} {m : ℕ}
    (r : Fin m ≃ α ⊕ β) (q : ℝ → α ⊕ β → ℝ)
    (hC : ∀ i, Continuous (fun k => q k i)) (z : α ⊕ β → ℝ)
    (hZero : q 0 = z) (hStrict : StrictMono (z ∘ r)) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ ⦃i j : Fin m⦄, i < j → q k (r i) < z (r j) := by
  have h := LifetimeScalarKernelFamily.eventually_rank_windows_separated r q hC (hZero ▸ hStrict)
  rw [hZero] at h
  exact h.mono (fun k hk _ _ hij => hk _ _ hij)

/-- The reflected primal block on strictly ranked interior arrays is
nonnegative. This uses the full killed-dual CDF rectangle, including its
endpoint conventions, and the genuine scalar jets of the primal block. -/
theorem actualTwoRegularBlockDensity_nonneg_strict {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t) (Q t) (phat t) mhat x xp y yp := by
  apply F.actualTwoRegularBlockDensity_nonneg_of_rectangles hlu hNull Lb hb R G hc
    (flowRankShift (fun z => (r.symm z).val)) ht x xp y yp hxp hy hyp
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
  exact (F.reflectedClosedRealCDFRectangle_det_mem_Icc_of_strict_rank_separation hlu G hNull hc
    t ht r X LY UY LX UX Y
    (fun _ => le_add_of_nonneg_right hd'.le) (fun _ => le_add_of_nonneg_right hδ'.le)
    (fun {_ _} hij => hS _ _ hij) (fun {_ _} hij => hT _ _ hij)).1

/-- The actual signed determinant is nonnegative at weakly interlacing
closed starts and strict interior terminals. -/
theorem actualTwoRegularBlockDensity_nonneg_weak {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t) (Q t) (phat t) mhat x xp y yp :=
  F.actualTwoRegularBlockDensity_nonneg_weak_of_strict hlu hNull Lb hb R G hc
    r ht x xp y yp hx hxp hy hyp hStart hTerminal
    (fun xx yy hxx hyy hStrict => F.actualTwoRegularBlockDensity_nonneg_strict hlu hNull Lb hb R G hc
      r ht xx xp yy yp hxx hxp hyy hyp hStrict hTerminal)

theorem actualTwoRegularUnequalDensity_ae_nonneg_on_inverseFibre {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) (hy : ∀ j, y j ∈ I) (hz : ∀ j, z j ∈ I)
    (hStart : unequalInterlaces x y) :
    ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict (inverseFibre z)),
      0 ≤ BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x xp y z := by
  filter_upwards [ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (inverseFibre z),
    ae_strictMono_unequalFlowRankEquiv_on_inverseFibre I z] with xp hxp hTerminal
  have h := F.actualTwoRegularBlockDensity_nonneg_weak hlu hNull Lb hb R G hc
    (unequalFlowRankEquiv n) ht x xp y z hx hxp hy hz (monotone_unequalFlowRankEquiv hStart) hTerminal
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,unequalFlowRankEquiv_symm_val,
    unequalFlowRankShift_upperRight] using h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
