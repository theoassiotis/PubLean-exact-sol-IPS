module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointInteriorCD
public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily

/-! Joint (C^{1,2}) source jets of the four literal scalar entries for
the terminal determinant. Upper rows use a common even extension; both
lower rows use their original killed-dual backward equation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 4
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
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
local notation "U" => Ioo (2*l-u) (2*u-l)
local notation "J" => Icc l u
local notation "A" => Ioi (0 : ℝ)
local notation "DX" => (A ×ˢ U)
local notation "DY" => (A ×ˢ I)
local notation "PX" => (A ×ˢ J)
local notation "mid" => ((l+u)/2)
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "phat" => actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull hc hkhat
local notation "p₀" => (fun (r v z : ℝ) => F.reflectedLebesgueDensity hlu hNull Lb hb R r.toNNReal v z)
local notation "p" => (fun (r v z : ℝ) => twoWallNeumannEven l u (fun s x => p₀ s x z) r v)
local notation "cdf₀" => (fun (r v z : ℝ) => F.reflectedClosedRealCDF hlu r.toNNReal v z)
local notation "cdf" => (fun (r v z : ℝ) => twoWallNeumannEven l u (fun s x => cdf₀ s x z) r v)
local notation "bhat" => (fun x => deriv a x-b x)

lemma twoRegular_physical_subset_even (hlu : l < u) : Icc l u ⊆ U := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

include hNull hb R G hc in
/-- All actual row entries admit joint backward jets on the required
domains, with the two genuine upper Neumann conditions and original
physical coefficients. -/
theorem exists_actualTwoRegularBlock_joint_row_families {T : Type*} [MetricSpace T] {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j)) :
    let Dom : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) :=
      fun i => A ×ˢ Sum.elim (fun _ : Fin nx => U) (fun _ : Fin ny => I) i
    ∃ K : ∀ i j, C12JointFamilyOn (Dom i) (fun (z : T) t x =>
        diffusionBlockRows rank p cdf phat mhat (fun k => (xp z k).val) (fun k => (yp z k).val) i t x j),
      (∀ (z : T) i j t x, 0 < t →
        x ∈ Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => I) i →
        ((K i j).jets z).time t x = a x * ((K i j).jets z).hessian t x 1 1 +
          diffusionBlockRowCoefficient b bhat i x * ((K i j).jets z).space t x 1) ∧
      (∀ (z : T) (i : Fin nx) j t, 0 < t → ((K (.inl i) j).jets z).space t l 1 = 0) ∧
      (∀ (z : T) (i : Fin nx) j t, 0 < t → ((K (.inl i) j).jets z).space t u 1 = 0) := by
  let JI : I ⊆ U := Ioo_subset_Icc_self.trans (twoRegular_physical_subset_even hlu)
  obtain ⟨JA,hAw,hA⟩ := F.exists_reflectedLebesgueDensity_even_jointC12 hlu hNull Lb hb R
  obtain ⟨JF₀,hFw,hF⟩ := F.exists_reflectedClosedRealCDF_even_jointC12 hlu hNull Lb hb R
  let JF : C12JointFamilyOn DX (fun z : I => fun t x => cdf t x z.val) :=
    JF₀.comp_terminal Subtype.val continuous_subtype_val
  have hStart (z x : I) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun v => p t v z.val) (-deriv (fun v => phat t v x.val) z.val) x.val := by
    have hp := F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull Lb hb R G hc hkhat
      (Real.toNNReal_pos.mpr ht) x z
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds x.property] with v hv
    exact twoWallNeumannEven_eq_of_mem (fun s w => p₀ s w z.val) (t := t) (Ioo_subset_Icc_self hv)
  obtain ⟨JC₀,hC₀⟩ := exists_actualTwoRegularDualC_joint_backward_jets
    G hNull hc one_pos R p (JA.mono (prod_mono Subset.rfl JI))
    (fun z t x hx => hA z t hx.1 x (Ioo_subset_Icc_self hx.2)) hStart
  obtain ⟨JD,hD⟩ := exists_actualTwoRegularDualD_joint_backward_jets G hNull hc one_pos
  have hmid : mid ∈ I := ⟨by linarith, by linarith⟩
  let d : ℝ := mhat c
  let JC₁ := JC₀.scalarAffine_terminal (fun _ => d⁻¹) continuous_const 0
  let JC : C12JointFamilyOn DY (fun z : I => fun t x => -(mhat x)⁻¹ * deriv (fun v => p t v z.val) x) :=
    JC₁.congr (isOpen_Ioi.prod isOpen_Ioo) (by
      intro z q hq
      have hm := E.scaleDensity_change_anchor (Ioo_subset_Icc_self hmid)
        (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hq.2)
      change d⁻¹ * (scalarBlockCEntry a b c 1 (fun t x => p t x z.val) q.1 q.2 - 0) =
        -(mhat q.2)⁻¹ * deriv (fun v => p q.1 v z.val) q.2
      rw [sub_zero,scalarBlockCEntry,hm,_root_.mul_inv_rev]
      dsimp only [d]
      ring)
  have hC (z : I) (t x : ℝ) (hx : (t,x) ∈ DY) :
      (JC.jets z).time t x = a x * (JC.jets z).hessian t x 1 1 + bhat x * (JC.jets z).space t x 1 := by
    simp only [JC,JC₁,C12JointFamilyOn.congr,C12JointFamilyOn.scalarAffine_terminal,
      C12JetsOn.congr,C12JetsOn.scalarAffine,_root_.smul_apply,smul_eq_mul]
    rw [hC₀ z t x hx]
    ring
  have hassemble (wall : ℝ)
      (hw₁ : ∀ (z : I) t, 0 < t → (JA.jets z).space t wall 1 = 0)
      (hw₂ : ∀ (z : I) t, 0 < t → (JF.jets z).space t wall 1 = 0) :=
    C12IntegratedBlock.exists_joint_regular_scalar_block_rows rank p cdf phat mhat a b a bhat
    DX DY PX xp yp hxp hyp (continuousOn_iff_continuous_domRestrict.mp (R.scaleDensity_continuousOn hmid 1))
    JA JF JC JD (fun z t x hx => hA z t hx.1 x hx.2) (fun z t x hx => hF z t hx.1 x hx.2) hC hD
    wall A hw₁ hw₂
  obtain ⟨Kl,hKl,hL⟩ := hassemble l (fun z t ht => (hAw z t ht).1) (fun z t ht => (hFw z t ht).1)
  obtain ⟨Ku,_,hU⟩ := hassemble u (fun z t ht => (hAw z t ht).2) (fun z t ht => (hFw z t ht).2)
  refine ⟨fun i j => ?_,?_,?_,?_⟩
  · cases i with
    | inl i => exact Kl (.inl i) j
    | inr i => exact Kl (.inr i) j
  · intro z i j t x ht hx
    cases i with
    | inl i => exact hKl z (.inl i) j t x ⟨ht,hx⟩
    | inr i => exact hKl z (.inr i) j t x ⟨ht,hx⟩
  · exact hL
  · intro z i j t ht
    have hu : (t,u) ∈ DX := ⟨ht,twoRegular_physical_subset_even hlu ⟨hlu.le,le_rfl⟩⟩
    have he := (((Kl (.inl i) j).jets z).scalar_hasDerivAt_space hu).unique
      (((Ku (.inl i) j).jets z).scalar_hasDerivAt_space hu)
    exact he.trans (hU z i j t ht)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
