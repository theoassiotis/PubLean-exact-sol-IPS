module

public import InterlacingDiffusions.Analysis.TwoRegularCDFEvenFamily
public import InterlacingDiffusions.Analysis.TwoRegularNeumannGraphClosure
public import InterlacingDiffusions.Analysis.TwoRegularNeumannGraphParameters

/-! A family of classical Neumann graph approximations gives joint backward
jets for the even extension through both physical walls. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Analysis
open Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
  {Z : Type*} [TopologicalSpace Z]

local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "A" => Ioi (0 : ℝ)
local notation "J" => Icc l u
local notation "D" => (A ×ˢ Ioo (2*l-u) (2*u-l))

include E in
/-- Integrate the original scale-flux equation, then extend the resulting
joint jets evenly through each physical wall. -/
theorem exists_twoRegularNeumannEven_backwardFamily (hlu : l < u)
    (U Ut : Z → ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun q : (ℝ × ℝ) × Z => U q.2 q.1.1 q.1.2)
      ((A ×ˢ J) ×ˢ univ))
    (hUt : ContinuousOn (fun q : (ℝ × ℝ) × Z => Ut q.2 q.1.1 q.1.2)
      ((A ×ˢ J) ×ˢ univ))
    (hdt : ∀ z t, 0 < t → ∀ x ∈ J, HasDerivAt (fun s => U z s x) (Ut z t x) t)
    (hGraphs : ∀ z t, 0 < t → ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧
        deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      Tendsto (fun n => (eLpNorm (v n - U z t) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - Ut z t) 2 ν).toReal)
        atTop (𝓝 0)) :
    ∃ Q : C12JointFamilyOn D (fun z => twoWallNeumannEven l u (U z)),
      (∀ z t, 0 < t → (Q.jets z).space t l 1 = 0 ∧ (Q.jets z).space t u 1 = 0) ∧
      ∀ z t, 0 < t → ∀ x ∈ J,
        (Q.jets z).time t x =
          a x * (Q.jets z).hessian t x 1 1 + b x * (Q.jets z).space t x 1 := by
  let Ux (z : Z) (t x : ℝ) := twoRegularSpatialJet E (Ut z t) x
  let Uxx (z : Z) (t x : ℝ) := (Ut z t x - b x * Ux z t x) / a x
  let big := (A ×ˢ J) ×ˢ (univ : Set Z)
  have hSlice (G : Z → ℝ → ℝ → ℝ)
      (hG : ContinuousOn (fun q : (ℝ × ℝ) × Z => G q.2 q.1.1 q.1.2) big)
      (z : Z) (t : ℝ) (ht : 0 < t) : ContinuousOn (G z t) J := by
    let e₀ (x : ℝ) : (ℝ × ℝ) × Z := ((t,x),z)
    have he₀ : Continuous e₀ := (continuous_const.prodMk continuous_id).prodMk continuous_const
    exact hG.comp he₀.continuousOn (fun _ hx => ⟨⟨ht,hx⟩,mem_univ _⟩)
  have hClose (z : Z) (t : ℝ) (ht : 0 < t) : Ux z t l = 0 ∧ Ux z t u = 0 ∧
      ∀ x ∈ J, HasDerivWithinAt (U z t) (Ux z t x) J x ∧
        HasDerivWithinAt (Ux z t) (Uxx z t x) J x := by
    obtain ⟨v,hv,hV,hW⟩ := hGraphs z t ht
    have h := twoRegular_neumann_graph_closure E hlu v
      (hSlice U hU z t ht) (hSlice Ut hUt z t ht) hv hV hW
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  let Param := A × Z
  let w (p : Param) (x : ℝ) := Ut p.2 p.1.val x
  have hW : Continuous (fun q : Param × J => w q.1 q.2.val) := by
    let e₀ (q : Param × J) : big := ⟨((q.1.1.val,q.2.val),q.1.2),
      ⟨⟨q.1.1.property,q.2.property⟩,mem_univ _⟩⟩
    have he₀ : Continuous e₀ := by
      have h₁ : Continuous (fun q : Param × J => (q.1.1.val : ℝ)) :=
        continuous_subtype_val.comp continuous_fst.fst
      have h₂ : Continuous (fun q : Param × J => q.2.val) := continuous_subtype_val.comp continuous_snd
      exact ((h₁.prodMk h₂).prodMk continuous_fst.snd).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp hUt).comp he₀
  have hC := continuous_twoRegularSpatialJet_family E hlu.le hW
  have hUx : ContinuousOn (fun q : (ℝ × ℝ) × Z => Ux q.2 q.1.1 q.1.2) big := by
    let f (q : big) : Param × J :=
      ((⟨q.val.1.1,q.property.1.1⟩,q.val.2),⟨q.val.1.2,q.property.1.2⟩)
    have hf : Continuous f := by
      exact ((continuous_subtype_val.fst.fst.subtype_mk _).prodMk continuous_subtype_val.snd).prodMk
        (continuous_subtype_val.fst.snd.subtype_mk _)
    exact continuousOn_iff_continuous_domRestrict.mpr (hC.comp hf)
  have ha : ContinuousOn a J := (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
    (fun _ hx => (E.diffusion_eq hx).symm)
  have hb₀ : ContinuousOn b J := (E.regular.drift.mono (subset_univ _)).congr
    (fun _ hx => (E.drift_eq hx).symm)
  have haC : ContinuousOn (fun q : (ℝ × ℝ) × Z => a q.1.2) big :=
    ha.comp continuous_fst.snd.continuousOn (fun _ h => h.1.2)
  have hbC : ContinuousOn (fun q : (ℝ × ℝ) × Z => b q.1.2) big :=
    hb₀.comp continuous_fst.snd.continuousOn (fun _ h => h.1.2)
  have haPos (x : ℝ) (hx : x ∈ J) : 0 < a x :=
    (E.diffusion_eq hx) ▸ E.regular.positive x (mem_univ _)
  have hUxx : ContinuousOn (fun q : (ℝ × ℝ) × Z => Uxx q.2 q.1.1 q.1.2) big :=
    (hUt.sub (hbC.mul hUx)).div haC (fun q h => (haPos _ h.1.2).ne')
  let hTime (z : Z) (t : ℝ) (ht : t ∈ A) (x : ℝ) (hx : x ∈ J) := hdt z t ht x hx
  let hSpace (z : Z) (t : ℝ) (ht : t ∈ A) (x : ℝ) (hx : x ∈ J) := ((hClose z t ht).2.2 x hx).1
  let hHess (z : Z) (t : ℝ) (ht : t ∈ A) (x : ℝ) (hx : x ∈ J) := ((hClose z t ht).2.2 x hx).2
  let Q := twoWallNeumannEvenJointFamily isOpen_Ioi hlu U Ut Ux Uxx hU hUt hUx hUxx hTime
    hSpace hHess (fun z t ht => (hClose z t ht).1) (fun z t ht => (hClose z t ht).2.1)
  refine ⟨Q,?_,?_⟩
  · intro z t ht
    have hL := (twoWallNeumannEvenJet_readout_of_mem hlu (Q.jets z) (hTime z) (hSpace z)
      (hHess z) ht (show l ∈ J from ⟨le_rfl,hlu.le⟩)).2.1
    have hR := (twoWallNeumannEvenJet_readout_of_mem hlu (Q.jets z) (hTime z) (hSpace z)
      (hHess z) ht (show u ∈ J from ⟨hlu.le,le_rfl⟩)).2.1
    exact ⟨hL.trans (hClose z t ht).1,hR.trans (hClose z t ht).2.1⟩
  · intro z t ht x hx
    obtain ⟨h₁,h₂,h₃⟩ := twoWallNeumannEvenJet_readout_of_mem hlu (Q.jets z) (hTime z)
      (hSpace z) (hHess z) ht hx
    rw [h₁,h₂,h₃]
    unfold Uxx
    field_simp [(haPos x hx).ne']
    ring

end InterlacingDiffusions.Analysis
