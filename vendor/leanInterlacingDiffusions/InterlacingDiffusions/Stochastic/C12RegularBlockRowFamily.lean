module

public import InterlacingDiffusions.Stochastic.C12IntegratedRegularBlockMean
public import InterlacingDiffusions.Analysis.C12IntegratedBlockScalarRows
public import InterlacingDiffusions.Analysis.ScalarAffineBackwardJets
import Mathlib.Tactic

/-! Scalar row-family assembly for a regular primal reflecting wall. Upper
rows have extended open domains but obey the original equation only on the
physical trace. Lower rows remain on their genuine interior domain. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix Function
open scoped Topology
namespace InterlacingDiffusions.Analysis
namespace C12JointFamilyOn
variable {A : Type*} [TopologicalSpace A]

/-- The literal terminal speed factor and fixed rank shift preserve genuine
joint row jets. The terminal multiplier is not differentiated in source space. -/
def scalarAffine_terminal {D : Set (ℝ × ℝ)} {F : A → ℝ → ℝ → ℝ}
    (J : C12JointFamilyOn D F) (m : A → ℝ) (hm : Continuous m) (shift : ℝ) :
    C12JointFamilyOn D (fun z t x => m z*(F z t x-shift)) where
  jets z := (J.jets z).scalarAffine (m z) shift
  value := (hm.comp continuous_snd).continuousOn.mul (J.value.sub continuousOn_const)
  time := (hm.comp continuous_snd).continuousOn.mul J.time
  space := (hm.comp continuous_snd).continuousOn.smul J.space
  hessian := (hm.comp continuous_snd).continuousOn.smul J.hessian
end C12JointFamilyOn

namespace C12IntegratedBlock
variable {T : Type*} [MetricSpace T] {nx ny : ℕ} {I : Set ℝ}

/-- Assemble true A/B/C/D jets with distinct upper/lower domains. The physical
PDE and the physical wall's zero first row are preserved, independently of
what equation the even continuation obeys outside the physical side. -/
theorem exists_joint_regular_scalar_block_rows
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (a b ahat bdual : ℝ → ℝ) (DX DY PX : Set (ℝ × ℝ))
    (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (hm : Continuous (fun z : I => mhat z.val))
    (JA : C12JointFamilyOn DX (fun z : I => fun t x => p t x z.val))
    (JF : C12JointFamilyOn DX (fun z : I => fun t x => F t x z.val))
    (JC : C12JointFamilyOn DY (fun z : I => fun t x =>
      -(mhat x)⁻¹ * deriv (fun r => p t r z.val) x))
    (JD : C12JointFamilyOn DY (fun z : I => fun t x => phat t x z.val))
    (hA : ∀ (z : I) t x, (t,x) ∈ PX →
      (JA.jets z).time t x = a x * (JA.jets z).hessian t x 1 1 + b x * (JA.jets z).space t x 1)
    (hF : ∀ (z : I) t x, (t,x) ∈ PX →
      (JF.jets z).time t x = a x * (JF.jets z).hessian t x 1 1 + b x * (JF.jets z).space t x 1)
    (hC : ∀ (z : I) t x, (t,x) ∈ DY →
      (JC.jets z).time t x = ahat x * (JC.jets z).hessian t x 1 1 + bdual x * (JC.jets z).space t x 1)
    (hD : ∀ (z : I) t x, (t,x) ∈ DY →
      (JD.jets z).time t x = ahat x * (JD.jets z).hessian t x 1 1 + bdual x * (JD.jets z).space t x 1)
    (wall : ℝ) (times : Set ℝ)
    (hAw : ∀ (z : I) t, t∈times → (JA.jets z).space t wall 1=0)
    (hFw : ∀ (z : I) t, t∈times → (JF.jets z).space t wall 1=0) :
    let X (z : T) (j : Fin nx) := (xp z j).val
    let Y (z : T) (j : Fin ny) := (yp z j).val
    let D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => DX) (fun _ => DY)
    let Physical : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => PX) (fun _ => DY)
    ∃ K : ∀ i j, C12JointFamilyOn (D i)
        (fun z t x => diffusionBlockRows rank p F phat mhat (X z) (Y z) i t x j),
      (∀ z i j t x, (t,x)∈Physical i →
        ((K i j).jets z).time t x = diffusionBlockRowCoefficient a ahat i x * ((K i j).jets z).hessian t x 1 1 +
          diffusionBlockRowCoefficient b bdual i x * ((K i j).jets z).space t x 1) ∧
      (∀ z (i : Fin nx) j t, t∈times → ((K (.inl i) j).jets z).space t wall 1=0) := by
  let X (z : T) (j : Fin nx) := (xp z j).val
  let Y (z : T) (j : Fin ny) := (yp z j).val
  let D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => DX) (fun _ => DY)
  let K (i j : Fin nx ⊕ Fin ny) : C12JointFamilyOn (D i)
      (fun z t x => diffusionBlockRows rank p F phat mhat (X z) (Y z) i t x j) :=
    match i,j with
    | .inl _, .inl j => JA.comp_terminal (fun z => xp z j) (hxp j)
    | .inl i, .inr j => (JF.scalarAffine_terminal (fun z => mhat z.val) hm (rank i j)).comp_terminal (fun z => yp z j) (hyp j)
    | .inr _, .inl j => JC.comp_terminal (fun z => xp z j) (hxp j)
    | .inr _, .inr j => JD.comp_terminal (fun z => yp z j) (hyp j)
  refine ⟨K,?_,?_⟩
  · intro z i j t x hx
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hA (xp z j) t x hx
      | inr j =>
        simp only [K,C12JointFamilyOn.comp_terminal,C12JointFamilyOn.scalarAffine_terminal,
          C12JetsOn.scalarAffine, _root_.smul_apply,smul_eq_mul]
        change mhat _*(JF.jets _).time t x = a x*(mhat _*(JF.jets _).hessian t x 1 1)+b x*(mhat _*(JF.jets _).space t x 1)
        rw [hF (yp z j) t x hx]
        ring
    | inr i =>
      cases j with
      | inl j => exact hC (xp z j) t x hx
      | inr j => exact hD (yp z j) t x hx
  · intro z i j t ht
    cases j with
    | inl j => exact hAw (xp z j) t ht
    | inr j =>
      change (mhat (yp z j).val • (JF.jets (yp z j)).space t wall) 1=0
      simp only [ _root_.smul_apply,smul_eq_mul,hFw (yp z j) t ht,mul_zero]
end C12IntegratedBlock
end InterlacingDiffusions.Analysis
