module

public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Assembling the four actual scalar jet families at a continuously
parameterized terminal tuple. -/

@[expose] public section
noncomputable section

open Set Function Matrix
open scoped Topology

namespace InterlacingDiffusions.Analysis.C12IntegratedBlock

variable {T : Type*} [MetricSpace T] {nx ny : ℕ} {I : Set ℝ} {D : Set (ℝ × ℝ)}

/-- Assemble the four continuous scalar families into literal block row
families with their backwards PDE. Each row uses the given continuously
parameterized terminal coordinates and the common fixed rank matrix. -/
theorem exists_joint_scalar_block_rows
    (B : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (a b bdual : ℝ → ℝ)
    (xp : T → Fin nx → I) (yp : T → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (JA : C12JointFamilyOn D (fun z : I => fun t x => p t x z.val))
    (JB : ∀ i j, C12JointFamilyOn D (fun z : I => fun t x =>
      mhat z.val * (F t x z.val - B i j)))
    (JC : C12JointFamilyOn D (fun z : I => fun t x =>
      -(mhat x)⁻¹ * deriv (fun r => p t r z.val) x))
    (JD : C12JointFamilyOn D (fun z : I => fun t x => phat t x z.val))
    (hA : ∀ (z : I) t x, (t,x) ∈ D →
      (JA.jets z).time t x = a x * (JA.jets z).hessian t x 1 1 + b x * (JA.jets z).space t x 1)
    (hB : ∀ i j (z : I) t x, (t,x) ∈ D →
      ((JB i j).jets z).time t x =
        a x * ((JB i j).jets z).hessian t x 1 1 + b x * ((JB i j).jets z).space t x 1)
    (hC : ∀ (z : I) t x, (t,x) ∈ D →
      (JC.jets z).time t x = a x * (JC.jets z).hessian t x 1 1 + bdual x * (JC.jets z).space t x 1)
    (hDual : ∀ (z : I) t x, (t,x) ∈ D →
      (JD.jets z).time t x = a x * (JD.jets z).hessian t x 1 1 + bdual x * (JD.jets z).space t x 1) :
    let X (z : T) (j : Fin nx) := (xp z j).val
    let Y (z : T) (j : Fin ny) := (yp z j).val
    ∃ K : ∀ i j, C12JointFamilyOn D
        (fun z t x => diffusionBlockRows B p F phat mhat (X z) (Y z) i t x j),
      ∀ z i j t x, (t,x) ∈ D →
        ((K i j).jets z).time t x =
          a x * ((K i j).jets z).hessian t x 1 1 +
          diffusionBlockRowCoefficient b bdual i x * ((K i j).jets z).space t x 1 := by
  let X (z : T) (j : Fin nx) := (xp z j).val
  let Y (z : T) (j : Fin ny) := (yp z j).val
  let K (i j : Fin nx ⊕ Fin ny) : C12JointFamilyOn D
      (fun z t x => diffusionBlockRows B p F phat mhat (X z) (Y z) i t x j) :=
    match i,j with
    | .inl _, .inl j => JA.comp_terminal (fun z => xp z j) (hxp j)
    | .inl i, .inr j => (JB i j).comp_terminal (fun z => yp z j) (hyp j)
    | .inr _, .inl j => JC.comp_terminal (fun z => xp z j) (hxp j)
    | .inr _, .inr j => JD.comp_terminal (fun z => yp z j) (hyp j)
  refine ⟨K, ?_⟩
  intro z i j t x hx
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hA (xp z j) t x hx
    | inr j => exact hB i j (yp z j) t x hx
  | inr i =>
    cases j with
    | inl j => exact hC (xp z j) t x hx
    | inr j => exact hDual (yp z j) t x hx

end InterlacingDiffusions.Analysis.C12IntegratedBlock
