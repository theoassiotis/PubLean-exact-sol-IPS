module

public import InterlacingDiffusions.Analysis.EdgeBackwardDeterminant
public import InterlacingDiffusions.Analysis.C12IntegralOn
public import InterlacingDiffusions.Analysis.C12IntegratedBlockContinuity
import Mathlib.Tactic

/-! Joint continuity of the source jets when the terminal configuration is
a parameter. This lets the usual compact integral retain all source jets. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set Function
open scoped BigOperators

namespace InterlacingDiffusions.Analysis

/-- An ordinary local C¹,² jet for each parameter, jointly continuous in
the parameter and the time/source variables. No terminal derivative is
required by this structure. -/
structure ParametricC12JetsOn {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] (D : Set (ℝ × E)) (f : A → ℝ → E → ℝ) where
  jets : ∀ y, C12JetsOn D (f y)
  continuous_value : ContinuousOn (fun q : (ℝ × E) × A => f q.2 q.1.1 q.1.2) (D ×ˢ univ)
  continuous_time : ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).time q.1.1 q.1.2) (D ×ˢ univ)
  continuous_space : ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).space q.1.1 q.1.2) (D ×ˢ univ)
  continuous_hessian :
    ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).hessian q.1.1 q.1.2) (D ×ˢ univ)

namespace ParametricC12JetsOn

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
  {D : Set (ℝ × E)} {f g : A → ℝ → E → ℝ}

/-- Read the same parametric jets through the shared joint-family API. -/
def toJointFamily (J : ParametricC12JetsOn D f) : C12JointFamilyOn D f :=
  ⟨J.jets,J.continuous_value,J.continuous_time,J.continuous_space,J.continuous_hessian⟩

/-- Expose shared joint-family jets with the separate parametric projections. -/
def ofJointFamily (J : C12JointFamilyOn D f) : ParametricC12JetsOn D f :=
  ⟨J.jets,J.value,J.time,J.space,J.hessian⟩

/-- The constant family has constant jets in every parameter. -/
def constant (c : ℝ) : ParametricC12JetsOn D (fun (_ : A) _ _ => c) :=
  ofJointFamily (C12JointFamilyOn.constant D c)

/-- Multiplication follows the actual local jet product rule pointwise. -/
def mul (J : ParametricC12JetsOn D f) (L : ParametricC12JetsOn D g) :
    ParametricC12JetsOn D (fun y t x => f y t x * g y t x) :=
  ofJointFamily (J.toJointFamily.mul L.toJointFamily)

/-- A finite sum of jointly continuous jet families. -/
def sum {ι : Type*} (s : Finset ι) (u : ι → A → ℝ → E → ℝ)
    (J : ∀ i, ParametricC12JetsOn D (u i)) :
    ParametricC12JetsOn D (fun y t x => ∑ i ∈ s, u i y t x) :=
  ofJointFamily (C12JointFamilyOn.sum s u fun i => (J i).toJointFamily)

/-- A finite product of jointly continuous jet families. -/
def prod {ι : Type*} (s : Finset ι) (u : ι → A → ℝ → E → ℝ)
    (J : ∀ i, ParametricC12JetsOn D (u i)) :
    ParametricC12JetsOn D (fun y t x => ∏ i ∈ s, u i y t x) :=
  ofJointFamily (C12JointFamilyOn.prod s u fun i => (J i).toJointFamily)

end ParametricC12JetsOn
end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

open Analysis

/-- The positive-time, interior-source domain is open even at a reflecting
face, because no adjacent-order constraint is imposed here. -/
theorem isOpen_edgeBackwardDomain {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (edgeBackwardDomain (n := n) I) := by
  apply isOpen_Ioi.prod
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => hI.preimage (continuous_apply i)

/-- An entry jet on the full source configuration depends on just its row's
source coordinate and its column's terminal coordinate. -/
def edgeBackwardParametricEntry {n : ℕ} {I : Set ℝ} {Y : Type*} [TopologicalSpace Y]
    {S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ} (y : Y → Fin n → I) (hy : Continuous y)
    (J : ∀ i j : Fin n, ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
      (fun (z : I) t r => S i ((i.val : ℤ) - j.val) t r z.val)) (i j : Fin n) :
    ParametricC12JetsOn (edgeBackwardDomain I)
      (fun z t x => S i ((i.val : ℤ) - j.val) t (x i) (y z j).val) := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let e (q : (ℝ × (Fin n → ℝ)) × Y) : (ℝ × ℝ) × I := ((q.1.1,L q.1.2),y q.2 j)
  have he : Continuous e :=
    (continuous_fst.fst.prodMk (L.continuous.comp continuous_fst.snd)).prodMk
      (((continuous_apply j).comp hy).comp continuous_snd)
  have hSub (q : (ℝ × (Fin n → ℝ)) × Y) (hq : q ∈ edgeBackwardDomain I ×ˢ univ) :
      e q ∈ (Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I) :=
    ⟨⟨hq.1.1,hq.1.2 i⟩,mem_univ _⟩
  refine ⟨fun z => (((J i j).jets (y z j)).comp_space_linear L).mono
    (fun _ h => ⟨h.1,h.2 i⟩), ?_, ?_, ?_, ?_⟩
  · exact (J i j).continuous_value.comp he.continuousOn hSub
  · exact (J i j).continuous_time.comp he.continuousOn hSub
  · exact ((J i j).continuous_space.comp he.continuousOn hSub).clm_comp continuousOn_const
  · exact continuousOn_const.clm_comp
      (((J i j).continuous_hessian.comp he.continuousOn hSub).clm_comp continuousOn_const)

/-- A terminal configuration may vary in any topological parameter space.
Joint scalar jets then give joint jets for the literal rank determinant. -/
def edgeBackwardParametricJets {n : ℕ} {I : Set ℝ} {Y : Type*} [TopologicalSpace Y]
    (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ) (y : Y → Fin n → I) (hy : Continuous y)
    (J : ∀ i j : Fin n, ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
      (fun (z : I) t r => S i ((i.val : ℤ) - j.val) t r z.val)) :
    ParametricC12JetsOn (edgeBackwardDomain I)
      (fun z t x => edgeDeterminant S t x (fun j => (y z j).val)) := by
  let entry (i j : Fin n) (z : Y) (t : ℝ) (x : Fin n → ℝ) :=
    S i ((i.val : ℤ) - j.val) t (x i) (y z j).val
  have hDet : (fun z t x => edgeDeterminant S t x (fun j => (y z j).val)) =
      (fun (z : Y) (t : ℝ) (x : Fin n → ℝ) => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, entry (σ i) i z t x) := by
    funext z t x
    exact Matrix.det_apply' _
  rw [hDet]
  exact Analysis.ParametricC12JetsOn.sum Finset.univ _ fun σ =>
    Analysis.ParametricC12JetsOn.mul (Analysis.ParametricC12JetsOn.constant ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (Analysis.ParametricC12JetsOn.prod Finset.univ _ (fun i => edgeBackwardParametricEntry y hy J (σ i) i))

/-- Each terminal member of the joint jet family solves the ordinary row
backward equation. The determinants are the very same as in the pointwise
assembly, so uniqueness of genuine jets supplies the equality. -/
theorem edgeBackwardParametricJets_generator
    {n : ℕ} {I : Set ℝ} (hI : IsOpen I) {Y : Type*} [TopologicalSpace Y]
    (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ) (y : Y → Fin n → I) (hy : Continuous y)
    (J : ∀ i j : Fin n, ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
      (fun (z : I) t r => S i ((i.val : ℤ) - j.val) t r z.val))
    (a b : Fin n → ℝ → ℝ)
    (hPDE : ∀ i j z t r, (t,r) ∈ Ioi (0 : ℝ) ×ˢ I →
      ((J i j).jets z).time t r = a i r * ((J i j).jets z).hessian t r 1 1 +
        b i r * ((J i j).jets z).space t r 1)
    (z : Y) {t : ℝ} {x : Fin n → ℝ} (hx : (t,x) ∈ edgeBackwardDomain I) :
    let V := (edgeBackwardParametricJets S y hy J).jets z
    V.time t x = ∑ i, (a i (x i) * V.secondPartial i i t x + b i (x i) * V.partial i t x) := by
  let V := (edgeBackwardParametricJets S y hy J).jets z
  obtain ⟨W,hW⟩ := exists_edgeDeterminant_backward_jets hI S (fun j => (y z j).val) a b
    (fun i j => ⟨(J i j).jets (y z j), fun t ht r hr => hPDE i j (y z j) t r ⟨ht,hr⟩⟩)
  have heqT := (V.time_eq_deriv hx).trans (W.time_eq_deriv hx).symm
  have heqX := (V.space_eq_fderiv hx).trans (W.space_eq_fderiv hx).symm
  have hOpen := isOpen_edgeBackwardDomain (n := n) hI
  have heqXX := (V.hessian_eq_fderiv hOpen hx).trans (W.hessian_eq_fderiv hOpen hx).symm
  change V.time t x = ∑ i, (a i (x i) * V.secondPartial i i t x + b i (x i) * V.partial i t x)
  simpa only [C12JetsOn.secondPartial, C12JetsOn.«partial», heqT, heqX, heqXX] using hW t hx.1 x hx.2

end InterlacingDiffusions
