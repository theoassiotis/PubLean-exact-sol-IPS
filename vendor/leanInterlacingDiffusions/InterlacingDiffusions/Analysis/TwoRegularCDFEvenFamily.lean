module

public import InterlacingDiffusions.Analysis.TwoRegularNeumannEvenJets
public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure

/-! The genuine one-wall extensions give a joint terminal-parameter family
on an open neighbourhood of the entire physical closed interval. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Function Set Filter
open scoped Topology

namespace InterlacingDiffusions.Analysis

namespace C12JointFamilyOn

variable {A : Type*} [TopologicalSpace A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set (ℝ × E)} {F : A → ℝ → E → ℝ}

/-- Genuine joint families on open source sets glue on the union. -/
def union (J : C12JointFamilyOn U F) (K : C12JointFamilyOn V F)
    (hU : IsOpen U) (hV : IsOpen V) : C12JointFamilyOn (U ∪ V) F := by
  let L (z : A) := (J.jets z).union (K.jets z) hU hV
  have hOpenU : IsOpen (U ×ˢ (univ : Set A)) := hU.prod isOpen_univ
  have hOpenV : IsOpen (V ×ˢ (univ : Set A)) := hV.prod isOpen_univ
  have hTime {D : Set (ℝ × E)} (D₀ : C12JointFamilyOn D F) (h : D ⊆ U ∪ V) :
      EqOn (fun q : (ℝ × E) × A => (D₀.jets q.2).time q.1.1 q.1.2)
        (fun q => (L q.2).time q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    exact ((D₀.jets q.2).time_eq_deriv hq.1).trans ((L q.2).time_eq_deriv (h hq.1)).symm
  have hSpace {D : Set (ℝ × E)} (D₀ : C12JointFamilyOn D F) (h : D ⊆ U ∪ V) :
      EqOn (fun q : (ℝ × E) × A => (D₀.jets q.2).space q.1.1 q.1.2)
        (fun q => (L q.2).space q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    exact ((D₀.jets q.2).space_eq_fderiv hq.1).trans ((L q.2).space_eq_fderiv (h hq.1)).symm
  have hHessian {D : Set (ℝ × E)} (D₀ : C12JointFamilyOn D F) (hD : IsOpen D) (h : D ⊆ U ∪ V) :
      EqOn (fun q : (ℝ × E) × A => (D₀.jets q.2).hessian q.1.1 q.1.2)
        (fun q => (L q.2).hessian q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    exact ((D₀.jets q.2).hessian_eq_fderiv hD hq.1).trans
      ((L q.2).hessian_eq_fderiv (hU.union hV) (h hq.1)).symm
  refine ⟨L,?_,?_,?_,?_⟩ <;> rw [union_prod]
  · exact J.value.union_of_isOpen K.value hOpenU hOpenV
  · exact (J.time.congr (hTime J subset_union_left).symm).union_of_isOpen
      (K.time.congr (hTime K subset_union_right).symm) hOpenU hOpenV
  · exact (J.space.congr (hSpace J subset_union_left).symm).union_of_isOpen
      (K.space.congr (hSpace K subset_union_right).symm) hOpenU hOpenV
  · exact (J.hessian.congr (hHessian J hU subset_union_left).symm).union_of_isOpen
      (K.hessian.congr (hHessian K hV subset_union_right).symm) hOpenU hOpenV

end C12JointFamilyOn

/-- A common even extension through two reflecting walls, with joint
continuity in a terminal parameter. The source jets are the actual
one-sided closed-interval jets at both physical endpoints. -/
def twoWallNeumannEvenJointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} (hT : IsOpen T) {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x)
    (hLower : ∀ z t, t ∈ T → Fx z t l = 0) (hUpper : ∀ z t, t ∈ T → Fx z t u = 0) :
    C12JointFamilyOn (T ×ˢ Ioo (2*l-u) (2*u-l)) (fun z => twoWallNeumannEven l u (F z)) := by
  let JL := lowerNeumannEvenJointFamily hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx hLower
  let JU := upperNeumannEvenJointFamily hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx hUpper
  have hL : IsOpen (T ×ˢ Ioo (2*l-u) u) := hT.prod isOpen_Ioo
  have hU : IsOpen (T ×ˢ Ioo l (2*u-l)) := hT.prod isOpen_Ioo
  have hLocL (z : A) : EqOn (uncurry (fun t => lowerNeumannEven l (F z t)))
      (uncurry (twoWallNeumannEven l u (F z))) (T ×ˢ Ioo (2*l-u) u) := by
    intro p hp
    exact (ite_eq_left hp.2.2.le).symm
  have hLocU (z : A) : EqOn (uncurry (fun t x => F z t (-(lowerNeumannArgument (-u) (-x)))))
      (uncurry (twoWallNeumannEven l u (F z))) (T ×ˢ Ioo l (2*u-l)) := by
    rintro ⟨t,x⟩ hp
    change F z t (-(lowerNeumannArgument (-u) (-x))) = twoWallNeumannEven l u (F z) t x
    rcases le_or_gt x u with hx' | hx'
    · rw [upperNeumannEven_eq_of_le (F z t) hx',twoWallNeumannEven_eq_of_mem (F z) ⟨hp.2.1.le,hx'⟩]
    · rw [twoWallNeumannEven,ite_eq_right (not_le.mpr hx'),
        lowerNeumannArgument_of_ge (neg_le_neg hx'.le)]
      congr 1
      ring
  refine ((JL.congr hL hLocL).union (JU.congr hU hLocU) hL hU).mono ?_
  intro p hp
  rcases lt_or_ge p.2 u with h | h
  · exact Or.inl ⟨hp.1,hp.2.1,h⟩
  · exact Or.inr ⟨hp.1,hlu.trans_le h,hp.2.2⟩

/-- All three genuine derivatives of the even extension agree with the
corresponding closed-interval physical jets. -/
theorem twoWallNeumannEvenJet_readout_of_mem {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    {F Ft Fx Fxx : ℝ → ℝ → ℝ}
    (J : C12JetsOn (T ×ˢ Ioo (2*l-u) (2*u-l)) (twoWallNeumannEven l u F))
    (ht : ∀ t∈T, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    {t x : ℝ} (htT : t ∈ T) (hxJ : x ∈ Icc l u) :
    J.time t x = Ft t x ∧ J.space t x 1 = Fx t x ∧ J.hessian t x 1 1 = Fxx t x := by
  have hm : (t,x) ∈ T ×ˢ Ioo (2*l-u) (2*u-l) :=
    ⟨htT,by constructor <;> linarith [hxJ.1,hxJ.2]⟩
  have hTime : HasDerivAt (fun s => F s x) (J.time t x) t := by
    apply (J.hasDerivAt_time t x hm).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => (twoWallNeumannEven_eq_of_mem F hxJ).symm
  have hSpace {y : ℝ} (hy : y ∈ Icc l u) : J.space t y 1 = Fx t y :=
    twoWallNeumannEvenJet_space_of_mem hlu J hx htT hy
  have hHess := (J.hasFDerivAt_hessian t x hm).hasDerivAt.clm_apply
    (hasDerivAt_const x (1 : ℝ))
  have hd : HasDerivAt (fun r => J.space t r 1) (J.hessian t x 1 1) x := by
    simpa only [map_zero,add_zero] using hHess
  have hd' : HasDerivWithinAt (Fx t) (J.hessian t x 1 1) (Icc l u) x :=
    hd.hasDerivWithinAt.congr (fun _ hy => (hSpace hy).symm) (hSpace hxJ).symm
  have hUnique := uniqueDiffOn_Icc hlu x hxJ
  exact ⟨hTime.unique (ht t htT x hxJ),hSpace hxJ,
    (hd'.derivWithin hUnique).symm.trans ((hxx t htT x hxJ).derivWithin hUnique)⟩

end InterlacingDiffusions.Analysis
