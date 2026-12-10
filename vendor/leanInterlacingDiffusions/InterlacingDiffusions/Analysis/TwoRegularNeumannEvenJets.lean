module

public import InterlacingDiffusions.Analysis.RegularNeumannEvenJets
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! A reflected extension across both physical walls for Proposition 5.6.
The input consists of genuine closed-interval backward jets. -/

@[expose] public section
noncomputable section

open Set Filter Function
open scoped Topology

namespace InterlacingDiffusions.Analysis

namespace C12JetsOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set (ℝ × E)} {F : ℝ → E → ℝ}

/-- The genuine separate derivatives from two open sets agree on their
overlap and give the jets on their union. -/
def union (J : C12JetsOn U F) (K : C12JetsOn V F) (hU : IsOpen U) (hV : IsOpen V) :
    C12JetsOn (U ∪ V) F := by
  let Ft (t : ℝ) (x : E) := deriv (fun s => F s x) t
  let Fx (t : ℝ) (x : E) := fderiv ℝ (F t) x
  let Fxx (t : ℝ) (x : E) := fderiv ℝ (Fx t) x
  have time_eq {D : Set (ℝ × E)} (L : C12JetsOn D F) :
      EqOn (uncurry Ft) (uncurry L.time) D :=
    fun _ hx => (L.time_eq_deriv hx).symm
  have space_eq {D : Set (ℝ × E)} (L : C12JetsOn D F) :
      EqOn (uncurry Fx) (uncurry L.space) D :=
    fun _ hx => (L.space_eq_fderiv hx).symm
  have hessian_eq {D : Set (ℝ × E)} (L : C12JetsOn D F) (hD : IsOpen D) :
      EqOn (uncurry Fxx) (uncurry L.hessian) D :=
    fun _ hx => (L.hessian_eq_fderiv hD hx).symm
  refine {
    time := Ft
    space := Fx
    hessian := Fxx
    continuous_value := J.continuous_value.union_of_isOpen K.continuous_value hU hV
    continuous_time := (J.continuous_time.congr (time_eq J)).union_of_isOpen
      (K.continuous_time.congr (time_eq K)) hU hV
    continuous_space := (J.continuous_space.congr (space_eq J)).union_of_isOpen
      (K.continuous_space.congr (space_eq K)) hU hV
    continuous_hessian := (J.continuous_hessian.congr (hessian_eq J hU)).union_of_isOpen
      (K.continuous_hessian.congr (hessian_eq K hV)) hU hV
    hasDerivAt_time := ?_
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · intro t x hx
    rcases hx with hx | hx
    · exact (J.hasDerivAt_time t x hx).congr_deriv (time_eq J hx).symm
    · exact (K.hasDerivAt_time t x hx).congr_deriv (time_eq K hx).symm
  · intro t x hx
    rcases hx with hx | hx
    · rw [show Fx t x = J.space t x from space_eq J hx]
      exact J.hasFDerivAt_space t x hx
    · rw [show Fx t x = K.space t x from space_eq K hx]
      exact K.hasFDerivAt_space t x hx
  · have localHessian {D : Set (ℝ × E)} (L : C12JetsOn D F) (hD : IsOpen D)
        {t x} (hx : (t,x) ∈ D) : HasFDerivAt (Fx t) (Fxx t x) x := by
      rw [show Fxx t x = L.hessian t x from hessian_eq L hD hx]
      apply (L.hasFDerivAt_hessian t x hx).congr_of_eventuallyEq
      have hNear : ∀ᶠ y in 𝓝 x, (t,y) ∈ D :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hD.mem_nhds hx)
      exact hNear.mono fun _ hy => space_eq L hy
    intro t x hx
    exact hx.elim (localHessian J hU) (localHessian K hV)

end C12JetsOn

/-- Extend a scalar row evenly outside both physical endpoints. On the
closed interval the value is the original row. -/
def twoWallNeumannEven (l u : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ≤ u then lowerNeumannEven l (F t) x else F t (2*u-x)

theorem twoWallNeumannEven_eq_of_mem {l u : ℝ} (F : ℝ → ℝ → ℝ) {t x : ℝ}
    (hx : x ∈ Icc l u) : twoWallNeumannEven l u F t x = F t x := by
  rw [twoWallNeumannEven,ite_eq_left hx.2,lowerNeumannEven_eq_of_le _ hx.1]

/-- The two Neumann conditions give an open neighbourhood of the entire
physical closed interval on which Itô's formula can use the extended
row. No mixed time-space derivatives are required. -/
def twoWallNeumannEvenJets {A : Set ℝ} (hA : IsOpen A) {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (uncurry F) (A ×ˢ Icc l u))
    (hFt : ContinuousOn (uncurry Ft) (A ×ˢ Icc l u))
    (hFx : ContinuousOn (uncurry Fx) (A ×ˢ Icc l u))
    (hFxx : ContinuousOn (uncurry Fxx) (A ×ˢ Icc l u))
    (ht : ∀ t∈A, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    (hLower : ∀ t∈A, Fx t l = 0) (hUpper : ∀ t∈A, Fx t u = 0) :
    C12JetsOn (A ×ˢ Ioo (2*l-u) (2*u-l)) (twoWallNeumannEven l u F) := by
  let JL := lowerNeumannEvenJets hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx hLower
  let JU := upperNeumannEvenJets hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx hUpper
  have hL : IsOpen (A ×ˢ Ioo (2*l-u) u) := hA.prod isOpen_Ioo
  have hU : IsOpen (A ×ˢ Ioo l (2*u-l)) := hA.prod isOpen_Ioo
  have hLocL : EqOn (uncurry (fun t => lowerNeumannEven l (F t)))
      (uncurry (twoWallNeumannEven l u F)) (A ×ˢ Ioo (2*l-u) u) := by
    intro z hz
    exact (ite_eq_left hz.2.2.le).symm
  have hLocU : EqOn (uncurry (fun t x => F t (-(lowerNeumannArgument (-u) (-x)))))
      (uncurry (twoWallNeumannEven l u F)) (A ×ˢ Ioo l (2*u-l)) := by
    rintro ⟨t,x⟩ hz
    change F t (-(lowerNeumannArgument (-u) (-x))) = twoWallNeumannEven l u F t x
    rcases le_or_gt x u with hx' | hx'
    · rw [upperNeumannEven_eq_of_le (F t) hx',twoWallNeumannEven_eq_of_mem F ⟨hz.2.1.le,hx'⟩]
    · rw [twoWallNeumannEven,ite_eq_right (not_le.mpr hx'),
        lowerNeumannArgument_of_ge (neg_le_neg hx'.le)]
      congr 1
      ring
  refine ((JL.congr hL hLocL).union (JU.congr hU hLocU) hL hU).mono ?_
  intro z hz
  rcases lt_or_ge z.2 u with hp | hp
  · exact Or.inl ⟨hz.1,hz.2.1,hp⟩
  · exact Or.inr ⟨hz.1,hlu.trans_le hp,hz.2.2⟩

/-- The extension's first derivative agrees with the original one-sided
jet throughout the physical interval, in particular at both regulators. -/
theorem twoWallNeumannEvenJet_space_of_mem {A : Set ℝ} {l u : ℝ} (hlu : l < u)
    {F Fx : ℝ → ℝ → ℝ}
    (J : C12JetsOn (A ×ˢ Ioo (2*l-u) (2*u-l)) (twoWallNeumannEven l u F))
    (hFx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    {t x : ℝ} (ht : t ∈ A) (hx : x ∈ Icc l u) : J.space t x 1 = Fx t x := by
  have hm : (t,x) ∈ A ×ˢ Ioo (2*l-u) (2*u-l) :=
    ⟨ht,by constructor <;> linarith [hx.1,hx.2]⟩
  have hE : HasDerivWithinAt (twoWallNeumannEven l u F t) (J.space t x 1) (Icc l u) x :=
    (J.scalar_hasDerivAt_space hm).hasDerivWithinAt
  have h := hE.congr_of_mem (fun _ hy => (twoWallNeumannEven_eq_of_mem F hy).symm) hx
  have hUnique := uniqueDiffOn_Icc hlu x hx
  exact (h.derivWithin hUnique).symm.trans ((hFx t ht x hx).derivWithin hUnique)

end InterlacingDiffusions.Analysis
