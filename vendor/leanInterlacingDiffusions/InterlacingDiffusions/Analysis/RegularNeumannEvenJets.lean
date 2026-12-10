module

public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-! A local reflected extension of the scalar backward jets at a finite
regular reflecting endpoint, for the optional-stopping test in Proposition
5.6 of arXiv:1607.07182v3. The one-sided scalar density jets are inputs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology

namespace InterlacingDiffusions.Analysis

/-- Reflect a spatial argument into the right half-line. -/
def lowerNeumannArgument (l x : ℝ) : ℝ := max x (2*l-x)

/-- Even extension of a function across the left endpoint. -/
def lowerNeumannEven (l : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (lowerNeumannArgument l x)

/-- Odd extension of the first spatial derivative. -/
def lowerNeumannOdd (l : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if l ≤ x then g x else -(g (2*l-x))

theorem lowerNeumannArgument_of_le {l x : ℝ} (h : l ≤ x) :
    lowerNeumannArgument l x = x :=
  max_eq_left (by linarith)

theorem lowerNeumannArgument_of_ge {l x : ℝ} (h : x ≤ l) :
    lowerNeumannArgument l x = 2*l-x :=
  max_eq_right (by linarith)

theorem lowerNeumannArgument_continuous (l : ℝ) : Continuous (lowerNeumannArgument l) :=
  continuous_id.max (continuous_const.sub continuous_id)

theorem lowerNeumannOdd_of_le {l x : ℝ} (g : ℝ → ℝ) (h : l ≤ x) :
    lowerNeumannOdd l g x = g x := ite_eq_left h

theorem lowerNeumannOdd_of_ge {l x : ℝ} (g : ℝ → ℝ) (h₀ : g l = 0) (h : x ≤ l) :
    lowerNeumannOdd l g x = -(g (2*l-x)) := by
  rcases h.lt_or_eq with hlt | he
  · exact ite_eq_right hlt.not_ge
  · subst x
    have he : 2*l-l = l := by ring
    simp only [lowerNeumannOdd,le_refl,ite_true,he,h₀,neg_zero]

theorem lowerNeumannEven_eq_of_le {l x : ℝ} (f : ℝ → ℝ) (hx : l ≤ x) :
    lowerNeumannEven l f x = f x := congrArg f (lowerNeumannArgument_of_le hx)

theorem upperNeumannEven_eq_of_le {u x : ℝ} (f : ℝ → ℝ) (hx : x ≤ u) :
    f (-(lowerNeumannArgument (-u) (-x))) = f x := by
  rw [lowerNeumannArgument_of_le (neg_le_neg hx),neg_neg]

/-- The one-sided Neumann jets admit their literal even and odd
extensions on an open neighbourhood of the physical wall. -/
theorem lowerNeumannEven_hasDerivAt {l u : ℝ} (hlu : l < u) (f g q : ℝ → ℝ)
    (hfg : ∀ x ∈ Icc l u, HasDerivWithinAt f (g x) (Icc l u) x)
    (hgq : ∀ x ∈ Icc l u, HasDerivWithinAt g (q x) (Icc l u) x)
    (h₀ : g l = 0) {x : ℝ} (hx : x ∈ Ioo (2*l-u) u) :
    HasDerivAt (lowerNeumannEven l f) (lowerNeumannOdd l g x) x ∧
    HasDerivAt (lowerNeumannOdd l g) (lowerNeumannEven l q x) x := by
  rcases lt_trichotomy x l with h | hEq | h
  · have hmem : 2*l-x ∈ Ioo l u := ⟨by linarith,by linarith [hx.1]⟩
    have hh : HasDerivAt (fun r : ℝ => 2*l-r) (-1) x :=
      (hasDerivAt_id x).const_sub _
    have hd := ((hfg _ ⟨hmem.1.le,hmem.2.le⟩).hasDerivAt
      (Icc_mem_nhds hmem.1 hmem.2)).comp x hh
    have he := (((hgq _ ⟨hmem.1.le,hmem.2.le⟩).hasDerivAt
      (Icc_mem_nhds hmem.1 hmem.2)).comp x hh).neg
    have hF : (fun r => f (2*l-r)) =ᶠ[𝓝 x] lowerNeumannEven l f := by
      filter_upwards [Iio_mem_nhds h] with r hr
      exact (congrArg f (lowerNeumannArgument_of_ge (le_of_lt hr))).symm
    have hG : (fun r => -(g (2*l-r))) =ᶠ[𝓝 x] lowerNeumannOdd l g := by
      filter_upwards [Iio_mem_nhds h] with r hr
      exact (lowerNeumannOdd_of_ge g h₀ (le_of_lt hr)).symm
    rw [lowerNeumannOdd_of_ge g h₀ h.le]
    change HasDerivAt (lowerNeumannEven l f) (-(g (2*l-x))) x ∧
      HasDerivAt (lowerNeumannOdd l g) (q (lowerNeumannArgument l x)) x
    rw [lowerNeumannArgument_of_ge h.le]
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,mul_neg,mul_one] using hd.congr_of_eventuallyEq hF.symm
    · simpa only [Function.comp_def,mul_neg,mul_one,neg_neg] using he.congr_of_eventuallyEq hG.symm
  · subst x
    let left := Icc (2*l-u) l
    have hl : l ∈ Icc l u := ⟨le_rfl,hlu.le⟩
    have hll : l ∈ left := ⟨by change 2*l-u ≤ l; linarith,le_rfl⟩
    have hMap : MapsTo (fun r : ℝ => 2*l-r) left (Icc l u) := fun r hr => by
      change 2*l-u ≤ r ∧ r ≤ l at hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    have hFlip : 2*l-l = l := by ring
    have hh : HasDerivWithinAt (fun r : ℝ => 2*l-r) (-1) left l :=
      ((hasDerivAt_id l).const_sub (2*l)).hasDerivWithinAt
    have hR1 : HasDerivWithinAt (lowerNeumannEven l f) 0 (Icc l u) l := by
      have hF : HasDerivWithinAt (lowerNeumannEven l f) (g l) (Icc l u) l :=
        (hfg l hl).congr_of_mem (fun r hr => congrArg f (lowerNeumannArgument_of_le hr.1)) hl
      exact hF.congr_deriv h₀
    have hL1 : HasDerivWithinAt (lowerNeumannEven l f) 0 left l := by
      have hF := (hfg _ (hMap hll)).comp l hh hMap
      have he : HasDerivWithinAt (fun r => f (2*l-r)) 0 left l := by
        simpa only [hFlip,h₀,zero_mul,Function.comp_def] using hF
      exact he.congr_of_mem (fun r hr => congrArg f (lowerNeumannArgument_of_ge hr.2)) hll
    have hR2 : HasDerivWithinAt (lowerNeumannOdd l g) (q l) (Icc l u) l :=
      (hgq l hl).congr_of_mem (fun r hr => lowerNeumannOdd_of_le g hr.1) hl
    have hL2 : HasDerivWithinAt (lowerNeumannOdd l g) (q l) left l := by
      have hG : HasDerivWithinAt (fun r => g (2*l-r)) (-(q l)) left l := by
        have h := (hgq _ (hMap hll)).comp l hh hMap
        simpa only [Function.comp_def,hFlip,mul_neg,mul_one] using h
      have he : HasDerivWithinAt (fun r => -(g (2*l-r))) (q l) left l := by
        simpa only [zero_sub,neg_neg] using (hG.const_sub 0)
      exact he.congr_of_mem (fun r hr => lowerNeumannOdd_of_ge g h₀ hr.2) hll
    have hU : left ∪ Icc l u ∈ 𝓝 l := by
      apply mem_of_superset (Icc_mem_nhds (show 2*l-u < l by linarith) hlu)
      intro r hr
      by_cases hy : r ≤ l
      · exact Or.inl ⟨hr.1,hy⟩
      · exact Or.inr ⟨le_of_not_ge hy,hr.2⟩
    rw [lowerNeumannOdd_of_le g le_rfl,h₀,lowerNeumannEven,lowerNeumannArgument_of_le le_rfl]
    exact ⟨(hL1.union hR1).hasDerivAt hU,(hL2.union hR2).hasDerivAt hU⟩
  · have hx' : x ∈ Icc l u := ⟨h.le,hx.2.le⟩
    have hd := (hfg x hx').hasDerivAt (Icc_mem_nhds h hx.2)
    have he := (hgq x hx').hasDerivAt (Icc_mem_nhds h hx.2)
    have hF : f =ᶠ[𝓝 x] lowerNeumannEven l f := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact (congrArg f (lowerNeumannArgument_of_le (le_of_lt hr))).symm
    have hG : g =ᶠ[𝓝 x] lowerNeumannOdd l g := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact (lowerNeumannOdd_of_le g (le_of_lt hr)).symm
    rw [lowerNeumannOdd_of_le g h.le,lowerNeumannEven,lowerNeumannArgument_of_le h.le]
    exact ⟨hd.congr_of_eventuallyEq hF.symm,he.congr_of_eventuallyEq hG.symm⟩

/-- Jointly continuous time and one-sided spatial jets yield the actual
local C(1,2) test used at a flat regular reflecting endpoint. -/
def lowerNeumannEvenJets {A : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (uncurry F) (A ×ˢ Icc l u))
    (hFt : ContinuousOn (uncurry Ft) (A ×ˢ Icc l u))
    (hFx : ContinuousOn (uncurry Fx) (A ×ˢ Icc l u))
    (hFxx : ContinuousOn (uncurry Fxx) (A ×ˢ Icc l u))
    (ht : ∀ t∈A, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    (hWall : ∀ t∈A, Fx t l = 0) :
    C12JetsOn (A ×ˢ Ioo (2*l-u) u) (fun t => lowerNeumannEven l (F t)) := by
  let fold (z : ℝ × ℝ) := (z.1,lowerNeumannArgument l z.2)
  let D := A ×ˢ Ioo (2*l-u) u
  have hC : Continuous fold := continuous_fst.prodMk ((lowerNeumannArgument_continuous l).comp continuous_snd)
  have hS : MapsTo fold D (A ×ˢ Icc l u) := by
    intro z hz
    refine ⟨hz.1,?_⟩
    change lowerNeumannArgument l z.2 ∈ Icc l u
    by_cases he : l ≤ z.2
    · rw [lowerNeumannArgument_of_le he]
      exact ⟨he,hz.2.2.le⟩
    · rw [lowerNeumannArgument_of_ge (le_of_not_ge he)]
      exact ⟨by linarith,by linarith [hz.2.1]⟩
  have hOdd : ContinuousOn (fun z : ℝ × ℝ => lowerNeumannOdd l (Fx z.1) z.2) D := by
    unfold lowerNeumannOdd
    apply ContinuousOn.if
    · intro z hz
      have hf := continuous_snd.frontier_preimage_subset (Ici l) hz.2
      have he : z.2 = l := by
        rw [frontier_Ici] at hf
        exact hf
      have hRefl : 2*l-l = l := by ring
      rw [he,hRefl,hWall z.1 hz.1.1,neg_zero]
    · apply hFx.mono
      intro z hz
      have hClosed : IsClosed {p : ℝ × ℝ | l ≤ p.2} := isClosed_le continuous_const continuous_snd
      have hLower : l ≤ z.2 := by
        have hm := hz.2
        rw [hClosed.closure_eq] at hm
        exact hm
      exact ⟨hz.1.1,hLower,hz.1.2.2.le⟩
    · apply ContinuousOn.neg
      apply hFx.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      intro z hz
      have hLeft : closure {p : ℝ × ℝ | ¬ l ≤ p.2} ⊆ {p | p.2 ≤ l} :=
        closure_minimal (fun _ h => (lt_of_not_ge h).le) (isClosed_le continuous_snd continuous_const)
      have hm : z.2 ≤ l := hLeft hz.2
      change z.1 ∈ A ∧ 2*l-z.2 ∈ Icc l u
      exact ⟨hz.1.1,by linarith,by linarith [hz.1.2.1]⟩
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  refine
    { time := fun t => lowerNeumannEven l (Ft t)
      space := fun t x => L (lowerNeumannOdd l (Fx t) x)
      hessian := fun t x => LL (L (lowerNeumannEven l (Fxx t) x))
      continuous_value := hF.comp hC.continuousOn hS
      continuous_time := hFt.comp hC.continuousOn hS
      continuous_space := L.continuous.comp_continuousOn hOdd
      continuous_hessian := LL.continuous.comp_continuousOn
        (L.continuous.comp_continuousOn (hFxx.comp hC.continuousOn hS))
      hasDerivAt_time := fun t x htX => ht t htX.1 _ (hS htX).2
      hasFDerivAt_space := ?_
      hasFDerivAt_hessian := ?_ }
  · intro t x htX
    exact (lowerNeumannEven_hasDerivAt hlu (F t) (Fx t) (Fxx t)
      (hx t htX.1) (hxx t htX.1) (hWall t htX.1) htX.2).1.hasFDerivAt
  · intro t x htX
    exact ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x
      (lowerNeumannEven_hasDerivAt hlu (F t) (Fx t) (Fxx t)
        (hx t htX.1) (hxx t htX.1) (hWall t htX.1) htX.2).2).hasFDerivAt

/-- Right endpoint version with the same literal derivatives, obtained by
the fixed coordinate reflection x ↦ -x. -/
def upperNeumannEvenJets {A : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (uncurry F) (A ×ˢ Icc l u))
    (hFt : ContinuousOn (uncurry Ft) (A ×ˢ Icc l u))
    (hFx : ContinuousOn (uncurry Fx) (A ×ˢ Icc l u))
    (hFxx : ContinuousOn (uncurry Fxx) (A ×ˢ Icc l u))
    (ht : ∀ t∈A, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈A, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    (hWall : ∀ t∈A, Fx t u = 0) :
    C12JetsOn (A ×ˢ Ioo l (2*u-l)) (fun t x => F t (-(lowerNeumannArgument (-u) (-x)))) := by
  let reflect (z : ℝ × ℝ) := (z.1,-z.2)
  have hr : Continuous reflect := continuous_fst.prodMk continuous_snd.neg
  have hmem : MapsTo (fun x : ℝ => -x) (Icc (-u) (-l)) (Icc l u) :=
    fun _ hz => ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hf : MapsTo reflect (A ×ˢ Icc (-u) (-l)) (A ×ˢ Icc l u) :=
    fun _ hz => ⟨hz.1,hmem hz.2⟩
  let Fe (t x : ℝ) := F t (-x)
  let Fte (t x : ℝ) := Ft t (-x)
  let Fxe (t x : ℝ) := -(Fx t (-x))
  let Fxxe (t x : ℝ) := Fxx t (-x)
  have hD (t : ℝ) (htA : t ∈ A) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fe t) (Fxe t x) (Icc (-u) (-l)) x := by
    have h := (hx t htA _ (hmem hxI)).comp x (hasDerivWithinAt_id x _).neg hmem
    simpa only [Fe,Fxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
  have hDD (t : ℝ) (htA : t ∈ A) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fxe t) (Fxxe t x) (Icc (-u) (-l)) x := by
    have he : HasDerivWithinAt (fun r => Fx t (-r)) (-(Fxxe t x)) (Icc (-u) (-l)) x := by
      have h := (hxx t htA _ (hmem hxI)).comp x (hasDerivWithinAt_id x _).neg hmem
      simpa only [Fxxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
    simpa only [Fxe,zero_sub,neg_neg] using he.const_sub 0
  let J := lowerNeumannEvenJets (neg_lt_neg hlu) Fe Fte Fxe Fxxe
    (hF.comp hr.continuousOn hf) (hFt.comp hr.continuousOn hf)
    (hFx.comp hr.continuousOn hf).neg (hFxx.comp hr.continuousOn hf)
    (fun t htA x hxI => ht t htA _ (hmem hxI)) hD hDD (by
      intro t htA
      simp only [Fxe,neg_neg,hWall t htA,neg_zero])
  let N : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  apply (J.comp_space_linear N).mono
  intro z hz
  change z.1 ∈ A ∧ 2*(-u)-(-l) < N z.2 ∧ N z.2 < -l
  have hn : N z.2 = -z.2 := rfl
  rw [hn]
  exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩

namespace C12RowDeterminant

/-- The spatial term against a fixed physical regulator vanishes when
each entry in the corresponding row has zero first jet at the wall. -/
theorem first_coordinate_eq_zero_of_neumann_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ℝ → ℝ → ι → ℝ) (D : ι → Set (ℝ × ℝ))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (t : ℝ) (x : ι → ℝ) (hx : (t,x) ∈ domain D) (i : ι)
    (hWall : ∀ j, (J i j).space t (x i) 1 = 0) :
    (jets K D J).space t x (Pi.single i 1) = 0 := by
  rw [first_coordinate K D J t x hx i]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  rw [Matrix.updateRow_self]
  exact ((J i j).scalar_hasDerivAt_space (hx i)).deriv.trans (hWall j)

end C12RowDeterminant

end InterlacingDiffusions.Analysis
