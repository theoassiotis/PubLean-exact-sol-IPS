module

public import InterlacingDiffusions.Analysis.RegularNeumannEvenJets
public import InterlacingDiffusions.Analysis.C12JointScalarJets
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic

/-! Generic closure of the second spatial jet at one regular wall from
continuous time and first jets and the actual interior generator equation.
No wall second derivative is assumed. Source: Proposition 5.6, equation (62),
of arXiv:1607.07182v3. Actual scalar time jets remain producer inputs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace InterlacingDiffusions.Analysis

/-- The original backward equation's forced second spatial jet. -/
def oneWallSecondJet {A : Type*} (a b : ℝ → ℝ)
    (Ft Fx : A → ℝ → ℝ → ℝ) (z : A) (t x : ℝ) : ℝ :=
  (Ft z t x - b x * Fx z t x) / a x

/-- A continuous first jet whose interior derivative obeys the original
backward equation has the forced second one-sided derivative at the selected
regular wall. The opposite endpoint of the compact segment is interior. -/
theorem oneWall_second_hasDerivWithinAt
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (Ft Fx : ℝ → ℝ) (hFt : ContinuousOn Ft (Icc l u)) (hFx : ContinuousOn Fx (Icc l u))
    (hDiff : DifferentiableOn ℝ Fx I)
    (hGen : ∀ x ∈ I, a x * deriv Fx x + b x * Fx x = Ft x) :
    ∀ x ∈ Icc l u, HasDerivWithinAt Fx ((Ft x - b x * Fx x) / a x) (Icc l u) x := by
  obtain ⟨ha,hb⟩ := D.continuousOn_compact R hdom
  have hapos := D.positive_on_compact R hdom
  let Q := fun x => (Ft x-b x*Fx x)/a x
  have hQc : ContinuousOn Q (Icc l u) :=
    (hFt.sub (hb.mul hFx)).div ha (fun x hx => (hapos x hx).ne')
  have hDer (x : ℝ) (hx : x ∈ I) : HasDerivAt Fx (Q x) x := by
    have hd := (hDiff x hx).differentiableAt (R.isOpen.mem_nhds hx)
    apply hd.hasDerivAt.congr_deriv
    apply (eq_div_iff (R.positive x hx).ne').mpr
    have hg := hGen x hx
    nlinarith
  have hIoo : Ioo l u ⊆ I := by
    intro x hx
    apply hdom
    refine ⟨Ioo_subset_Icc_self hx,?_⟩
    cases isLower
    · exact fun h => hx.2.ne (mem_singleton_iff.mp h)
    · exact fun h => hx.1.ne' (mem_singleton_iff.mp h)
  intro x hx
  by_cases hxe : x = if isLower then l else u
  · subst x
    cases isLower
    · change HasDerivWithinAt Fx (Q u) (Icc l u) u
      have hId : Tendsto id (𝓝[<] u) (𝓝[Icc l u] u) :=
        tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsLT hlu) Ioo_subset_Icc_self⟩
      have hLim : Tendsto (deriv Fx) (𝓝[<] u) (𝓝 (Q u)) := by
        apply ((hQc u ⟨hlu.le,le_rfl⟩).tendsto.comp hId).congr'
        filter_upwards [Ioo_mem_nhdsLT hlu] with y hy
        exact (hDer y (hIoo hy)).deriv.symm
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv (hDiff.mono hIoo)
        ((hFx u ⟨hlu.le,le_rfl⟩).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsLT hlu) hLim).mono Icc_subset_Iic_self
    · change HasDerivWithinAt Fx (Q l) (Icc l u) l
      have hId : Tendsto id (𝓝[>] l) (𝓝[Icc l u] l) :=
        tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsGT hlu) Ioo_subset_Icc_self⟩
      have hLim : Tendsto (deriv Fx) (𝓝[>] l) (𝓝 (Q l)) := by
        apply ((hQc l ⟨le_rfl,hlu.le⟩).tendsto.comp hId).congr'
        filter_upwards [Ioo_mem_nhdsGT hlu] with y hy
        exact (hDer y (hIoo hy)).deriv.symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv (hDiff.mono hIoo)
        ((hFx l ⟨le_rfl,hlu.le⟩).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsGT hlu) hLim).mono Icc_subset_Ici_self
  · exact (hDer x (hdom ⟨hx,fun h => hxe (mem_singleton_iff.mp h)⟩)).hasDerivWithinAt

/-- BC+ and joint time/first continuity give joint continuity of the forced
second jet on the physical closed segment, including its selected wall. -/
theorem oneWallSecondJet_joint_continuousOn
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {e l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l u \ {e} ⊆ I)
    (Ft Fx : A → ℝ → ℝ → ℝ)
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × A => oneWallSecondJet a b Ft Fx q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ) := by
  obtain ⟨ha,hb⟩ := D.continuousOn_compact R hdom
  have hac : ContinuousOn (fun q : (ℝ × ℝ) × A => a q.1.2) ((T ×ˢ Icc l u) ×ˢ univ) :=
    ha.comp continuous_fst.snd.continuousOn (fun _ h => h.1.2)
  have hbc : ContinuousOn (fun q : (ℝ × ℝ) × A => b q.1.2) ((T ×ˢ Icc l u) ×ˢ univ) :=
    hb.comp continuous_fst.snd.continuousOn (fun _ h => h.1.2)
  exact (hFt.sub (hbc.mul hFx)).div hac
    (fun q h => (D.positive_on_compact R hdom q.1.2 h.1.2).ne')


/-- Joint-terminal version of the checked even extension for already supplied
one-sided jets. The generator-based producer below constructs its second jet. -/
def lowerNeumannEvenJointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x)
    (hWall : ∀ z t, t ∈ T → Fx z t l = 0) :
    C12JointFamilyOn (T ×ˢ Ioo (2*l-u) u) (fun z t => lowerNeumannEven l (F z t)) := by
  have hs (z : A) (G : A → ℝ → ℝ → ℝ)
      (hG : ContinuousOn (fun q : (ℝ × ℝ) × A => G q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ)) :
      ContinuousOn (uncurry (G z)) (T ×ˢ Icc l u) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  let J (z : A) := lowerNeumannEvenJets hlu (F z) (Ft z) (Fx z) (Fxx z)
    (hs z F hF) (hs z Ft hFt) (hs z Fx hFx) (hs z Fxx hFxx)
    (ht z) (hx z) (hxx z) (hWall z)
  let fold (q : (ℝ × ℝ) × A) : (ℝ × ℝ) × A :=
    ((q.1.1,lowerNeumannArgument l q.1.2),q.2)
  have hFold : Continuous fold :=
    (continuous_fst.fst.prodMk ((lowerNeumannArgument_continuous l).comp continuous_fst.snd)).prodMk continuous_snd
  let U := (T ×ˢ Ioo (2*l-u) u) ×ˢ (univ : Set A)
  have hMap : MapsTo fold U ((T ×ˢ Icc l u) ×ˢ univ) := by
    intro q hq
    refine ⟨⟨hq.1.1,?_⟩,mem_univ _⟩
    change lowerNeumannArgument l q.1.2 ∈ Icc l u
    by_cases hh : l ≤ q.1.2
    · rw [lowerNeumannArgument_of_le hh]
      exact ⟨hh,hq.1.2.2.le⟩
    · rw [lowerNeumannArgument_of_ge (le_of_not_ge hh)]
      exact ⟨by linarith,by linarith [hq.1.2.1]⟩
  have hOdd : ContinuousOn (fun q : (ℝ × ℝ) × A => lowerNeumannOdd l (Fx q.2 q.1.1) q.1.2) U := by
    unfold lowerNeumannOdd
    apply ContinuousOn.if
    · intro q hq
      have hf := continuous_fst.snd.frontier_preimage_subset (Ici l) hq.2
      have he : q.1.2 = l := by rw [frontier_Ici] at hf; exact hf
      rw [he,show 2*l-l = l by ring,hWall q.2 q.1.1 hq.1.1.1,neg_zero]
    · apply hFx.mono
      intro q hq
      have hClosed : IsClosed {p : (ℝ × ℝ) × A | l ≤ p.1.2} :=
        isClosed_le continuous_const continuous_fst.snd
      have hLower : l ≤ q.1.2 := by
        have h := hq.2
        rw [hClosed.closure_eq] at h
        exact h
      exact ⟨⟨hq.1.1.1,hLower,hq.1.1.2.2.le⟩,mem_univ _⟩
    · apply ContinuousOn.neg
      apply hFx.comp
        ((continuous_fst.fst.prodMk (continuous_const.sub continuous_fst.snd)).prodMk continuous_snd).continuousOn
      intro q hq
      have hLeft : closure {p : (ℝ × ℝ) × A | ¬ l ≤ p.1.2} ⊆ {p | p.1.2 ≤ l} :=
        closure_minimal (fun _ h => (lt_of_not_ge h).le) (isClosed_le continuous_fst.snd continuous_const)
      have hm : q.1.2 ≤ l := hLeft hq.2
      change (q.1.1 ∈ T ∧ 2*l-q.1.2 ∈ Icc l u) ∧ q.2 ∈ univ
      exact ⟨⟨hq.1.1.1,by linarith,by linarith [hq.1.1.2.1]⟩,mem_univ _⟩
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  refine ⟨J,hF.comp hFold.continuousOn hMap,hFt.comp hFold.continuousOn hMap,?_,?_⟩
  · exact L.continuous.comp_continuousOn hOdd
  · exact LL.continuous.comp_continuousOn
      (L.continuous.comp_continuousOn (hFxx.comp hFold.continuousOn hMap))

/-- The original interior generator, actual time/first derivatives and BC+
produce a genuine jointly continuous C(1,2) family across a reflecting lower
wall. The second wall jet is constructed, not supplied as a hypothesis. -/
def oneWall_lowerC12JointFamilyOfGenerator
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I l)
    (hlu : l < u) (hdom : Icc l u \ {l} ⊆ I)
    (F Ft Fx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hDiff : ∀ z t, t ∈ T → DifferentiableOn ℝ (Fx z t) I)
    (hGen : ∀ z t, t ∈ T → ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x)
    (hWall : ∀ z t, t ∈ T → Fx z t l = 0) :
    C12JointFamilyOn (T ×ˢ Ioo (2*l-u) u) (fun z t => lowerNeumannEven l (F z t)) := by
  have hs (z : A) (G : A → ℝ → ℝ → ℝ)
      (hG : ContinuousOn (fun q : (ℝ × ℝ) × A => G q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
      (t : ℝ) (ht : t ∈ T) : ContinuousOn (G z t) (Icc l u) :=
    hG.comp (continuous_const.prodMk continuous_id |>.prodMk continuous_const).continuousOn
      (fun _ h => ⟨⟨ht,h⟩,mem_univ _⟩)
  apply lowerNeumannEvenJointFamily hlu F Ft Fx (oneWallSecondJet a b Ft Fx)
    hF hFt hFx (oneWallSecondJet_joint_continuousOn R D hdom Ft Fx hFt hFx) ht hx
  · intro z t ht
    exact oneWall_second_hasDerivWithinAt R true hlu D hdom (Ft z t) (Fx z t)
      (hs z Ft hFt t ht) (hs z Fx hFx t ht) (hDiff z t ht) (hGen z t ht)
  · exact hWall


/-- Upper-wall joint-terminal even extension of supplied one-sided jets,
obtained from the lower-wall construction by the fixed reflection x↦−x. -/
def upperNeumannEvenJointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x)
    (hWall : ∀ z t, t ∈ T → Fx z t u = 0) :
    C12JointFamilyOn (T ×ˢ Ioo l (2*u-l))
      (fun z t x => F z t (-(lowerNeumannArgument (-u) (-x)))) := by
  let Fe (z : A) (t x : ℝ) := F z t (-x)
  let Fte (z : A) (t x : ℝ) := Ft z t (-x)
  let Fxe (z : A) (t x : ℝ) := -(Fx z t (-x))
  let Fxxe (z : A) (t x : ℝ) := Fxx z t (-x)
  let reflect (q : (ℝ × ℝ) × A) : (ℝ × ℝ) × A := ((q.1.1,-q.1.2),q.2)
  have hr : Continuous reflect := (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd
  have hm : MapsTo (fun x : ℝ => -x) (Icc (-u) (-l)) (Icc l u) := by
    intro x hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hMap : MapsTo reflect ((T ×ˢ Icc (-u) (-l)) ×ˢ (univ : Set A)) ((T ×ˢ Icc l u) ×ˢ univ) :=
    fun _ h => ⟨⟨h.1.1,hm h.1.2⟩,mem_univ _⟩
  have hD (z : A) (t : ℝ) (htT : t ∈ T) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fe z t) (Fxe z t x) (Icc (-u) (-l)) x := by
    have h := (hx z t htT _ (hm hxI)).comp x (hasDerivWithinAt_id x _).neg hm
    simpa only [Fe,Fxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
  have hDD (z : A) (t : ℝ) (htT : t ∈ T) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fxe z t) (Fxxe z t x) (Icc (-u) (-l)) x := by
    have he : HasDerivWithinAt (fun r => Fx z t (-r)) (-(Fxxe z t x)) (Icc (-u) (-l)) x := by
      have h := (hxx z t htT _ (hm hxI)).comp x (hasDerivWithinAt_id x _).neg hm
      simpa only [Fxxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
    simpa only [Fxe,zero_sub,neg_neg] using he.const_sub 0
  let J := lowerNeumannEvenJointFamily (neg_lt_neg hlu) Fe Fte Fxe Fxxe
    (hF.comp hr.continuousOn hMap) (hFt.comp hr.continuousOn hMap)
    (hFx.comp hr.continuousOn hMap).neg (hFxx.comp hr.continuousOn hMap)
    (fun z t htT x hxI => ht z t htT _ (hm hxI)) hD hDD (by
      intro z t htT
      simp only [Fxe,neg_neg,hWall z t htT,neg_zero])
  let N : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  apply (J.comp_space_linear N).mono
  intro q hq
  change q.1 ∈ T ∧ 2*(-u)-(-l) < N q.2 ∧ N q.2 < -l
  have hn : N q.2 = -q.2 := rfl
  rw [hn]
  exact ⟨hq.1,by linarith [hq.2.2],by linarith [hq.2.1]⟩

/-- Upper-wall version of the generator-based joint C(1,2) closure. BC+
and the actual time/first jets construct the second jet and its physical
one-sided derivative before the Neumann even extension is formed. -/
def oneWall_upperC12JointFamilyOfGenerator
    {A : Type*} [TopologicalSpace A] {T : Set ℝ}
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I u)
    (hlu : l < u) (hdom : Icc l u \ {u} ⊆ I)
    (F Ft Fx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hDiff : ∀ z t, t ∈ T → DifferentiableOn ℝ (Fx z t) I)
    (hGen : ∀ z t, t ∈ T → ∀ x ∈ I, a x * deriv (Fx z t) x + b x * Fx z t x = Ft z t x)
    (hWall : ∀ z t, t ∈ T → Fx z t u = 0) :
    C12JointFamilyOn (T ×ˢ Ioo l (2*u-l))
      (fun z t x => F z t (-(lowerNeumannArgument (-u) (-x)))) := by
  have hs (z : A) (G : A → ℝ → ℝ → ℝ)
      (hG : ContinuousOn (fun q : (ℝ × ℝ) × A => G q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
      (t : ℝ) (ht : t ∈ T) : ContinuousOn (G z t) (Icc l u) :=
    hG.comp (continuous_const.prodMk continuous_id |>.prodMk continuous_const).continuousOn
      (fun _ h => ⟨⟨ht,h⟩,mem_univ _⟩)
  apply upperNeumannEvenJointFamily hlu F Ft Fx (oneWallSecondJet a b Ft Fx)
    hF hFt hFx (oneWallSecondJet_joint_continuousOn R D hdom Ft Fx hFt hFx) ht hx
  · intro z t ht
    exact oneWall_second_hasDerivWithinAt R false hlu D hdom (Ft z t) (Fx z t)
      (hs z Ft hFt t ht) (hs z Fx hFx t ht) (hDiff z t ht) (hGen z t ht)
  · exact hWall


/-- The constructed second jet satisfies the literal original generator
identity at every point of the closed physical chart, including the wall. -/
theorem oneWallSecondJet_generator
    {A : Type*} {a b : ℝ → ℝ} {I : Set ℝ} {e l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l u \ {e} ⊆ I) (Ft Fx : A → ℝ → ℝ → ℝ)
    (z : A) (t : ℝ) {x : ℝ} (hx : x ∈ Icc l u) :
    a x * oneWallSecondJet a b Ft Fx z t x + b x * Fx z t x = Ft z t x := by
  have hn := (D.positive_on_compact R hdom x hx).ne'
  unfold oneWallSecondJet
  rw [mul_div_cancel₀ _ hn,sub_add_cancel]

end InterlacingDiffusions.Analysis
