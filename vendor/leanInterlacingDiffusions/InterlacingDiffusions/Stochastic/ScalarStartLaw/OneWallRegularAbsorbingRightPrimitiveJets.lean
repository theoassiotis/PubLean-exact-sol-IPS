module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Joint backward jets from spatial primitives at a regular absorbing endpoint. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

/-- Assemble genuine joint scalar jets from three scalar derivatives. -/
private def primitiveC12
    {Z : Type*} [TopologicalSpace Z] {Q : Set (ℝ × ℝ)}
    (F Ft Fx Fxx : Z → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × Z => F q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hT : ContinuousOn (fun q : (ℝ × ℝ) × Z => Ft q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hX : ContinuousOn (fun q : (ℝ × ℝ) × Z => Fx q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hXX : ContinuousOn (fun q : (ℝ × ℝ) × Z => Fxx q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (ht : ∀ z t x, (t,x) ∈ Q → HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t x, (t,x) ∈ Q → HasDerivAt (F z t) (Fx z t x) x)
    (hxx : ∀ z t x, (t,x) ∈ Q → HasDerivAt (Fx z t) (Fxx z t x) x) :
    C12JointFamilyOn Q F := by
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  let J (z : Z) : C12JetsOn Q (F z) := {
    time := Ft z
    space := fun t x => L (Fx z t x)
    hessian := fun t x => LL (L (Fxx z t x))
    continuous_value := hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,mem_univ z⟩)
    continuous_time := hT.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,mem_univ z⟩)
    continuous_space := L.continuous.comp_continuousOn (hX.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ z⟩))
    continuous_hessian := LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn
      (hXX.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ z⟩)))
    hasDerivAt_time := ht z
    hasFDerivAt_space := fun t x h => (hx z t x h).hasFDerivAt
    hasFDerivAt_hessian := fun t x h =>
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hxx z t x h)).hasFDerivAt }
  exact ⟨J,hF,hT,L.continuous.comp_continuousOn hX,
    LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hXX)⟩

private theorem primitiveC12_evaluations
    {Z : Type*} [TopologicalSpace Z] {Q : Set (ℝ × ℝ)}
    (F Ft Fx Fxx : Z → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × Z => F q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hT : ContinuousOn (fun q : (ℝ × ℝ) × Z => Ft q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hX : ContinuousOn (fun q : (ℝ × ℝ) × Z => Fx q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (hXX : ContinuousOn (fun q : (ℝ × ℝ) × Z => Fxx q.2 q.1.1 q.1.2) (Q ×ˢ univ))
    (ht : ∀ z t x, (t,x) ∈ Q → HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t x, (t,x) ∈ Q → HasDerivAt (F z t) (Fx z t x) x)
    (hxx : ∀ z t x, (t,x) ∈ Q → HasDerivAt (Fx z t) (Fxx z t x) x)
    (z : Z) (t x : ℝ) :
    let J := primitiveC12 F Ft Fx Fxx hF hT hX hXX ht hx hxx
    (J.jets z).time t x = Ft z t x ∧ (J.jets z).space t x 1 = Fx z t x ∧
      (J.jets z).hessian t x 1 1 = Fxx z t x := by
  simp [primitiveC12]

/-- A continuous physical drift/diffusion ratio gives a globally C¹ scale
extension even though the original primal need not be defined past its wall. -/
theorem exists_regularAbsorbingRight_scaleContinuation {a b : ℝ → ℝ} {I : Set ℝ} {c k l r : ℝ}
    (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I r) (hlr : l ≤ r)
    (hdom : Icc l r \ {r} ⊆ I) (hc : c ∈ Icc l r) :
    ∃ M Rext : ℝ → ℝ, Continuous M ∧ Continuous Rext ∧
      EqOn M (scalarScaleDensity a b c k) (Icc l r) ∧
      EqOn Rext (fun x => b x/a x) (Icc l r) ∧
      (∀ x, HasDerivAt M (-Rext x * M x) x) := by
  let J := Icc l r
  let π := projIcc l r hlr
  let ratio (x : ℝ) := b (π x).val / a (π x).val
  have hCoe := D.continuousOn_compact R hdom
  have hR : Continuous ratio := ((continuousOn_iff_continuous_domRestrict.mp hCoe.2).comp
    continuous_projIcc).div ((continuousOn_iff_continuous_domRestrict.mp hCoe.1).comp
    continuous_projIcc) (fun x => (D.positive_on_compact R hdom _ (π x).property).ne')
  have hrEq (x : ℝ) (hx : x ∈ J) : ratio x = b x/a x := by
    change b (π x).val / a (π x).val = _
    rw [show (π x).val = x from congrArg Subtype.val (projIcc_of_mem _ hx)]
  let M (x : ℝ) := k*Real.exp (-(∫ y in c..x, ratio y))
  have hM (x : ℝ) : HasDerivAt M (-ratio x * M x) x := by
    have hInt := intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable c x)
      (hR.stronglyMeasurableAtFilter _ _) hR.continuousAt
    convert hInt.neg.exp.const_mul k using 1
    unfold M
    simp only [Pi.neg_apply]
    ring
  refine ⟨M,ratio,continuous_iff_continuousAt.mpr (fun x => (hM x).continuousAt),hR,?_,hrEq,hM⟩
  intro x hx
  unfold M scalarScaleDensity
  congr 3
  apply intervalIntegral.integral_congr
  intro y hy
  exact hrEq y (ordConnected_Icc.uIcc_subset hc hx hy)

private theorem primitive_integral_hasDerivAt_time
    {K : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (K ×ˢ Ioi (0 : ℝ)))
    (hg : ContinuousOn (uncurry g) (K ×ˢ Ioi (0 : ℝ)))
    (hDer : ∀ x ∈ K, ∀ t, 0 < t → HasDerivAt (f x) (g x t) t)
    {l x t : ℝ} (hx : uIcc l x ⊆ K) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ r in l..x, f r s) (∫ r in l..x, g r t) t := by
  rcases le_total l x with h | h
  · rw [uIcc_of_le h] at hx
    exact hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht
      (hf.mono (prod_mono hx Subset.rfl)) (hg.mono (prod_mono hx Subset.rfl))
      (fun y hy s hs => hDer y (hx hy) s hs)
  · rw [uIcc_comm,uIcc_of_le h] at hx
    have hh := (hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht
      (hf.mono (prod_mono hx Subset.rfl)) (hg.mono (prod_mono hx Subset.rfl))
      (fun y hy s hs => hDer y (hx hy) s hs)).neg
    rw [← intervalIntegral.integral_symm] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun r => intervalIntegral.integral_symm x l)

/-- Compact primitive jets obtained from integrable positive-time jets
and a C¹ spatial weight. The boundary value is the given constant. -/
theorem exists_absorbingRight_weightedPrimitiveC12
    {Z : Type*} [TopologicalSpace Z] {l r : ℝ} {O : Set ℝ}
    (hlr : l < r) (hOpen : IsOpen O) (hKO : Icc l (2*r-l) ⊆ O)
    (M Mx : ℝ → ℝ) (hM : Continuous M) (hMx : Continuous Mx)
    (hDxM : ∀ x, HasDerivAt M (Mx x) x)
    (H : Z → ℝ → ℝ → ℝ) (JH : C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ O) H) (base : ℝ) :
    let U (z : Z) (t x : ℝ) := base - ∫ y in r..x, M y * H z t y
    ∃ J : C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ Icc l (2*r-l)) U,
      ∀ z t x, (J.jets z).time t x = -(∫ y in r..x, M y * (JH.jets z).time t y) ∧
        (J.jets z).space t x 1 = -(M x * H z t x) ∧
        (J.jets z).hessian t x 1 1 = -(Mx x * H z t x + M x * (JH.jets z).space t x 1) := by
  let S := Ioi (0 : ℝ)
  let K := Icc l (2*r-l)
  let Q := S ×ˢ K
  have hwK : r ∈ K := ⟨hlr.le,by change r ≤ 2*r-l; linarith⟩
  let Fv (z : Z) (t x : ℝ) := M x * H z t x
  let Fvt (z : Z) (t x : ℝ) := M x * (JH.jets z).time t x
  let A (z : Z) (t x : ℝ) := base - ∫ y in r..x, Fv z t y
  let At (z : Z) (t x : ℝ) := -(∫ y in r..x, Fvt z t y)
  let Ax (z : Z) (t x : ℝ) := -Fv z t x
  let Axx (z : Z) (t x : ℝ) :=
    -((Mx x) * H z t x + M x * (JH.jets z).space t x 1)
  have hMul : Continuous (fun p : (ℝ × ℝ) × Z => M p.1.2) :=
    hM.comp continuous_fst.snd
  have hMv : ContinuousOn (fun p : (ℝ × ℝ) × Z => Fv p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul JH.value
  have hMvt : ContinuousOn (fun p : (ℝ × ℝ) × Z => Fvt p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul JH.time
  have hCspace : ContinuousOn (fun p : (ℝ × ℝ) × Z => (JH.jets p.2).space p.1.1 p.1.2 1)
      ((S ×ˢ O) ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).continuous.comp_continuousOn JH.space
  have hAxx : ContinuousOn (fun p : (ℝ × ℝ) × Z => Axx p.2 p.1.1 p.1.2) (Q ×ˢ univ) :=
    ((((hMx.comp continuous_fst.snd)).continuousOn.mul JH.value).add
      (hMul.continuousOn.mul hCspace)).neg.mono (prod_mono (prod_mono Subset.rfl hKO) Subset.rfl)
  have hAx : ContinuousOn (fun p : (ℝ × ℝ) × Z => Ax p.2 p.1.1 p.1.2) (Q ×ˢ univ) :=
    hMv.neg.mono (prod_mono (prod_mono Subset.rfl hKO) Subset.rfl)
  let e (p : ((ℝ × ℝ) × Z) × ℝ) := ((p.1.1.1,p.2),p.1.2)
  have he : Continuous e := (continuous_fst.fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have heM : MapsTo e ((Q ×ˢ univ) ×ˢ K) ((S ×ˢ O) ×ˢ univ) :=
    fun _ h => ⟨⟨h.1.1.1,hKO h.2⟩,h.1.2⟩
  have hIntC {f : Z → ℝ → ℝ → ℝ}
      (hf : ContinuousOn (fun p : (ℝ × ℝ) × Z => f p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ)) :
      ContinuousOn (fun p : (ℝ × ℝ) × Z => ∫ y in r..p.1.2, f p.2 p.1.1 y) (Q ×ˢ univ) :=
    continuousOn_intervalIntegral_param (Q := Q ×ˢ univ) (show l ≤ 2*r-l by linarith)
      (g := fun p y => f p.2 p.1.1 y) (hf.comp he.continuousOn heM)
      continuousOn_const continuous_fst.snd.continuousOn (fun _ _ => hwK)
      (fun _ h => h.1.2)
  have hA : ContinuousOn (fun p : (ℝ × ℝ) × Z => A p.2 p.1.1 p.1.2) (Q ×ˢ univ) :=
    continuousOn_const.sub (hIntC (f := Fv) hMv)
  have hAt : ContinuousOn (fun p : (ℝ × ℝ) × Z => At p.2 p.1.1 p.1.2) (Q ×ˢ univ) :=
    (hIntC (f := Fvt) hMvt).neg
  have hSlice (z : Z) {f : Z → ℝ → ℝ → ℝ}
      (hf : ContinuousOn (fun p : (ℝ × ℝ) × Z => f p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ)) :
      ContinuousOn (uncurry (fun x t => f z t x)) (K ×ˢ S) :=
    hf.comp (continuous_swap.prodMk continuous_const).continuousOn (fun _ h => ⟨⟨h.2,hKO h.1⟩,mem_univ z⟩)
  have ht (z : Z) (t x : ℝ) (hx : (t,x) ∈ Q) : HasDerivAt (fun s => A z s x) (At z t x) t := by
    refine (primitive_integral_hasDerivAt_time (hSlice z (f := Fv) hMv) (hSlice z (f := Fvt) hMvt)
      (fun y hy s hs => ((JH.jets z).hasDerivAt_time s y ⟨hs,hKO hy⟩).const_mul (M y))
      (ordConnected_Icc.uIcc_subset hwK hx.2) hx.1).const_sub base
  have hx (z : Z) (t x : ℝ) (hx : (t,x) ∈ Q) : HasDerivAt (A z t) (Ax z t x) x := by
    have hCont : ContinuousOn (Fv z t) O :=
      hMv.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun _ hp => ⟨⟨hx.1,hp⟩,mem_univ z⟩)
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hCont.mono ((ordConnected_Icc.uIcc_subset hwK hx.2).trans hKO)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hOpen hCont x (hKO hx.2))
      (hCont.continuousAt (hOpen.mem_nhds (hKO hx.2)))).const_sub base
  have hxx (z : Z) (t x : ℝ) (hx : (t,x) ∈ Q) :
      HasDerivAt (Ax z t) (Axx z t x) x :=
    ((hDxM x).mul ((JH.jets z).scalar_hasDerivAt_space ⟨hx.1,hKO hx.2⟩)).neg
  let J := primitiveC12 A At Ax Axx hA hAt hAx hAxx ht hx hxx
  have hEval := primitiveC12_evaluations A At Ax Axx hA hAt hAx hAxx ht hx hxx
  exact ⟨J,hEval⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
