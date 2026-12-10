module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallScale

/-! The physical compact one-wall time laws inherit their measurable
start dependence and their restart law from the actual natural scale. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {A l u C c : ℝ}
  (R : ScalarDiffusionRegularOn a b univ)
  (M : ScalarWeakLaw.RegularScaleModel a b univ A C c)
  (hAl : A < l) (hlu : l < u) (huC : u < C)

local notation "p" => scalarScalePrimitive a b c 1

include R hAl hlu huC in
/-- The literal chart and its closed scale image. -/
def scalarCompactScaleEquiv : Icc l u ≃ᵐ Icc (p l) (p u) := by
  obtain ⟨hp,hm,_,_,_⟩ := fixedCompact_scaleCoefficients R M hAl huC
  have hInverse (x : ℝ) (hx : x ∈ Icc l u) : M.inverse (p x) = x :=
    M.inverse_scale_on_compact R (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans hx.1,hx.2.trans huC.le⟩
  have hFind (z : Icc (p l) (p u)) : ∃ x ∈ Icc l u, p x = z.val := by
    change z.val ∈ p '' Icc l u
    rw [R.scalePrimitive_image_segment (mem_univ _) (by norm_num) hlu.le (subset_univ _)]
    exact z.property
  have hInverseMem (z : Icc (p l) (p u)) : M.inverse z.val ∈ Icc l u := by
    obtain ⟨x,hx,hxz⟩ := hFind z
    rw [← hxz,hInverse x hx]
    exact hx
  exact {
    toFun := fun x => ⟨p x.val,⟨hm.monotone x.property.1,hm.monotone x.property.2⟩⟩
    invFun := fun z => ⟨M.inverse z.val,hInverseMem z⟩
    left_inv := fun x => Subtype.ext (hInverse _ x.property)
    right_inv := fun z => Subtype.ext (by
      obtain ⟨x,hx,hxz⟩ := hFind z
      change p (M.inverse z.val) = z.val
      rw [← hxz,hInverse x hx])
    measurable_toFun := (hp.continuous.measurable.comp measurable_subtype_coe).subtype_mk
    measurable_invFun := (M.smooth.continuous.measurable.comp measurable_subtype_coe).subtype_mk }

include R hAl hlu huC in
theorem scalarCompactScaleEquiv_apply (x : Icc l u) :
    (scalarCompactScaleEquiv R M hAl hlu huC x).val = p x.val := rfl

include R hAl hlu huC in
theorem scalarCompactScaleEquiv_symm_apply (x : Icc (p l) (p u)) :
    ((scalarCompactScaleEquiv R M hAl hlu huC).symm x).val = M.inverse x.val := rfl

variable {isLower : Bool}
  (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
    (fun r => Real.sqrt (2*a r)) b isLower l u (fun _ => x.val))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include R hAl hlu huC in
/-- Choose the scale images indexed by the scaled starts. Their actual
paths and uncapped clocks agree pointwise with the source images. -/
theorem exists_compactScalarOneWallScaleFamily :
    let e := scalarCompactScaleEquiv R M hAl hlu huC
    ∃ Q : ∀ z : Icc (p l) (p u), CompactScalarOneWallSolution P B hB ℱ hBa hind
      M.noise (fun _ => 0) isLower (p l) (p u) (fun _ => z.val),
      (∀ z ω t, (Q z).path ω t = p ((F (e.symm z)).path ω t)) ∧
      ∀ z, compactScalarOneWallLifetime isLower (p l) (p u) (fun t ω => (Q z).path ω t) =
        compactScalarOneWallLifetime isLower l u (fun t ω => (F (e.symm z)).path ω t) := by
  let e := scalarCompactScaleEquiv R M hAl hlu huC
  have h (z : Icc (p l) (p u)) :=
    exists_compactScalarOneWallScale R M hAl hlu huC (fun _ => (e.symm z).property) (F (e.symm z))
  have hInit (z : Icc (p l) (p u)) : (p ∘ (fun _ : Ω => (e.symm z).val)) = fun _ => z.val := by
    funext ω
    exact congrArg Subtype.val (e.apply_symm_apply z)
  let Q (z : Icc (p l) (p u)) : CompactScalarOneWallSolution P B hB ℱ hBa hind
      M.noise (fun _ => 0) isLower (p l) (p u) (fun _ => z.val) :=
    { (h z).choose with
      initial := fun ω => ((h z).choose.initial ω).trans (congrFun (hInit z) ω) }
  exact ⟨Q,fun z => (h z).choose_spec.1,fun z => (h z).choose_spec.2⟩

include R hAl hlu huC in
/-- The exact original killed row is the inverse-scale pushforward of
the exact killed scaled solution. -/
theorem compactScalarOneWallKernel_pushforward_scale
    (Q : ∀ z : Icc (p l) (p u), CompactScalarOneWallSolution P B hB ℱ hBa hind
      M.noise (fun _ => 0) isLower (p l) (p u) (fun _ => z.val))
    (hQ : ∀ z ω t, (Q z).path ω t =
      p ((F ((scalarCompactScaleEquiv R M hAl hlu huC).symm z)).path ω t))
    (hCut : ∀ z,
      compactScalarOneWallLifetime isLower (p l) (p u) (fun t ω => (Q z).path ω t) =
      compactScalarOneWallLifetime isLower l u
        (fun t ω => (F ((scalarCompactScaleEquiv R M hAl hlu huC).symm z)).path ω t))
    (x : Icc l u) (t : ℝ≥0) :
    compactScalarOneWallKernel F x t =
      (compactScalarOneWallKernel Q (scalarCompactScaleEquiv R M hAl hlu huC x) t).map M.inverse := by
  let e := scalarCompactScaleEquiv R M hAl hlu huC
  let Y := F x
  let Z := Q (e x)
  let V (r : ℝ≥0) (ω : Ω) := Y.path ω r
  let S := {ω | (t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u V ω}
  have hEq : e.symm (e x) = x := e.symm_apply_apply x
  have hZ (ω : Ω) (r : ℝ≥0) : Z.path ω r = p (V r ω) := by
    have h := hQ (e x) ω r
    rw [hEq] at h
    exact h
  have hτ := compactScalarOneWallLifetime_isStoppingTime Y.adapted
    (fun ω => (Y.path ω).continuous) isLower l u
  have hS : MeasurableSet S := measurableSet_lt measurable_const hτ.measurable'
  have hTm : Measurable (fun ω => Z.path ω t) := ((Z.adapted t).mono (ℱ.le t)).measurable
  have hCut' := hCut (e x)
  rw [hEq] at hCut'
  unfold compactScalarOneWallKernel
  change Measure.map (V t) (P.restrict S) = (Measure.map (fun ω => Z.path ω t)
    (P.restrict {ω | (t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower (p l) (p u)
      (fun r ω => Z.path ω r) ω})).map M.inverse
  rw [hCut',Measure.map_map M.smooth.continuous.measurable hTm]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae Y.wall_bound,ae_restrict_mem hS] with ω hw ht
  have hT : t < t+1 := lt_add_of_pos_right _ zero_lt_one
  have hmem : V t ω ∈ Icc l u := compactScalarOneWallExit_prefix_mem isLower l u
    (Y.path ω).continuous (by rw [show V 0 ω = x.val from Y.initial ω]; exact x.property) hw
    ((compactScalarOneWallExit_lt_iff_lifetime isLower l u V (t+1) t ω hT).mpr ht).le
  change V t ω = M.inverse (Z.path ω t)
  rw [hZ]
  exact (M.inverse_scale_on_compact R (mem_univ _) (subset_univ _)
    ⟨hAl.le.trans hmem.1,hmem.2.trans huC.le⟩).symm

include R M hAl hlu huC hNull in
/-- Joint Borel dependence on the original start and elapsed time under
the original regularity assumption. -/
theorem measurable_compactScalarOneWallKernel_of_regular_chart :
    Measurable (fun q : Icc l u × ℝ≥0 => compactScalarOneWallKernel F q.1 q.2) := by
  let e := scalarCompactScaleEquiv R M hAl hlu huC
  obtain ⟨Q,hQ,hCut⟩ := exists_compactScalarOneWallScaleFamily R M hAl hlu huC F
  obtain ⟨_,hMono,_,_,_⟩ := fixedCompact_scaleCoefficients R M hAl huC
  have hK := measurable_compactScalarOneWallKernel hNull (hMono hlu) M.L 0
    M.lip.lipschitzOnWith (LipschitzWith.const (0 : ℝ)).lipschitzOnWith Q
  have hm := (Measure.measurable_map M.inverse M.smooth.continuous.measurable).comp
    (hK.comp ((e.measurable.comp measurable_fst).prodMk measurable_snd))
  convert hm using 1
  funext q
  exact compactScalarOneWallKernel_pushforward_scale R M hAl hlu huC F Q hQ hCut q.1 q.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
