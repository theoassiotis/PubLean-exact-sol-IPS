module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReverseDEntry
public import InterlacingDiffusions.Analysis.SpeedSymmetricTerminalDerivative

/-! Genuine joint time and space jets of the full absorbed cumulative row
in the one-wall opposite unequal case. The spatial jets come from the
actual reflected dual density and its speed symmetry; the time jet comes
from its actual positive-time speed-L² semigroup. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
open Classical Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))

local notation "density" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "Dom" => (Ioi (0 : ℝ) ×ˢ I)
local notation "Q" => (Ioi (0 : ℝ) ×ˢ (I ×ˢ I))

include q₀ u v huv hEnd in
/-- Actual one-wall reflected density has jointly continuous interior
terminal derivatives. No terminal differentiability premise is supplied. -/
theorem averagedDensity_terminal_deriv_joint :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (density w.1.toNNReal u v w.2.1) w.2.2) Q ∧
      ∀ (t : ℝ), 0 < t → ∀ x ∈ I, ∀ y ∈ I,
        HasDerivAt (density t.toNNReal u v x) (deriv (density t.toNNReal u v x) y) y := by
  let P₀ (r : ℝ × ℝ) := density r.1.toNNReal u v
  let d (r : ℝ × ℝ) (x : ℝ) := deriv (fun z => P₀ r z r.2) x
  let e (w : (ℝ × ℝ) × ℝ) := (w.1.1,w.2,w.1.2)
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)
  have hm : MapsTo e (Dom ×ˢ I) Q := fun _ h => ⟨h.1.1,h.2,h.1.2⟩
  have hp := (F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd u v huv.le).comp he.continuousOn hm
  have hd := (F.averagedDensity_start_deriv_joint_continuousOn G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd u v huv).comp he.continuousOn hm
  have hD (r : ℝ × ℝ) (hr : r ∈ Dom) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun z => P₀ r z r.2) (d r x) x :=
    (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hr.1) u v ⟨x,hx⟩ ⟨r.2,hr.2⟩ huv).differentiableAt.hasDerivAt
  have hSym (r : ℝ × ℝ) (hr : r ∈ Dom) (x : ℝ) (hx : x ∈ I) :
      scalarSpeedDensity a b c k x * P₀ r x r.2 = scalarSpeedDensity a b c k r.2 * P₀ r r.2 x := by
    simpa only [P₀,mul_comm] using averagedDensity_speed_symmetry F G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (Real.toNNReal_pos.mpr hr.1) ⟨x,hx⟩ ⟨r.2,hr.2⟩
  change ContinuousOn (fun w : (ℝ × ℝ) × ℝ => P₀ w.1 w.2 w.1.2) (Dom ×ˢ I) at hp
  change ContinuousOn (uncurry d) (Dom ×ˢ I) at hd
  obtain ⟨_,hE,hTerm⟩ := R.continuousOn_terminal_derivative_of_speed_symmetry_parameter hc hk
    (p := P₀) (d := d) (D := Dom) (z := Prod.snd) continuous_snd.continuousOn (fun _ h => h.2) hp hd hD hSym
  let f (w : ℝ × ℝ × ℝ) := ((w.1,w.2.1),w.2.2)
  have hf : Continuous f := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hmf : MapsTo f Q (Dom ×ˢ I) := fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  constructor
  · apply (hE.comp hf.continuousOn hmf).congr
    intro w hw
    exact (hTerm (w.1,w.2.1) ⟨hw.1,hw.2.1⟩ w.2.2 hw.2.2).deriv
  · intro t ht x hx y hy
    exact (hTerm (t,x) ⟨ht,hx⟩ y hy).differentiableAt.hasDerivAt

include F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd in
/-- The full absorbed cumulative has genuine time jets jointly continuous
in both interior spatial variables. -/
theorem exists_reverse_absorbedRealCDF_joint_timeDerivative :
    ∃ dt : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => dt w.1 w.2.1 w.2.2) Q ∧
      ∀ (t : ℝ), 0 < t → ∀ x ∈ I, ∀ y : I,
        HasDerivAt (fun r => G.absorbedRealCDF r.toNNReal x y.val) (dt t x y.val) t := by
  obtain ⟨d,hd,hD⟩ := F.exists_absorbedRealCDF_joint_timeDerivative_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  let dt (t x y : ℝ) := if hx : x ∈ I then -d t y ⟨x,hx⟩ else 0
  refine ⟨dt,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let e (w : Q) : ℝ × ℝ × I := (w.val.1,w.val.2.2,⟨w.val.2.1,w.property.2.1⟩)
    have he : Continuous e :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.snd.comp continuous_subtype_val).prodMk
          ((continuous_snd.fst.comp continuous_subtype_val).subtype_mk _))
    have hMap : MapsTo e univ (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ univ)) :=
      fun w _ => ⟨w.property.1,mem_insert_of_mem wall w.property.2.2,mem_univ _⟩
    have h := (hd.comp he.continuousOn hMap).neg
    apply (continuousOn_univ.mp h).congr
    intro w
    change -d w.val.1 w.val.2.2 ⟨w.val.2.1,w.property.2.1⟩ = dt w.val.1 w.val.2.1 w.val.2.2
    simp only [dt,dite_eq_left w.property.2.1]
  · intro t ht x hx y
    have h := (hD t ht y.val (mem_insert_of_mem wall y.property) ⟨x,hx⟩).const_sub 1
    simp only [dt,dite_eq_left hx] at ⊢
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact F.reverse_absorbedRealCDF_eq_one_sub G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hr) ⟨x,hx⟩ y


include q₀ u v huv hEnd in
/-- The second spatial derivative of the actual absorbed cumulative is
minus the actual reflected density's terminal derivative. -/
theorem reverse_absorbedRealCDF_start_second_hasDerivAt
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (deriv (fun z => G.absorbedRealCDF t z y.val))
      (-deriv (density t u v y.val) x.val) x.val := by
  have hd := (F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd).2 (t : ℝ) (NNReal.coe_pos.mpr ht) y.val y.property x.val x.property
  simp only [Real.toNNReal_coe] at hd
  apply hd.neg.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds x.property] with z hz
  exact (F.reverse_absorbedRealCDF_start_hasDerivAt G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd ht u v ⟨z,hz⟩ y huv).deriv

include F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd in
/-- Actual joint C¹,² jets for the absorbed primal B row. The value is
its full absorbed CDF, so absorbing endpoint mass remains in this row.
This assertion constructs the derivatives; the backward-generator
identity is a separate flux identification. -/
theorem exists_reverse_absorbedRealCDF_joint_jets :
    let U (z : I) (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JointFamilyOn Dom U, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).space t x 1 = -density t.toNNReal u v z.val x ∧
      (J.jets z).hessian t x 1 1 = -deriv (density t.toNNReal u v z.val) x := by
  let U (z : I) (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
  obtain ⟨dt,hdt,hTime⟩ := F.exists_reverse_absorbedRealCDF_joint_timeDerivative G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  let E (w : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (w.1.1,w.1.2,w.2.val)
  have hE : Continuous E := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hVal : ContinuousOn (fun w : (ℝ × ℝ) × I => U w.2 w.1.1 w.1.2) (Dom ×ˢ univ) :=
    (F.reverse_absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd).comp
      hE.continuousOn (fun w hw => ⟨hw.1.1,hw.1.2,w.2.property⟩)
  have hT : ContinuousOn (fun w : (ℝ × ℝ) × I => dt w.1.1 w.1.2 w.2.val) (Dom ×ˢ univ) :=
    hdt.comp hE.continuousOn (fun w hw => ⟨hw.1.1,hw.1.2,w.2.property⟩)
  let e (w : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (w.1.1,w.2.val,w.1.2)
  have he : Continuous e := continuous_fst.fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)
  have hm : MapsTo e (Dom ×ˢ univ) Q := fun w hw => ⟨hw.1.1,w.2.property,hw.1.2⟩
  have hX := ((F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd u v huv.le).comp he.continuousOn hm).neg
  have hXX := (((F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd).1).comp he.continuousOn hm).neg
  have restrict {f : ((ℝ × ℝ) × I) → ℝ} (hf : ContinuousOn f (Dom ×ˢ univ)) (z : I) :
      ContinuousOn (fun w : ℝ × ℝ => f (w,z)) Dom :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hw => ⟨hw,mem_univ _⟩)
  let L₀ : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let L₁ : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  let J (z : I) : C12JetsOn Dom (U z) :=
    { time := fun t x => dt t x z.val
      space := fun t x => L₀ (-density t.toNNReal u v z.val x)
      hessian := fun t x => L₁ (L₀ (-deriv (density t.toNNReal u v z.val) x))
      continuous_value := restrict hVal z
      continuous_time := restrict hT z
      continuous_space := L₀.continuous.comp_continuousOn (restrict hX z)
      continuous_hessian := L₁.continuous.comp_continuousOn
        (L₀.continuous.comp_continuousOn (restrict hXX z))
      hasDerivAt_time := fun t x h => hTime t h.1 x h.2 z
      hasFDerivAt_space := fun t x h => (F.reverse_absorbedRealCDF_start_hasDerivAt G hNull R D L hb
        hρ hNoise hc hk q₀.property hEnd (Real.toNNReal_pos.mpr h.1) u v ⟨x,h.2⟩ z huv).hasFDerivAt
      hasFDerivAt_hessian := fun t x h => by
        have hD := (F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd).2 t h.1 z.val z.property x h.2
        exact ((L₀.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hD.neg).hasFDerivAt }
  have ev₀ (r : ℝ) : L₀ r 1 = r := by simp [L₀]
  have ev₁ (r : ℝ →L[ℝ] ℝ) : L₁ r 1 = r := by simp [L₁]
  refine ⟨C12JointFamilyOn.of_scalar_evaluations J hVal hT ?_ ?_,?_⟩
  · change ContinuousOn (fun w : (ℝ × ℝ) × I => L₀ (-density w.1.1.toNNReal u v w.2.val w.1.2) 1) _
    simp_rw [ev₀]
    exact hX
  · change ContinuousOn (fun w : (ℝ × ℝ) × I =>
      L₁ (L₀ (-deriv (density w.1.1.toNNReal u v w.2.val) w.1.2)) 1 1) _
    simp_rw [ev₁,ev₀]
    exact hXX
  · intro z t x h
    change L₀ (-density t.toNNReal u v z.val x) 1 = _ ∧
      L₁ (L₀ (-deriv (density t.toNNReal u v z.val) x)) 1 1 = _
    simp only [ev₁,ev₀,and_self]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
