module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightAClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightContactFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Actual four-block chart at the absorbing primal right wall for the opposite unequal-size configuration. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

section Entries
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

/-- Stable closed C row, defined by its exact derivative of the normalized
dual density, including for a start at the reflecting dual wall. -/
def absorbingRightBlockC (t x z : ℝ) : ℝ :=
  deriv (fun y => pd t.toNNReal u v x y / mhat y) z

local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => fun (t x z : ℝ) => X.absorbedRealCDF t.toNNReal x z

include hd q₀ huv hEnd in
theorem absorbingRightBlockC_eq_primal_derivative {t x : ℝ} (ht : 0 < t) (hx : x ∈ I) (z : I) :
    C₀ t x z.val = diffusionTerminalC (p t.toNNReal) mhat x z.val :=
  (regularAbsorbingRight_hasDerivAt_normalized_D_eq_C X Y G R R' D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ z).deriv

include D hd q₀ huv hEnd in
private theorem absorbingRight_A_slope
    {t x : ℝ} (ht : 0 < t) (z : I) (m : ℕ) (hx : x ∈ Ioc (W.cutoff m) wall)
    (A : ℝ → ℝ) (hA : DifferentiableAt ℝ A x)
    (he : EqOn A (fun y => P₀ t y z.val) (Icc (W.cutoff m) wall)) :
    HasDerivAt A (-(mhat x) * C₀ t x z.val) x := by
  apply hA.hasDerivAt.congr_deriv
  by_cases h : x = wall
  · subst x
    obtain ⟨C,hC,hAactual⟩ := regularAbsorbingRight_AEntry_inwardDerivative_eq_C
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
      (Real.toNNReal_pos.mpr ht) z
    have hNear : A =ᶠ[𝓝[Iic wall] wall] (fun y => P₀ t y z.val) := by
      have hn : Ioi (W.cutoff m) ∈ 𝓝[Iic wall] wall :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (W.wall_gap m))
      filter_upwards [self_mem_nhdsWithin (s := Iic wall),hn] with y hy hy'
      exact he ⟨hy'.le,hy⟩
    have hD := hAactual.congr_of_eventuallyEq_of_mem hNear (mem_Iic.mpr le_rfl)
    have hU := uniqueDiffWithinAt_Iic wall
    rw [absorbingRightBlockC,hC.deriv]
    exact (hA.hasDerivAt.hasDerivWithinAt.derivWithin hU).symm.trans (hD.derivWithin hU)
  · have hx' : x ∈ Ioo (W.cutoff m) wall := ⟨hx.1,lt_of_le_of_ne hx.2 h⟩
    have hxi : x ∈ I := W.inside m (Ioo_subset_Ico_self hx')
    have hNear : A =ᶠ[𝓝 x] (fun y => P₀ t y z.val) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
      exact he (Ioo_subset_Icc_self hy)
    rw [hNear.deriv_eq,absorbingRightBlockC_eq_primal_derivative X Y G R R' D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht hxi z,diffusionTerminalC]
    field_simp [(scalarScaleDensity_pos a b c hk x).ne']

include D hd q₀ huv hEnd in
private theorem absorbingRight_B_slope
    {t x : ℝ} (ht : 0 < t) (z : I) (m : ℕ) (hx : x ∈ Ioc (W.cutoff m) wall)
    (shift : ℝ) (V : ℝ → ℝ) (hV : DifferentiableAt ℝ V x)
    (he : EqOn V (fun y => mhat z.val * (X.absorbedRealCDF t.toNNReal y z.val-shift))
      (Ico (W.cutoff m) wall)) :
    HasDerivAt V (-(mhat x) * D₀ t x z.val) x := by
  by_cases h : x = wall
  · subst x
    have hD := regularAbsorbingRight_BEntry_inwardDerivative_eq_D X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht)
      z m shift V he hV.continuousAt.continuousWithinAt
    have hU := uniqueDiffWithinAt_Iic wall
    exact hV.hasDerivAt.congr_deriv
      ((hV.hasDerivAt.hasDerivWithinAt.derivWithin hU).symm.trans (hD.derivWithin hU))
  · have hx' : x ∈ Ioo (W.cutoff m) wall := ⟨hx.1,lt_of_le_of_ne hx.2 h⟩
    let xv : I := ⟨x,W.inside m (Ioo_subset_Ico_self hx')⟩
    have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
    have ht' := Real.toNNReal_pos.mpr ht
    have hs := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEndD ht' z xv
    have hscale := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
    change D₀ t z.val x * scalarSpeedDensity a d c kd z.val =
      D₀ t x z.val * scalarSpeedDensity a d c kd x at hs
    rw [hscale z.property,hscale xv.property] at hs
    have hD := ((regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht' xv z).sub_const shift).const_mul (mhat z.val)
    have hCoef : mhat z.val * (-D₀ t z.val x) = -(mhat x)*D₀ t x z.val := by
      linarith only [hs]
    apply (hD.congr_deriv hCoef).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
    exact he (Ioo_subset_Ico_self hy)

variable {nx ny : ℕ}

local notation "ι" => Fin nx ⊕ Fin ny

/-- The literal opposite unequal (18) block with its closed absorbing-right starts.
The C entry is expressed by the equivalent normalized dual derivative. -/
def absorbingRightBlockRows (rank : Matrix (Fin nx) (Fin ny) ℝ) (z : ι → I)
    (i : ι) (t x : ℝ) (j : ι) : ℝ :=
  closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t (fun _ => x)
    (fun k => (z k).val) i j

/-- Integrate the absorbing-right block against a signed terminal test. -/
def absorbingRightProductBlockTest (μ : Measure (ι → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (ι → ℝ) → ℝ) (t : ℝ) (w : ι → ℝ) : ℝ :=
  closedProductBlockTest μ rank P₀ F₀ C₀ D₀ mhat f t w


local notation "actualRows" => absorbingRightBlockRows X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
set_option maxHeartbeats 2600000 in
/-- A physical compact chart for the actual four entries, including the
absorbing primal right start and the reflecting dual right start. The upper
row derivative is proportional to the bottom row at every moving contact,
even when the contact and the physical wall coincide. -/
theorem exists_absorbingRightBlock_joint_row_jets (rank : Matrix (Fin nx) (Fin ny) ℝ) (n : ℕ) :
    ∃ O : Set ℝ, IsOpen O ∧ Icc (W.cutoff n) wall ⊆ O ∧
      ∃ K : (ι → I) → ι → ℝ → ℝ → ι → ℝ,
        (∀ z i j t x, 0 < t → x ∈ Icc (W.cutoff n) wall →
          K z i t x j = actualRows rank z i t x j) ∧
        ∃ J : ∀ i j, C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ O) (fun z t x => K z i t x j),
          (∀ z i j t x, 0 < t → x ∈ Icc (W.cutoff n) wall →
            ((J i j).jets z).time t x =
              a x * ((J i j).jets z).hessian t x 1 1 +
              (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => d) i) x *
                ((J i j).jets z).space t x 1) ∧
          (∀ z (i : Fin nx) (j : Fin ny) k t x, 0 < t → x ∈ Icc (W.cutoff n) wall →
            ((J (.inl i) k).jets z).space t x 1 = -(mhat x) * K z (.inr j) t x k) ∧
          (∀ z (j : Fin ny) k t, 0 < t → ((J (.inr j) k).jets z).space t wall 1 = 0) := by
  obtain ⟨m,_,hOpen⟩ := exists_oneWallRegularExtendedInterval_contains_chart W n
  let O := oneWallRegularExtendedInterval false wall (W.cutoff m)
  let S := Ioi (0 : ℝ) ×ˢ O
  have hO : IsOpen O := isOpen_Ioo
  have hChart : Icc (W.cutoff n) wall ⊆ O := hOpen
  have hcut (x : ℝ) (hx : x ∈ Icc (W.cutoff n) wall) : x ∈ Ioc (W.cutoff m) wall :=
    ⟨(hChart hx).1,hx.2⟩
  have hcm (x : ℝ) (hx : x ∈ Icc (W.cutoff n) wall) : x ∈ Icc (W.lower m) (W.upper m) :=
    ⟨(hcut x hx).1.le,hx.2⟩
  obtain ⟨A,hA,JA,hAP,_⟩ := exists_regularAbsorbingRight_AEntry_closed_backward_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd m
  obtain ⟨U,hU,JU,hUP,hUW⟩ := exists_regularAbsorbingRight_absorbedCDF_closed_backward_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd m
  obtain ⟨C,_,hC,allJC⟩ := exists_regularAbsorbingRight_CEntry_closed_jets_of_normalized_D
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd D
  obtain ⟨JC,hCP,hCW⟩ := allJC m
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  let Dactual := oneWallReflectedDEntry Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  obtain ⟨JD,hDP,hDW⟩ := Dactual.regular_jets m
  let fold := oneWallRegularArgument false wall
  let Cc (z : I) (t x : ℝ) := C z t (fold x)
  let Dc (z : I) (t x : ℝ) := D₀ t (fold x) z.val
  have hm : Continuous (fun z : I => mhat z.val) :=
    (R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)
  let Bc (shift : ℝ) (z : I) (t x : ℝ) := mhat z.val * (U z t x-shift)
  let JB (shift : ℝ) : C12JointFamilyOn S (Bc shift) := JU.scalarAffine_terminal _ hm shift
  have hBP (shift : ℝ) (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ)
      (hx : x ∈ Icc (W.lower m) (W.upper m)) :
      ((JB shift).jets z).time t x = a x * ((JB shift).jets z).hessian t x 1 1 +
        b x * ((JB shift).jets z).space t x 1 := by
    simp only [JB,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hUP z t ht x hx]
    ring
  have hUphys (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ)
      (hx : x ∈ Icc (W.cutoff n) wall) : U z t x = F₀ t x z.val := by
    exact hU z t ht (hcm x hx)
  have hCphys (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ)
      (hx : x ∈ Icc (W.cutoff n) wall) : Cc z t x = C₀ t x z.val := by
    unfold Cc fold
    rw [oneWallRegularArgument_eq_self_on_chart W m (hcm x hx)]
    exact (hC z t ht x (W.chart_subset_state m (hcm x hx))).deriv.symm
  have hDphys (z : I) (t x : ℝ) (hx : x ∈ Icc (W.cutoff n) wall) :
      Dc z t x = D₀ t x z.val := by
    unfold Dc fold
    rw [oneWallRegularArgument_eq_self_on_chart W m (hcm x hx)]
  let K : (ι → I) → ι → ℝ → ℝ → ι → ℝ
    | z,.inl _,t,x,.inl j => A (z (.inl j)) t x
    | z,.inl i,t,x,.inr j => Bc (rank i j) (z (.inr j)) t x
    | z,.inr _,t,x,.inl j => Cc (z (.inl j)) t x
    | z,.inr _,t,x,.inr j => Dc (z (.inr j)) t x
  let J (i j : ι) : C12JointFamilyOn S (fun z t x => K z i t x j) :=
    match i,j with
    | .inl _,.inl j => JA.comp_terminal (fun (z : ι → I) => z (.inl j)) (continuous_apply _)
    | .inl i,.inr j => (JB (rank i j)).comp_terminal (fun (z : ι → I) => z (.inr j)) (continuous_apply _)
    | .inr _,.inl j => JC.comp_terminal (fun (z : ι → I) => z (.inl j)) (continuous_apply _)
    | .inr _,.inr j => JD.comp_terminal (fun (z : ι → I) => z (.inr j)) (continuous_apply _)
  have hVal (z : ι → I) (i j : ι) (t x : ℝ) (ht : 0 < t) (hx : x ∈ Icc (W.cutoff n) wall) :
      K z i t x j = actualRows rank z i t x j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hA _ t ht (hcm x hx)
      | inr j =>
        change mhat _ * (U _ t x - rank i j) = mhat _ * (F₀ t x _ - rank i j)
        rw [hUphys _ t ht x hx]
    | inr i =>
      cases j with
      | inl j => exact hCphys _ t ht x hx
      | inr j => exact hDphys _ t x hx
  refine ⟨O,hO,hChart,K,hVal,J,?_,?_,?_⟩
  · intro z i j t x ht hx
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hAP _ t ht x (hcm x hx)
      | inr j => exact hBP (rank i j) _ t ht x (hcm x hx)
    | inr i =>
      cases j with
      | inl j => exact hCP _ t ht x (hcm x hx)
      | inr j => exact hDP _ t ht x (hcm x hx)
  · intro z i j k t x ht hx
    rw [hVal z (.inr j) k t x ht hx]
    have hxS : (t,x) ∈ S := ⟨ht,hChart hx⟩
    cases k with
    | inl k =>
      have hDer := (JA.jets (z (.inl k))).scalar_hasDerivAt_space hxS
      exact hDer.unique (absorbingRight_A_slope X Y G R R' D D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht _ m (hcut x hx) _
        hDer.differentiableAt (hA _ t ht))
    | inr k =>
      have hDer := ((JB (rank i k)).jets (z (.inr k))).scalar_hasDerivAt_space hxS
      have hB : EqOn (Bc (rank i k) (z (.inr k)) t)
          (fun y => mhat (z (.inr k)).val *
            (X.absorbedRealCDF t.toNNReal y (z (.inr k)).val-rank i k))
          (Ico (W.cutoff m) wall) := by
        intro y hy
        change mhat _ * (U _ t y-rank i k) = _
        rw [hU _ t ht (Ico_subset_Icc_self hy)]
      exact hDer.unique (absorbingRight_B_slope X Y G R R' D D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht _ m (hcut x hx) _
        _ hDer.differentiableAt hB)
  · intro z j k t ht
    cases k with
    | inl k => exact hCW _ t ht
    | inr k => exact hDW _ t ht

end Entries
end InterlacingDiffusions.Stochastic.ScalarStartLaw
