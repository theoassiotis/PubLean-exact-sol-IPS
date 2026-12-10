module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightCDEntries

/-! Actual inward upper-row derivatives at the right wall at the regular absorbing wall. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 550000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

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
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k

local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- The actual A derivative at the absorbing primal wall is minus the
wall speed factor times the actual C entry of the reflecting dual. -/
theorem regularAbsorbingRight_AEntry_inwardDerivative_eq_C
    {t : ℝ≥0} (ht : 0 < t) (z : I) :
    ∃ C : ℝ,
      HasDerivAt (fun w => phat t u v wall w / mhat w) C z.val ∧
      HasDerivWithinAt (fun x => actualLifetimeRegularDensity X R hNull hc hk t x z.val)
        (-(mhat wall)*C) (Iic wall) wall := by
  have hSide (x : ℝ) (hx : x ∈ I) : x < wall :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
  have hClosure : wall ∈ closure I := by
    apply closure_mono (W.inside 0)
    change wall ∈ closure (Ico (W.cutoff 0) wall)
    rw [closure_Ico (W.wall_gap 0).ne]
    exact ⟨(W.wall_gap 0).le,le_rfl⟩
  have hb : LipschitzOnWith L (fun w => deriv a w-b w) I :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy => by
      have hdx : d x = deriv a x-b x := hd hx
      have hdy : d y = deriv a y-b y := hd hy
      rw [← hdx,← hdy]
      exact hbd.dist_le_mul x hx y hy)
  obtain ⟨_,C,hC,hCont,_,hInward⟩ :=
    actualLifetimeRegularDensityReal_CContinuation_inwardFlux_regularAbsorbingRight X R D
      hClosure hSide hNull hc hk q₀ hN L hb hρ hNoise (NNReal.coe_pos.mpr ht) z
  have hCexact : EqOn C (fun y => diffusionTerminalC
      (actualLifetimeRegularDensity X R hNull hc hk t) mhat y z.val) I := by
    intro y hy
    rw [hC hy]
    unfold diffusionTerminalC scalarBlockCEntry actualLifetimeRegularDensityReal
    simp only [Real.toNNReal_coe]
  have hCnormal := regularAbsorbingRight_hasDerivAt_wall_normalized_D_eq_C X Y G R R' D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hN hClosure ht z C hCexact hCont
  refine ⟨C wall,hCnormal,?_⟩
  simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using hInward

include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- Every continuous physical continuation of the actual B row has an
inward derivative equal to minus the wall factor times the D entry
with its actual wall start. The fixed rank shift disappears. -/
theorem regularAbsorbingRight_BEntry_inwardDerivative_eq_D
    {t : ℝ≥0} (ht : 0 < t) (z : I) (n : ℕ) (shift : ℝ)
    (V : ℝ → ℝ)
    (hV : EqOn V (fun x => mhat z.val * (X.absorbedRealCDF t x z.val-shift)) (Ico (W.cutoff n) wall))
    (hCont : ContinuousWithinAt V (Iic wall) wall) :
    HasDerivWithinAt V (-(mhat wall)*phat t u v wall z.val) (Iic wall) wall := by
  let O := Ioo (W.cutoff n) wall
  have hOI : O ⊆ I := fun _ hx => W.inside n (Ioo_subset_Ico_self hx)
  have hNear : O ∈ 𝓝[<] wall := Ioo_mem_nhdsLT (W.wall_gap n)
  have hLeO : 𝓝[<] wall ≤ 𝓝[O] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear)
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  have hDerivative (x : ℝ) (hx : x ∈ O) :
      HasDerivAt V (-(mhat x)*phat t u v x z.val) x := by
    have hs := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEndD ht z ⟨x,hOI hx⟩
    let hScale := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
    change phat t u v z.val x * scalarSpeedDensity a d c kd z.val =
      phat t u v x z.val * scalarSpeedDensity a d c kd x at hs
    rw [hScale z.property,hScale (hOI hx)] at hs
    have hMul : mhat z.val * phat t u v z.val x = mhat x * phat t u v x z.val := by
      rwa [mul_comm (mhat z.val),mul_comm (mhat x)]
    have h := (((regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN ht ⟨x,hOI hx⟩ z).sub_const shift).const_mul (mhat z.val))
    have h' : HasDerivAt (fun y => mhat z.val * (X.absorbedRealCDF t y z.val-shift))
        (-(mhat x)*phat t u v x z.val) x := by
      simpa only [mul_neg,neg_mul,hMul] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hV (Ioo_subset_Ico_self hy)
  obtain ⟨j,hj⟩ := W.covers c hc
  have hcJ : c ∈ Icc (W.cutoff j) wall :=
    ⟨(show W.cutoff j < c from hj).le,
      (W.strict_side_of_mem R.ordConnected D.endpoint_outside hc).le⟩
  have hScale := (ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint R false (W.wall_gap j)
    D (W.chart_subset j) hcJ hk).1
  let hDens := oneWallReflectedDEntry Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  let e (x : ℝ) : ℝ × ℝ × ℝ := ((t : ℝ),x,z.val)
  have he : Continuous e := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hDcont : ContinuousWithinAt (fun x => phat t u v x z.val) (insert wall I) wall := by
    have heM : MapsTo e (insert wall I) (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) :=
      fun _ hx => ⟨NNReal.coe_pos.mpr ht,hx,z.property⟩
    have hh := hDens.continuous.comp (f := e) he.continuousOn heM wall (mem_insert wall I)
    simpa only [Function.comp_def,e,Real.toNNReal_coe,hDens,oneWallReflectedDEntry] using hh
  have hProduct : Tendsto (fun x => -(mhat x)*phat t u v x z.val) (𝓝[<] wall)
      (𝓝 (-(mhat wall)*phat t u v wall z.val)) :=
    (hScale.neg.mono_left (hLeO.trans (nhdsWithin_mono _ hOI))).mul
      (hDcont.tendsto.mono_left (hLeO.trans (nhdsWithin_mono _ (hOI.trans (subset_insert _ _)))))
  have hl : Tendsto (deriv V) (𝓝[<] wall) (𝓝 (-(mhat wall)*phat t u v wall z.val)) := by
    apply hProduct.congr'
    filter_upwards [hNear] with x hx
    exact (hDerivative x hx).deriv.symm
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => (hDerivative x hx).differentiableAt.differentiableWithinAt)
    (hCont.mono (fun _ hx => hx.2.le)) hNear hl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
