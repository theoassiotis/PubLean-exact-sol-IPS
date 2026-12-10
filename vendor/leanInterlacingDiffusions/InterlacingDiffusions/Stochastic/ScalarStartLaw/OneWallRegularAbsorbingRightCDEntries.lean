module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightCTrace
public import InterlacingDiffusions.Analysis.ScalarCDFMixedFlux
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual right-regular one-wall C and D rows. The physical C value
is identified as the terminal derivative of the same normalized actual
reflected D density, and its inward derivative vanishes. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

/-- Small local Lipschitz error transfers a derivative across a converging
family while avoiding the derivative of a vector-valued Riesz row. -/
private theorem hasDerivAt_of_localLipschitzDifference
    {α : Type*} {ℓ : Filter α} [ℓ.NeBot] {z C₀ : ℝ}
    {J : Set ℝ} (hJ : J ∈ 𝓝 z) (P₀ : ℝ → ℝ) (P : α → ℝ → ℝ) (C : α → ℝ)
    (hC : Tendsto C ℓ (𝓝 C₀)) (hD : ∀ y, HasDerivAt (P y) (C y) z)
    (hLip : ∀ ε > 0, ∀ᶠ y in ℓ, ∀ r ∈ J,
      ‖(P₀ r-P y r)-(P₀ z-P y z)‖ ≤ ε*‖r-z‖) :
    HasDerivAt P₀ C₀ z := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨y,hC',hLip'⟩ := ((Metric.tendsto_nhds.mp hC _ h3).and (hLip _ h3)).exists
  have hV := Metric.tendsto_nhds.mp (hD y).tendsto_slope _ h3
  have hz' : ∀ᶠ r in 𝓝[≠] z, r ≠ z := self_mem_nhdsWithin
  have hJ' : ∀ᶠ r in 𝓝[≠] z, r ∈ J := nhdsWithin_le_nhds hJ
  filter_upwards [hV,hJ',hz'] with r hr hJr hrz
  have he : slope P₀ z r - slope (P y) z r = ((P₀ r-P y r)-(P₀ z-P y z))/(r-z) := by
    simp only [slope_def_field]
    ring
  have hErr : dist (slope P₀ z r) (slope (P y) z r) ≤ ε/3 := by
    rw [Real.dist_eq,he,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hrz))).2
      (by simpa only [Real.norm_eq_abs] using hLip' r hJr)
  calc
    dist (slope P₀ z r) C₀ ≤ dist (slope P₀ z r) (slope (P y) z r) + dist (slope (P y) z r) C₀ :=
      dist_triangle _ _ _
    _ ≤ dist (slope P₀ z r) (slope (P y) z r) +
        (dist (slope (P y) z r) (C y) + dist (C y) C₀) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε := by linarith

section FromPrimal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "kd" => (1/(a c*k))
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "phat" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include R hd hc hk in
/-- The actual extension of the dual drift to the reflecting wall leaves
its interior speed density equal to the original primal scale. -/
theorem regularAbsorbingRight_dual_speedDensity_eq_scaleDensity :
    EqOn (scalarSpeedDensity a d c kd) mhat I := by
  intro x hx
  have hi : (∫ y in c..x, d y / a y) = ∫ y in c..x, (deriv a y-b y)/a y := by
    apply intervalIntegral.integral_congr
    intro y hy
    change d y / a y = (deriv a y-b y)/a y
    rw [hd (R.ordConnected.uIcc_subset hc hx hy)]
  unfold scalarSpeedDensity
  change 1 / (a x * scalarScaleDensity a d c kd x) = mhat x
  have hScale : scalarScaleDensity a d c kd x =
      scalarScaleDensity a (fun r => deriv a r-b r) c kd x := by
    simp only [scalarScaleDensity,hi]
  rw [hScale]
  exact R.dual_speedDensity hc hx hk

include R R' hd hc hk q₀ hN in
/-- The opposite nonregular test transfers to the literal extended dual
coefficients with the compatible scale multiplier. -/
theorem regularAbsorbingRight_dual_opposite_nonregular :
    scalarFellerLowerSigma a d I c kd q₀.val = ⊤ ∨
      scalarFellerLowerN a d I c kd q₀.val = ⊤ :=
  Or.inl (regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false) R R' hd hc hk q₀ hN)

include G hd q₀ huv hN in
/-- The original primal CDF has the exact inward-side interior start
derivative furnished by the same reflecting dual D entry. -/
theorem regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun z => X.absorbedRealCDF t z y.val) (-phat t u v y.val x.val) x.val := by
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  have h := (Y.absorbedRealCDF_terminal_deriv_insertWall G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD ht (mem_insert_of_mem wall y.property) x).const_sub 1
  apply h.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds x.property] with s hs
  exact regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk
    q₀ hN ht ⟨s,hs⟩ y

include G hd q₀ huv hN in
/-- Both lower rows use the same actual dual kernel and the original
primal scale normalization. For interior starts the C entry is exactly
the terminal derivative of the normalized D entry. -/
theorem regularAbsorbingRight_hasDerivAt_normalized_D_eq_C
    {t : ℝ≥0} (ht : 0 < t) (y z : I) :
    HasDerivAt (fun u' => phat t u v y.val u' / mhat u')
      (diffusionTerminalC (p t) mhat y.val z.val) z.val := by
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  have hm := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
  apply hasDerivAt_normalized_dual_C_of_cumulative R.isOpen R.ordConnected R.isOpen
    (X.absorbedRealCDF t) (p t) (phat t u v) (fun y z => deriv (fun r => p t r z) y) mhat
  · intro z hz y hy
    exact actual_absorbedCDF_terminal_deriv X R hNull hc hk ht ⟨y,hy⟩ ⟨z,hz⟩
  · intro z hz y hy
    exact regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN ht ⟨y,hy⟩ ⟨z,hz⟩
  · intro z hz y hy
    exact (actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk ht hy ⟨z,hz⟩).hasDerivAt
  · exact actualLifetimeRegularDensity_continuousOn_pair X R hNull hc hk ht
  · exact actualLifetimeRegularDensity_start_deriv_continuousOn_pair X R hNull hc hk ht
  · exact z.property
  · exact y.property
  · exact (scalarScaleDensity_pos a b c hk y.val).ne'
  · exact fun r _ => (scalarScaleDensity_pos a b c hk r).ne'
  · intro r hr
    rw [← hm hr,← hm y.property]
    exact averagedDensity_speed_symmetry Y G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEndD ht ⟨r,hr⟩ y
include G hd q₀ huv hN in
/-- The wall value of the source C continuation is also the terminal
flux of the same normalized actual dual D entry from its wall start. -/
theorem regularAbsorbingRight_hasDerivAt_wall_normalized_D_eq_C
    (hWall : wall ∈ closure I) {t : ℝ≥0} (ht : 0 < t) (z : I) (C : ℝ → ℝ)
    (hC : EqOn C (fun y => diffusionTerminalC (p t) mhat y z.val) I)
    (hContC : ContinuousWithinAt C I wall) :
    HasDerivAt (fun u' => phat t u v wall u' / mhat u') (C wall) z.val := by
  let ℓ := scalarEndpointStartFilter I (wall : EReal)
  have hMap : Filter.map (fun y : I => y.val) ℓ = 𝓝[I] wall :=
    map_val_scalarEndpointStartFilter_coe wall
  have hl : NeBot (Filter.map (fun y : I => y.val) ℓ) := by
    rw [hMap]
    exact mem_closure_iff_nhdsWithin_neBot.mp hWall
  let : NeBot ℓ := (map_neBot_iff _).mp hl
  have hC0 : Tendsto (fun y : I => C y.val) ℓ (𝓝 (C wall)) := by
    apply tendsto_map'_iff.mp
    rw [hMap]
    exact hContC.tendsto
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  have hm := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
  obtain ⟨q,hq,hCont⟩ := Y.exists_realTimeKernel_rieszRows G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  obtain ⟨n,hn⟩ := W.covers z.val z.property
  let J := I ∩ Icc (W.lower n) (W.upper n)
  have hJn : Icc (W.lower n) (W.upper n) ∈ 𝓝 z.val := Icc_mem_nhds
    hn (W.strict_side_of_mem R.ordConnected D'.endpoint_outside z.property)
  have hJ : J ∈ 𝓝 z.val := inter_mem (R.isOpen.mem_nhds z.property) hJn
  have hzJ : z.val ∈ Icc (W.lower n) (W.upper n) := mem_of_mem_nhds hJn
  obtain ⟨M,hM⟩ := oneWallRightRieszRows_lipschitzOn_chart Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD hs n (q s) (hq hs)
  have hqWall : Tendsto (fun y : I => q s y.val) ℓ (𝓝 (q s wall)) := by
    apply tendsto_map'_iff.mp
    rw [hMap]
    exact (((hCont hs) wall (mem_insert wall I)).mono (subset_insert wall I)).tendsto
  have hqClose : Tendsto (fun y : I => (M : ℝ)*‖q s wall-q s y.val‖) ℓ (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (((tendsto_const_nhds (x := q s wall)).sub hqWall).norm.const_mul (M : ℝ))
  let F (y r : ℝ) := phat t u v y r / mhat r
  have hRiesz (y : ℝ) (hy : y ∈ insert wall I) (r : ℝ) (hr : r ∈ I) :
      F y r = (inner ℂ (q s y) (q s r)).re := by
    unfold F
    rw [Y.averagedDensity_eq_halfTimeRiesz G R' D' hNull hc hkd L hbd hρ hNoise
      q₀ u v huv hEndD q hq hCont ht hy hr,hm hr]
    field_simp [(scalarScaleDensity_pos a b c hk r).ne']
    rfl
  apply hasDerivAt_of_localLipschitzDifference hJ (F wall) (fun y : I => F y.val) (fun y => C y.val) hC0
  · intro y
    rw [hC y.property]
    exact regularAbsorbingRight_hasDerivAt_normalized_D_eq_C X Y G R R' D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN ht y z
  · intro ε hε
    filter_upwards [hqClose (Iio_mem_nhds hε)] with y hy r hr
    let d := q s wall-q s y.val
    have hDiff : ‖q s r-q s z.val‖ ≤ (M : ℝ)*‖r-z.val‖ := by
      simpa only [dist_eq_norm] using hM.dist_le_mul r hr.2 z.val hzJ
    have hEq : (F wall r-F y.val r)-(F wall z.val-F y.val z.val) =
        (inner ℂ d (q s r-q s z.val)).re := by
      rw [hRiesz wall (mem_insert wall I) r hr.1,
        hRiesz y.val (mem_insert_of_mem wall y.property) r hr.1,
        hRiesz wall (mem_insert wall I) z.val z.property,
        hRiesz y.val (mem_insert_of_mem wall y.property) z.val z.property,
        ← Complex.sub_re,← inner_sub_left,← Complex.sub_re,← inner_sub_left,
        ← Complex.sub_re,← inner_sub_right]
    rw [hEq,Real.norm_eq_abs]
    calc
      _ ≤ ‖inner ℂ d (q s r-q s z.val)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖d‖*‖q s r-q s z.val‖ := norm_inner_le_norm _ _
      _ ≤ ‖d‖*((M : ℝ)*‖r-z.val‖) := mul_le_mul_of_nonneg_left hDiff (norm_nonneg d)
      _ = ((M : ℝ)*‖d‖)*‖r-z.val‖ := by ring
      _ ≤ ε*‖r-z.val‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

end FromPrimal

section SourceLowerRows
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, z < wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk

include D hWall hSide q₀ hN hb hρ hNoise in
/-- The actual lower C and D data for (10)–(11) with a single
regular absorbing primal right endpoint. The D density keeps the same
reflecting-dual kernel at the wall and in the interior, while the C
flux uses the actual primal density with the same scale factor. -/
theorem exists_regularAbsorbingRight_lowerBlockEntries :
    ∃ (d : ℝ → ℝ), EqOn d (fun z => deriv a z-b z) I ∧
    ∃ (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
      (hbd : LipschitzOnWith L d I) (W : ScalarOneWallExhaustion I false wall)
      (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
      (A : OneWallReflectedDEntry a d W (Y.realTimeKernel hNull Rd Dd L hbd hρ hNoise)),
      EqOn (scalarSpeedDensity a d c (1/(a c*k))) mhat I ∧
      (∀ t : ℝ≥0, 0 < t → ∀ x y : I,
        HasDerivAt (fun z => X.absorbedRealCDF t z y.val) (-A.density t y.val x.val) x.val) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ y z : I, HasDerivAt (fun u => A.density t y.val u / mhat u)
        (diffusionTerminalC (p t) mhat y.val z.val) z.val) ∧
      (∀ t : ℝ, 0 < t → ∀ z : I,
        ∃ C : ℝ → ℝ, EqOn C (fun y => diffusionTerminalC (p t.toNNReal) mhat y z.val) I ∧
          ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Iic wall) wall ∧
          HasDerivWithinAt (fun y => p t.toNNReal y z.val) (-(mhat wall)*C wall) (Iic wall) wall ∧
          HasDerivAt (fun u => A.density t.toNNReal wall u / mhat u) (C wall) z.val) := by
  have hside (x : ℝ) (hx : x ∈ I) : if false then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I false wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hB) (hBa := hBa) (hind := hind) hNull Rd Dd L hbd hρ hNoise hWall hside
  let G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind :=
    (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind (fun N _ => hNull N) Rd.dual hc E).some
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R Rd hd hc hk q₀ hN
  obtain ⟨l,r,hl,hr,hlr⟩ := scalar_open_interval_margin R.isOpen hc
  let u : I := ⟨c,hc⟩
  let v : I := ⟨r,hlr ⟨(hl.trans hr).le,le_rfl⟩⟩
  have huv : u.val < v.val := hr
  let A := oneWallReflectedDEntry Y G Rd Dd hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  refine ⟨d,hd,Rd,Dd,hbd,W,Y,A,regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk,?_,?_,?_⟩
  · intro t ht x y
    exact regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R Rd Dd hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hN ht x y
  · intro t ht y z
    exact regularAbsorbingRight_hasDerivAt_normalized_D_eq_C X Y G R Rd Dd hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN ht y z
  · intro t ht z
    obtain ⟨_,C,hC,hCont,hNeum,hInward⟩ :=
      actualLifetimeRegularDensityReal_CContinuation_inwardFlux_regularAbsorbingRight
        X R D hWall hSide hNull hc hk q₀ hN L hb hρ hNoise ht z
    have hEq : EqOn C (fun y => diffusionTerminalC (p t.toNNReal) mhat y z.val) I := by
      intro y hy
      rw [hC hy]
      unfold diffusionTerminalC scalarBlockCEntry actualLifetimeRegularDensityReal
      ring
    refine ⟨C,hEq,hCont,hNeum,hInward,?_⟩
    exact regularAbsorbingRight_hasDerivAt_wall_normalized_D_eq_C X Y G R Rd Dd hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN hWall (Real.toNNReal_pos.mpr ht) z C hEq hCont
end SourceLowerRows

end InterlacingDiffusions.Stochastic.ScalarStartLaw
