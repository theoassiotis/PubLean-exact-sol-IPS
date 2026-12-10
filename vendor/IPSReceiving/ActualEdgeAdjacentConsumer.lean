import CanonicalNewtonInputsConsumer
import ExactSolIPS.ReflectedPsiRepresentation
import ExactSolIPS.EntranceFeller
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeFaces
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarFlux

/-! Adjacent primitive identity (42) and polynomially weighted first starting derivatives
for actual lifetime transition densities at interlacing-diffusions commit 805af032. -/

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology Interval

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The derivative of the quadratic diffusion coefficient is precisely the
difference of the predecessor and successor affine drifts. -/
theorem Coefficients.adjacent_drift_deriv_a (C : Coefficients) (N j : ℕ) :
    (C.atLevel N j).b = fun z => deriv C.a z + (C.atLevel N (j+1)).b z := by
  funext z
  have h : HasDerivAt C.a (C.a₂ * (2*z) + C.a₁) z := by
    change HasDerivAt (fun u : ℝ => C.a₂ * u^2 + C.a₁ * u + C.a₀) _ z
    simpa using!
      (((((hasDerivAt_id z).pow 2).const_mul C.a₂).add ((hasDerivAt_id z).const_mul C.a₁)).add_const C.a₀)
  rw [h.deriv]
  simp only [Coefficients.atLevel, Coefficients.b, Nat.cast_add, Nat.cast_one]
  ring

theorem Coefficients.adjacent_drift_deriv (C : Coefficients) (N j : ℕ) (z : ℝ) :
    deriv (C.atLevel N (j+1)).b z = C.c N j := by
  let D := C.atLevel N (j+1)
  have h : HasDerivAt D.b D.b₁ z := by
    change HasDerivAt (fun u : ℝ => D.b₁ * u + D.b₀) _ z
    simpa using! (((hasDerivAt_id z).const_mul D.b₁).add_const D.b₀)
  rw [h.deriv]
  simp only [D, Coefficients.atLevel, Coefficients.c, Nat.cast_add, Nat.cast_one]
  ring

/-- Both Σ-tests are independent of the choice and normalization of
the scale and speed anchor, for a fixed interior splitting point. -/
theorem fellerSigma_reanchor (I : Interval) (C : Coefficients)
    (hPos : ∀ z ∈ I.carrier, 0 < C.a z) {c v : ℝ} (hc : c ∈ I.carrier) (hv : v ∈ I.carrier)
    {s : ℝ} (hs : 0 < s) :
    scalarFellerLowerSigma C.a C.b I.carrier c s v = fellerSigma I C v End.lower ∧
      scalarFellerUpperSigma C.a C.b I.carrier c s v = fellerSigma I C v End.upper := by
  let R := scalarRegularOfPositive I C hPos
  let d := scalarScaleDensity C.a C.b c s v
  have hd : 0 < d := scalarScaleDensity_pos _ _ _ hs _
  have hScale (z : ℝ) (hz : z ∈ I.carrier) :
      scalarScaleDensity C.a C.b c s z = d * scalarScaleDensity C.a C.b v 1 z := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((R.ratio_continuousOn.mono (R.ordConnected.uIcc_subset hc hv)).intervalIntegrable (μ := volume))
      ((R.ratio_continuousOn.mono (R.ordConnected.uIcc_subset hv hz)).intervalIntegrable (μ := volume))
    simp only [d, scalarScaleDensity, ← h, neg_add, Real.exp_add, one_mul]
    ring
  have hSpeed (z : ℝ) (hz : z ∈ I.carrier) :
      scalarSpeedDensity C.a C.b c s z = d⁻¹ * scalarSpeedDensity C.a C.b v 1 z := by
    rw [scalarSpeedDensity, hScale z hz, scalarSpeedDensity]
    simp [one_div, mul_comm, mul_left_comm]
  have hDiff (z w : ℝ) (hz : z ∈ I.carrier) (hw : w ∈ I.carrier) :
      scalarSpeedPrimitive C.a C.b c s z - scalarSpeedPrimitive C.a C.b c s w =
      d⁻¹ * (scalarSpeedPrimitive C.a C.b v 1 z - scalarSpeedPrimitive C.a C.b v 1 w) := by
    rw [R.speedPrimitive_sub hc hs hz hw, R.speedPrimitive_sub hv one_pos hz hw,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    exact hSpeed u (R.ordConnected.uIcc_subset hw hz hu)
  constructor
  · rw [← lowerSigma_eq_paper I C hPos hv]
    unfold scalarFellerLowerSigma scalarFellerSigma
    apply setLIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Iic)
    intro z hz
    dsimp only
    rw [hDiff v z hv hz.1, hScale z hz.1]
    congr 1
    field_simp [hd.ne']
  · rw [← upperSigma_eq_paper I C hPos hv]
    unfold scalarFellerUpperSigma scalarFellerIntegrand
    apply setLIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Ici)
    intro z hz
    dsimp only
    rw [hDiff z v hz.1 hv, hScale z hz.1]
    congr 1
    field_simp [hd.ne']

private theorem leftIntegral_one_eq_integral_Iic (I : Interval) (f : ℝ → ℝ) (y : ℝ) :
    leftIntegral I 1 f y = ∫ z in I.carrier ∩ Iic y, f z := by
  rw [leftIntegral_one_eq_ite]
  change (∫ z in I.carrier, (Iio y).indicator f z) = _
  rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    Measure.restrict_restrict measurableSet_Iic, inter_comm]



theorem ScalarTransitions.integrableOn_density_of_probability {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    IntegrableOn (p.density t x) I.carrier volume := by
  let ν := volume.restrict I.carrier
  have hM : ContinuousOn (p.density t x) I.carrier :=
    (p.smooth t ht).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
  have hρ : AEMeasurable (fun z => ENNReal.ofReal (p.density t x z)) ν :=
    (hM.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hp := p.densityFormula t.toNNReal (Real.toNNReal_pos.mpr ht) x hx
  rw [Real.coe_toNNReal t ht.le] at hp
  let := p.transitionProbability t.toNNReal x hx
  have hfin : (∫⁻ z, ENNReal.ofReal (p.density t x z) ∂ν) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← MeasureTheory.withDensity_apply _ MeasurableSet.univ, ← hp]
    exact measure_ne_top _ _
  apply (integrable_toReal_of_lintegral_ne_top hρ hfin).congr
  filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with z hz
  exact ENNReal.toReal_ofReal (p.nonnegative t ht x hx z hz)

/-- At a fixed interior start the derivative in that start is continuous in
the target. This supplies the measurability needed by dominated differentiation. -/
theorem ScalarTransitions.continuousOn_startDeriv {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ContinuousOn (fun z => deriv (fun u => p.density t u z) x) I.carrier := by
  let f := fun w : ℝ × ℝ => p.density t w.1 w.2
  let U := I.carrier ×ˢ I.carrier
  have hU : IsOpen U := I.isOpen_carrier.prod I.isOpen_carrier
  have hS : ContDiffOn ℝ (⊤ : ENat) f U := p.smooth t ht
  have hc := (hS.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply (g := fun _ => ((1,0) : ℝ × ℝ)) continuousOn_const
  apply (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hx,hz⟩)).congr
  intro z hz
  have hf := (hS.differentiableOn (by simp) (x,z) ⟨hx,hz⟩).differentiableAt (hU.mem_nhds ⟨hx,hz⟩)
  have he := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))
  exact he.deriv

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {anchor : ℝ}
  {E : ScalarInteriorExhaustion I.carrier anchor}

/-- Both start derivatives of the adjacent cumulative law, with the lower
strict cutoff and the upper closed tail in physical coordinates. -/
def ReflectedAdjacentCumulativeDerivatives (p : LevelTransitions I C N) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier, ∀ y ∈ I.carrier,
    HasDerivAt (fun u => leftIntegral I 1 (levelDensity p (j+1) t u) y)
      (-Real.exp (t*C.c N j) * levelDensity p j t x y) x ∧
    HasDerivAt (fun u => ∫ z in I.carrier ∩ Ici y, levelDensity p (j+1) t u z)
      (Real.exp (t*C.c N j) * levelDensity p j t x y) x

/-- Pointwise density versions and both cumulative derivatives follow from
equality of the actual one-time coordinate measures. Scale normalization and
the choice of exhaustion anchor may differ from the Feller splitting point. -/
theorem actualEdge_adjacentCumulative_of_coordinateLaw (h : Standing I C N)
    (p : LevelTransitions I C N)
    (H : ∀ i : Fin N, LifetimeScalarKernelFamily C.a (C.atLevel N (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U) (hAnchor : anchor ∈ I.carrier)
    {scale : ℝ} (hScale : 0 < scale)
    (hLaw : ∀ i : Fin N, ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t)) :
    ReflectedAdjacentCumulativeDerivatives p := by
  let d (i : Fin N) := (C.atLevel N (i.val+1)).b
  let regular (i : Fin N) : ScalarDiffusionRegularOn C.a (d i) I.carrier :=
    scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1
  let q i := actualLifetimeRegularDensity (H i) (regular i) hNull hAnchor hScale
  have hVersion (i : Fin N) (t : ℝ) (ht : 0 < t) (u z : ℝ) (hu : u ∈ I.carrier) (hz : z ∈ I.carrier) :
      (p i).density t u z = q i t.toNNReal u z := by
    simpa only [q, Real.coe_toNNReal t ht.le] using
      scalarDensity_eq_canonical_of_coordinateLaw (p i) (H i) (regular i) hNull hAnchor hScale
        (hLaw i) t.toNNReal (Real.toNNReal_pos.mpr ht) u z hu hz
  obtain ⟨v,hv,hs⟩ := h.2
  intro j hj hjN t ht x hx y hy
  let lo : Fin N := ⟨j-1, by omega⟩
  let hi : Fin N := ⟨j,hjN⟩
  have hlo : lo.val+1 = j := by dsimp [lo]; omega
  have hAdj : d lo = fun z => deriv C.a z + d hi z := by
    dsimp only [d]
    rw [hlo]
    exact C.adjacent_drift_deriv_a N j
  have hClass (e : End) : fellerSigma I (C.atLevel N (hi.val+1)) v e = ⊤ :=
    (hs hi e).elim And.left And.left
  obtain ⟨hL,hU⟩ := fellerSigma_reanchor I (C.atLevel N (hi.val+1)) h.1 hAnchor hv hScale
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular hB F hBa hind
    (fun U _ => hNull U) (regular hi).dual hAnchor E
  have hb : ContDiffOn ℝ 1 (d hi) I.carrier := by
    unfold d Coefficients.b
    fun_prop
  have hc (z : ℝ) (_ : z ∈ I.carrier) : deriv (d hi) z = C.c N j :=
    C.adjacent_drift_deriv N j z
  have hD := actualEdgeRank_pairCumulative hAdj (H hi) (H lo) G (regular hi) (regular lo)
    hNull hAnchor hScale hv (hL.trans (hClass .lower)) (hU.trans (hClass .upper))
    hb hc (Real.toNNReal_pos.mpr ht) (⟨x,hx⟩ : I.carrier) (⟨y,hy⟩ : I.carrier)
  have hLo : levelDensity p j = (p lo).density := by
    simp [levelDensity, le_of_lt hjN, show 0 < j by omega, lo]
  have hHi : levelDensity p (j+1) = (p hi).density := by simp [levelDensity, hjN, hi]
  change HasDerivAt (fun u => ∫ z in I.carrier ∩ Iic y, q hi t.toNNReal u z)
      (-Real.exp (C.c N j * (t.toNNReal : ℝ)) * q lo t.toNNReal x y) x ∧
    HasDerivAt (fun u => ∫ z in I.carrier ∩ Ici y, q hi t.toNNReal u z)
      (Real.exp (C.c N j * (t.toNNReal : ℝ)) * q lo t.toNNReal x y) x at hD
  rw [Real.coe_toNNReal t ht.le, mul_comm (C.c N j) t, ← hVersion lo t ht x y hx hy] at hD
  rw [hLo,hHi]
  constructor
  · apply hD.1.congr_of_eventuallyEq
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    rw [leftIntegral_one_eq_integral_Iic]
    exact setIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Iic)
      (fun z hz => hVersion hi t ht u z hu hz.1)
  · apply hD.2.congr_of_eventuallyEq
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    exact setIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Ici)
      (fun z hz => hVersion hi t ht u z hu hz.1)

/-- The size-two Karlin–McGregor sign as the literal pointwise inequality. -/
def ScalarTP2On (J : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ J, ∀ u ∈ J, x < u → ∀ z ∈ J, ∀ w ∈ J, z < w →
    f u z * f x w ≤ f x z * f u w

theorem scalarTP2On_of_km {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t : ℝ} (ht : 0 < t)
    (hKM : ∀ X : Fin 2 → ℝ, strictChamber I X →
      0 ≤ᵐ[chamberLebesgue I 2] scalarTransitionDeterminant p.density t X) :
    ScalarTP2On I.carrier (p.density t) := by
  intro x hx u hu hxu z hz w hw hzw
  have hCh (a b : ℝ) (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) (hab : a < b) :
      strictChamber I ![a,b] := by
    constructor
    · intro i; fin_cases i <;> assumption
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i; exact hab
  let X : Fin 2 → ℝ := ![x,u]
  let Y : Fin 2 → ℝ := ![z,w]
  let U := {v : Fin 2 → ℝ | strictChamber I v}
  let D := scalarTransitionDeterminant p.density t X
  have hZ : Y ∈ U := hCh z w hz hw hzw
  have hc (i j : Fin 2) : ContinuousOn (fun v : Fin 2 → ℝ => p.density t (X i) (v j)) U := by
    have hMap : MapsTo (fun v : Fin 2 → ℝ => (X i,v j)) U (I.carrier ×ˢ I.carrier) :=
      fun v hv => ⟨(hCh x u hx hu hxu).1 i,hv.1 j⟩
    exact (p.smooth t ht).continuousOn.comp (continuous_const.prodMk (continuous_apply j)).continuousOn hMap
  have hD : ContinuousOn D U := by
    change ContinuousOn (fun v : Fin 2 → ℝ => (Matrix.of (fun i j => p.density t (X i) (v j))).det) U
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hae : (fun v => max 0 (D v)) =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict U] D := by
    filter_upwards [hKM X (hCh x u hx hu hxu)] with v hv using max_eq_right hv
  have hh := Measure.eqOn_open_of_ae_eq hae (isOpen_strictChamber I 2) (continuousOn_const.sup hD) hD hZ
  have hpos := (le_max_left 0 (D Y)).trans (le_of_eq hh)
  simpa [D, X, Y, scalarTransitionDeterminant, Matrix.det_fin_two, sub_nonneg, mul_comm] using hpos

theorem ScalarTransitions.exists_pos_target {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ∃ w ∈ I.carrier, 0 < p.density t x w := by
  by_contra! h
  have he := p.densityFormula t.toNNReal (Real.toNNReal_pos.mpr ht) x hx
  rw [Real.coe_toNNReal t ht.le] at he
  let := p.transitionProbability t.toNNReal x hx
  have h0 : (fun w => ENNReal.ofReal (p.density t x w)) =ᵐ[volume.restrict I.carrier] 0 :=
    (ae_restrict_mem I.measurableSet_carrier).mono fun w hw => ENNReal.ofReal_eq_zero.mpr (h w hw)
  rw [withDensity_congr_ae h0, withDensity_zero] at he
  have hmass := congrArg (fun m : Measure ℝ => m univ) he
  simp [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ] at hmass

private theorem lowerExhaustion_lt {I : Interval} {c : ℝ} (E : ScalarInteriorExhaustion I.carrier c)
    {z : ℝ} (hz : z ∈ I.carrier) : ∀ᶠ n in atTop, E.lower n < z := by
  obtain ⟨n, hn, _⟩ := E.covers z hz
  exact (eventually_ge_atTop n).mono fun m hm => (E.lower_antitone hm).trans_lt hn

private theorem lowerExhaustion_mem {I : Interval} {c : ℝ} (E : ScalarInteriorExhaustion I.carrier c) (n : ℕ) :
    E.lower n ∈ I.carrier :=
  E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩

private theorem upperExhaustion_gt {I : Interval} {c : ℝ} (E : ScalarInteriorExhaustion I.carrier c)
    {z : ℝ} (hz : z ∈ I.carrier) : ∀ᶠ n in atTop, z < E.upper n := by
  obtain ⟨n, _, hn⟩ := E.covers z hz
  exact (eventually_ge_atTop n).mono fun m hm => hn.trans_le (E.upper_monotone hm)

private theorem upperExhaustion_mem {I : Interval} {c : ℝ} (E : ScalarInteriorExhaustion I.carrier c) (n : ℕ) :
    E.upper n ∈ I.carrier :=
  E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩

private theorem ScalarTransitions.start_differentiable {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t x z : ℝ} (ht : 0 < t) (hx : x ∈ I.carrier) (hz : z ∈ I.carrier) :
    DifferentiableAt ℝ (fun s => p.density t s z) x := by
  have hs : ContDiffOn ℝ (⊤ : ENat) (fun s => p.density t s z) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hu => ⟨hu,hz⟩)
  exact (hs.differentiableOn (by simp) x hx).differentiableAt (I.isOpen_carrier.mem_nhds hx)

/-- Differentiating a size-two minor at coincident starts orders the two
logarithmic derivatives without requiring strict positivity of every density entry. -/
theorem ScalarTP2On.start_minor {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t : ℝ} (ht : 0 < t) (hTP : ScalarTP2On I.carrier (p.density t))
    (x z w : ℝ) (hx : x ∈ I.carrier) (hz : z ∈ I.carrier) (hw : w ∈ I.carrier) (hzw : z ≤ w) :
    deriv (fun s => p.density t s z) x * p.density t x w ≤
      p.density t x z * deriv (fun s => p.density t s w) x := by
  rcases hzw.lt_or_eq with hlt | rfl
  · have hD := ((p.start_differentiable ht hx hw).hasDerivAt.const_mul (p.density t x z)).sub
      ((p.start_differentiable ht hx hz).hasDerivAt.mul_const (p.density t x w))
    have hLim := (hasDerivAt_iff_tendsto_slope_left_right.mp hD).2
    apply sub_nonneg.mp (ge_of_tendsto hLim ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (I.isOpen_carrier.mem_nhds hx)] with u hu hI
    rw [slope_def_field]
    apply div_nonneg _ (sub_nonneg.mpr (le_of_lt hu))
    simpa only [Pi.sub_apply, mul_comm (p.density t x z) (p.density t x w), sub_self, sub_zero] using
      sub_nonneg.mpr (hTP x hx u hI hu z hz w hw hlt)
  · exact le_of_eq (mul_comm _ _)

private theorem integrable_of_cover_of_upper_bound {μ : Measure ℝ} (s : ℕ → Set ℝ) (hs : AECover μ atTop s)
    (g b : ℝ → ℝ) (hg : ∀ n, IntegrableOn g (s n) μ) (hb : Integrable b μ)
    (hle : g ≤ᵐ[μ] b) {L : ℝ} (hlim : Tendsto (fun n => ∫ z in s n, g z ∂μ) atTop (𝓝 L)) :
    Integrable g μ := by
  have h := hs.integral_tendsto_of_countably_generated hb
  have hsub : Tendsto (fun n => ∫ z in s n, b z - g z ∂μ) atTop (𝓝 ((∫ z, b z ∂μ) - L)) := by
    simpa only [integral_sub hb.integrableOn (hg _)] using h.sub hlim
  have hc := hs.integrable_of_integral_tendsto_of_nonneg_ae _ (fun n => hb.integrableOn.sub (hg n))
    (hle.mono fun _ hle' => sub_nonneg.mpr hle') hsub
  simpa only [Pi.sub_apply, sub_sub_cancel] using! hb.sub hc

/-- A single positive target entry, the size-two minor sign, and convergence
of the signed endpoint fluxes imply absolute integrability of the start derivative. -/
theorem ScalarTransitions.integrableOn_startDeriv_of_flux {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {c : ℝ} (E : ScalarInteriorExhaustion I.carrier c)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ I.carrier) (hTP : ScalarTP2On I.carrier (p.density t))
    (hFlux : ∀ w ∈ I.carrier, ∃ l r : ℝ,
      Tendsto (fun n => ∫ z in E.lower n..w, deriv (fun u => p.density t u z) x) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ z in w..E.upper n, deriv (fun u => p.density t u z) x) atTop (𝓝 r)) :
    IntegrableOn (fun z => deriv (fun u => p.density t u z) x) I.carrier := by
  let g := fun z => deriv (fun u => p.density t u z) x
  let f := p.density t x
  obtain ⟨w,hw,hpw⟩ := p.exists_pos_target t ht x hx
  let k := g w / f w
  have hkw : k * f w = g w := div_mul_cancel₀ _ hpw.ne'
  have hL (z : ℝ) (hz : z ∈ I.carrier) (hzw : z ≤ w) : g z ≤ k * f z := by
    apply le_of_mul_le_mul_right (a := f w) _ hpw
    calc g z * f w ≤ f z * g w := hTP.start_minor p ht x z w hx hz hw hzw
         _ = (k * f z) * f w := by rw [← hkw]; ring
  have hU (z : ℝ) (hz : z ∈ I.carrier) (hzw : w ≤ z) : k * f z ≤ g z := by
    apply le_of_mul_le_mul_right (a := f w) _ hpw
    calc (k * f z) * f w = g w * f z := by rw [← hkw]; ring
         _ ≤ g z * f w := by rw [mul_comm (g z) (f w)]; exact hTP.start_minor p ht x w z hx hw hz hzw
  have hI := p.integrableOn_density_of_probability t ht x hx
  have hC := p.continuousOn_startDeriv t ht x hx
  obtain ⟨L,U,hLo,hUp⟩ := hFlux w hw
  let DL := I.carrier ∩ Iic w
  let DU := I.carrier ∩ Ioi w
  let SL := fun n => Ioc (E.lower n) w
  let SU := fun n => Ioc w (E.upper n)
  have hcL : AECover (volume.restrict DL) atTop SL := by
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (I.measurableSet_carrier.inter measurableSet_Iic)] with z hz
      exact (lowerExhaustion_lt E hz.1).mono fun n hn => ⟨hn,hz.2⟩
    · exact fun _ => measurableSet_Ioc
  have hcU : AECover (volume.restrict DU) atTop SU := by
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (I.measurableSet_carrier.inter measurableSet_Ioi)] with z hz
      exact (upperExhaustion_gt E hz.1).mono fun n hn => ⟨hz.2,hn.le⟩
    · exact fun _ => measurableSet_Ioc
  have hConn : OrdConnected I.carrier := by
    constructor
    intro a ha b hb z hz
    exact ⟨ha.1.trans_le (by exact_mod_cast hz.1), lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2⟩
  have hSL (n : ℕ) : SL n ⊆ DL := fun _ hz =>
    ⟨hConn.out (lowerExhaustion_mem E n) hw ⟨hz.1.le,hz.2⟩,hz.2⟩
  have hSU (n : ℕ) : SU n ⊆ DU := fun _ hz =>
    ⟨hConn.out hw (upperExhaustion_mem E n) ⟨hz.1.le,hz.2⟩,hz.1⟩
  have hiL : ∀ n, IntegrableOn g (SL n) (volume.restrict DL) := by
    intro n
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hSL n)]
    exact ((hC.mono (hConn.out (lowerExhaustion_mem E n) hw)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hiU : ∀ n, IntegrableOn g (SU n) (volume.restrict DU) := by
    intro n
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hSU n)]
    exact ((hC.mono (hConn.out hw (upperExhaustion_mem E n))).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hGL : IntegrableOn g DL := by
    apply integrable_of_cover_of_upper_bound SL hcL g (fun z => k * f z) hiL ((hI.mono_set inter_subset_left).const_mul k)
    · filter_upwards [ae_restrict_mem (μ := volume) (I.measurableSet_carrier.inter measurableSet_Iic)] with z hz
      exact hL z hz.1 hz.2
    · apply hLo.congr'
      filter_upwards [lowerExhaustion_lt E hw] with n hn
      rw [intervalIntegral.integral_of_le hn.le, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hSL n)]
  have hGU : IntegrableOn g DU := by
    apply integrable_neg_iff.mp
    apply integrable_of_cover_of_upper_bound SU hcU (fun z => -g z) (fun z => -(k * f z))
      (fun n => (hiU n).neg) ((hI.mono_set inter_subset_left).const_mul k).neg
    · filter_upwards [ae_restrict_mem (μ := volume) (I.measurableSet_carrier.inter measurableSet_Ioi)] with z hz
      exact neg_le_neg (hU z hz.1 hz.2.le)
    · apply hUp.neg.congr'
      filter_upwards [upperExhaustion_gt E hw] with n hn
      rw [intervalIntegral.integral_of_le hn.le, integral_neg, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hSU n)]
  have he : DL ∪ DU = I.carrier := by
    dsimp [DL, DU]
    rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
  exact he ▸ hGL.union hGU

private theorem actualEdgePairFlux {a b d : ℝ → ℝ} (hAdj : d = fun z => deriv a z + b z)
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind) (K : LifetimeScalarKernelFamily a d E hB F hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB F hBa hind)
    (R : ScalarDiffusionRegularOn a b I.carrier) (RK : ScalarDiffusionRegularOn a d I.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U) (hAnchor : anchor ∈ I.carrier)
    {scale : ℝ} (hScale : 0 < scale) {v : ℝ} (hv : v ∈ I.carrier)
    (hL : scalarFellerLowerSigma a b I.carrier anchor scale v = ⊤)
    (hU : scalarFellerUpperSigma a b I.carrier anchor scale v = ⊤)
    (hb : ContDiffOn ℝ 1 b I.carrier) {k : ℝ} (hk : ∀ z ∈ I.carrier, deriv b z = k)
    {t : ℝ≥0} (ht : 0 < t) (x y : I.carrier) :
    let p := actualLifetimeRegularDensity H R hNull hAnchor hScale t
    let q := actualLifetimeRegularDensity K RK hNull hAnchor hScale t
    let g := fun z => deriv (fun u => p u z) x.val
    let e := Real.exp (k*(t:ℝ)) * q x.val y.val
    (Tendsto (fun n => ∫ z in E.lower n..y.val, g z) atTop (𝓝 (-e)) ∧
     Tendsto (fun n => ∫ z in y.val..E.upper n, g z) atTop (𝓝 e)) ∧
    (IntegrableOn g I.carrier → (∫ z in I.carrier ∩ Iic y.val, g z) = -e ∧
      (∫ z in I.carrier ∩ Ici y.val, g z) = e) := by
  subst d
  dsimp only
  constructor
  · simpa only [neg_mul] using! H.tendsto_intervalIntegral_edgeDensity_start_deriv G K R hNull hAnchor
      hScale hv hL hU hb hk ht x y E
  · intro hInt
    simpa only [neg_mul] using! H.integral_edgeDensity_start_deriv G K R hNull hAnchor hScale hv hL hU
      hb hk ht x y (hInt.mono_set inter_subset_left) (hInt.mono_set inter_subset_left)

/-- Standing gives both extreme Σ-divergences on every level at a common
splitting point for any chosen interior exhaustion anchor and scale. -/
theorem ipsEdge_fellerSigma_of_standing (h : Standing I C N) {anchor scale : ℝ}
    (hc : anchor ∈ I.carrier) (hk : 0 < scale) :
    ∃ v ∈ I.carrier, ∀ i : Fin N,
      scalarFellerLowerSigma C.a (C.atLevel N (i.val+1)).b I.carrier anchor scale v = ⊤ ∧
      scalarFellerUpperSigma C.a (C.atLevel N (i.val+1)).b I.carrier anchor scale v = ⊤ := by
  obtain ⟨v,hv,hs⟩ := h.2
  refine ⟨v,hv,fun i => ?_⟩
  have hclass (e : End) : fellerSigma I (C.atLevel N (i.val+1)) v e = ⊤ := (hs i e).elim And.left And.left
  obtain ⟨hl,hu⟩ := fellerSigma_reanchor I (C.atLevel N (i.val+1)) h.1 hc hv hk
  exact ⟨hl.trans (hclass _),hu.trans (hclass _)⟩

/-- Both signed (42) primitives and row L¹ follow from the actual flux and
size-two kernel positivity, on every adjacent pair. -/
theorem actualEdge_adjacentDerivativeIntegrals_of_coordinateLaw (h : Standing I C N)
    (p : LevelTransitions I C N)
    (H : ∀ i : Fin N, LifetimeScalarKernelFamily C.a (C.atLevel N (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U) (hAnchor : anchor ∈ I.carrier)
    (hLaw : ∀ i : Fin N, ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t)) :
    ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
      IntegrableOn (levelStartDerivative p (j+1) 1 t x) I.carrier ∧ ∀ y ∈ I.carrier,
        (∫ z in I.carrier ∩ Iic y, levelStartDerivative p (j+1) 1 t x z) =
          -Real.exp (t*C.c N j) * levelDensity p j t x y ∧
        (∫ z in I.carrier ∩ Ici y, levelStartDerivative p (j+1) 1 t x z) =
          Real.exp (t*C.c N j) * levelDensity p j t x y := by
  let d (i : Fin N) := (C.atLevel N (i.val+1)).b
  let regular (i : Fin N) : ScalarDiffusionRegularOn C.a (d i) I.carrier :=
    scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1
  let q i := actualLifetimeRegularDensity (H i) (regular i) hNull hAnchor one_pos
  have hVersion (i : Fin N) (t : ℝ) (ht : 0 < t) (u z : ℝ) (hu : u ∈ I.carrier) (hz : z ∈ I.carrier) :
      (p i).density t u z = q i t.toNNReal u z := by
    simpa only [q, Real.coe_toNNReal t ht.le] using
      scalarDensity_eq_canonical_of_coordinateLaw (p i) (H i) (regular i) hNull hAnchor one_pos
        (hLaw i) t.toNNReal (Real.toNNReal_pos.mpr ht) u z hu hz
  obtain ⟨v,hv,hF⟩ := ipsEdge_fellerSigma_of_standing h hAnchor one_pos
  intro j hj hjN t ht x hx
  let lo : Fin N := ⟨j-1,by omega⟩
  let hi : Fin N := ⟨j,hjN⟩
  have hlo : lo.val+1 = j := by dsimp [lo]; omega
  have hAdj : d lo = fun z => deriv C.a z + d hi z := by
    dsimp only [d]; rw [hlo]; exact C.adjacent_drift_deriv_a N j
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular hB F hBa hind
    (fun U _ => hNull U) (regular hi).dual hAnchor E
  have hb : ContDiffOn ℝ 1 (d hi) I.carrier := by unfold d Coefficients.b; fun_prop
  have hc (z : ℝ) (_ : z ∈ I.carrier) : deriv (d hi) z = C.c N j := C.adjacent_drift_deriv N j z
  have hLo : levelDensity p j = (p lo).density := by simp [levelDensity,le_of_lt hjN,show 0 < j by omega,lo]
  have hHi : levelDensity p (j+1) = (p hi).density := by simp [levelDensity,hjN,hi]
  let g := fun z => deriv (fun u => (p hi).density t u z) x
  let gQ := fun z => deriv (fun u => q hi t.toNNReal u z) x
  have hEq : EqOn g gQ I.carrier := by
    intro z hz
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu using hVersion hi t ht u z hu hz
  have htr (l u : ℝ) (hl : l ∈ I.carrier) (hu : u ∈ I.carrier) :
      (∫ z in l..u, g z) = ∫ z in l..u, gQ z :=
    intervalIntegral.integral_congr (hEq.mono ((regular hi).ordConnected.uIcc_subset hl hu))
  have hRaw (y : ℝ) (hy : y ∈ I.carrier) := actualEdgePairFlux hAdj (H hi) (H lo) G (regular hi) (regular lo)
    hNull hAnchor one_pos hv (hF hi).1 (hF hi).2 hb hc (Real.toNNReal_pos.mpr ht)
    (⟨x,hx⟩ : I.carrier) (⟨y,hy⟩ : I.carrier)
  have hTP : ScalarTP2On I.carrier ((p hi).density t) := by
    apply scalarTP2On_of_km (p hi) ht
    exact (canonicalScalar_newtonInputs_of_coordinateLaw (N := 2) h hi (p hi) (H hi)
      hNull hAnchor one_pos (hLaw hi)).1 t ht
  have hInt : IntegrableOn g I.carrier := by
    apply (p hi).integrableOn_startDeriv_of_flux E ht hx hTP
    intro w hw
    obtain ⟨⟨hL,hU⟩,_⟩ := hRaw w hw
    exact ⟨_,_,hL.congr (fun n => (htr _ _ (E.inside n ⟨le_rfl,((E.lower_initial n).trans (E.upper_initial n)).le⟩) hw).symm),
      hU.congr (fun n => (htr _ _ hw (E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩)).symm)⟩
  have hAE : g =ᵐ[volume.restrict I.carrier] gQ :=
    (ae_restrict_mem I.measurableSet_carrier).mono fun z hz => hEq hz
  have hgg : levelStartDerivative p (j+1) 1 t x = g := by
    funext z
    simp only [levelStartDerivative, iteratedDeriv_one, hHi, g]
  rw [hgg,hLo]
  refine ⟨hInt,fun y hy => ?_⟩
  have hR := (hRaw y hy).2 (hInt.congr hAE)
  have he (s : Set ℝ) (hs : MeasurableSet s) : (∫ z in I.carrier ∩ s, g z) = ∫ z in I.carrier ∩ s, gQ z :=
    setIntegral_congr_fun (I.measurableSet_carrier.inter hs) (fun z hz => hEq hz.1)
  change (∫ z in I.carrier ∩ Iic y, g z) = _ ∧ (∫ z in I.carrier ∩ Ici y, g z) = _
  rw [he _ measurableSet_Iic, he _ measurableSet_Ici,hVersion lo t ht x y hx hy]
  simpa only [gQ,q,Real.coe_toNNReal t ht.le,mul_comm (C.c N j) t,neg_mul] using! hR

/-- Equation (42) with its signed exponential factor for the actual scalar
levels. The Karlin–McGregor sign and the physical-endpoint fluxes provide
absolute integrability of the first starting derivative. -/
theorem actualEdge_reflectedAdjacentKernelIdentity_of_coordinateLaw (h : Standing I C N)
    (p : LevelTransitions I C N)
    (H : ∀ i : Fin N, LifetimeScalarKernelFamily C.a (C.atLevel N (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U) (hAnchor : anchor ∈ I.carrier)
    (hLaw : ∀ i : Fin N, ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t)) : ReflectedAdjacentKernelIdentity p := by
  intro j hj hjN t ht x hx y hy
  have hF := (actualEdge_adjacentDerivativeIntegrals_of_coordinateLaw h p H hNull hAnchor hLaw
    j hj hjN t ht x hx).2 y hy
  rw [leftIntegral_one_eq_integral_Iic, hF.1, ← mul_assoc, neg_mul_neg,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Each real polynomial moment is smooth in the starting coordinate through the polynomial flow. -/
theorem kernelMoment_polynomial_contDiff {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t : ℝ} (ht : 0 < t) (P : ℝ[X]) (m : WithTop ENat := 1) :
    (∀ u ∈ I.carrier, IntegrableOn (fun z => P.eval z * p.density t u z) I.carrier) ∧
    ContDiffOn ℝ m (fun u => ∫ z in I.carrier, P.eval z * p.density t u z) I.carrier := by
  let Q := P.map (algebraMap ℝ ℂ)
  let A := polynomialFlow D t Q
  have he (u z : ℝ) : ((p.density t u z : ℂ) * Q.eval (z : ℂ)).re =
      P.eval z * p.density t u z := by
    rw [show Q.eval (z : ℂ) = ((P.eval z : ℝ) : ℂ) from eval_map_real_complex P z, ← Complex.ofReal_mul]
    exact mul_comm _ _
  constructor
  · intro u hu
    have hI := (hMom Q t ht u hu).1.re
    change IntegrableOn (fun z : ℝ => ((p.density t u z : ℂ) * Q.eval (z : ℂ)).re) I.carrier at hI
    simpa only [he] using hI
  · have hP (V : ℂ[X]) : ContDiff ℝ m (fun u : ℝ => V.eval (u : ℂ)) := by
      induction V using Polynomial.induction_on' with
      | add V W hV hW => simpa only [eval_add] using! hV.add hW
      | monomial n a => simpa only [eval_monomial] using! contDiff_const.mul (Complex.ofRealCLM.contDiff.pow n)
    have hd : ContDiff ℝ m (fun u : ℝ => (A.eval (u : ℂ)).re) := Complex.reCLM.contDiff.comp (hP A)
    apply hd.contDiffOn.congr
    intro u hu
    obtain ⟨hi,hval⟩ := hMom Q t ht u hu
    calc (∫ z in I.carrier, P.eval z * p.density t u z) =
        ∫ z in I.carrier, ((p.density t u z : ℂ) * Q.eval (z : ℂ)).re := by simp_rw [he]
      _ = (A.eval (u : ℂ)).re := (integral_re hi).trans (congrArg Complex.re hval.symm)

/-- A monotone odd monomial makes every weighted difference quotient of the
two-by-two minor nonnegative. Its signed mass is an ordinary difference
quotient of the known polynomial moments; Fatou gives the derivative bound. -/
theorem weighted_startMinor_bound_of_tp2 {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t : ℝ} (ht : 0 < t) (hTP : ScalarTP2On I.carrier (p.density t))
    (x w : ℝ) (hx : x ∈ I.carrier) (hw : w ∈ I.carrier)
    (n : ℕ) (hn : Odd n) :
    let f := p.density t
    let g := fun z => deriv (fun u => f u z) x
    let Z := fun z : ℝ => z^n - w^n
    let M := fun u => ∫ z in I.carrier, Z z * f u z
    let G' := fun z => Z z * (f x w * g z - g w * f x z)
    IntegrableOn G' I.carrier ∧
      (∫ z in I.carrier, ‖G' z‖) ≤ f x w * deriv M x - g w * M x := by
  let ν := volume.restrict I.carrier
  let f := p.density t
  let g z := deriv (fun u => f u z) x
  let Z := fun z : ℝ => z^n-w^n
  let M := fun u => ∫ z, Z z * f u z ∂ν
  let V := fun u => f x w * M u - f u w * M x
  let V' := f x w * deriv M x - g w * M x
  have hQ := kernelMoment_polynomial_contDiff p hMom ht (X^n - Polynomial.C (w^n))
  simp only [eval_sub,eval_pow,eval_X,eval_C] at hQ
  obtain ⟨hZi,hMd⟩ := hQ
  have hV : HasDerivAt V V' x := (((hMd.differentiableOn (by norm_num) x hx).differentiableAt (I.isOpen_carrier.mem_nhds hx)).hasDerivAt.const_mul (f x w)).sub
    ((p.start_differentiable ht hx hw).hasDerivAt.mul_const (M x))
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin I.isOpen_carrier hx
  obtain ⟨u,_,hu,hux⟩ := exists_seq_strictAnti_tendsto' hr
  have huI (k : ℕ) : u k ∈ I.carrier := hI ⟨hl.le.trans (hu k).1.le,(hu k).2.le⟩
  have hut : Tendsto u atTop (𝓝[>] x) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hux (.of_forall fun k => (hu k).1)
  let G := fun k z => (f x w * (Z z * f (u k) z) - f (u k) w * (Z z * f x z)) / (u k-x)
  let G' := fun z => Z z * (f x w * g z - g w * f x z)
  have hGi (k : ℕ) : Integrable (G k) ν := (((hZi _ (huI k)).const_mul (f x w)).sub
    ((hZi _ hx).const_mul (f (u k) w))).div_const _
  have hGpos (k : ℕ) : ∀ᵐ z ∂ν, 0 ≤ G k z := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with z hz
    dsimp only [G]
    apply div_nonneg _ (sub_nonneg.mpr (hu k).1.le)
    rw [show f x w * (Z z * f (u k) z) - f (u k) w * (Z z * f x z) =
      Z z * (f x w * f (u k) z - f (u k) w * f x z) by ring]
    rcases lt_trichotomy z w with hzw | rfl | hwz
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hn.strictMono_pow hzw).le)
      exact sub_nonpos.mpr (by simpa only [mul_comm] using hTP x hx (u k) (huI k) (hu k).1 z hz w hw hzw)
    · simp [Z]
    · apply mul_nonneg (sub_nonneg.mpr (hn.strictMono_pow hwz).le)
      exact sub_nonneg.mpr (hTP x hx (u k) (huI k) (hu k).1 w hw z hz hwz)
  have hMass (k : ℕ) : (∫ z, G k z ∂ν) = slope V x (u k) := by
    rw [slope_def_field]
    simp only [G, V, sub_self, sub_zero, integral_div,
      integral_sub ((hZi _ (huI k)).const_mul _) ((hZi _ hx).const_mul _), integral_const_mul, M, ν, Z, f]
  have hLim : Tendsto (fun k => ∫ z, G k z ∂ν) atTop (𝓝 V') := by
    simp_rw [hMass]
    exact (hasDerivAt_iff_tendsto_slope_left_right.mp hV).2.comp hut
  have hGlim : ∀ᵐ z ∂ν, Tendsto (fun k => G k z) atTop (𝓝 (G' z)) := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with z hz
    let H := fun s => f x w * f s z - f s w * f x z
    have hH : HasDerivAt H (f x w * g z - g w * f x z) x :=
      ((p.start_differentiable ht hx hz).hasDerivAt.const_mul (f x w)).sub
        ((p.start_differentiable ht hx hw).hasDerivAt.mul_const (f x z))
    have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hH).2.comp hut
    apply ((tendsto_const_nhds (x := Z z)).mul hlim).congr
    intro k
    simp only [G,Function.comp_apply,slope_def_field,H,sub_self,sub_zero]
    ring
  have hE (k : ℕ) : (∫⁻ z, ‖G k z‖ₑ ∂ν) = ENNReal.ofReal (∫ z, G k z ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hGi k) (hGpos k)]
    exact lintegral_congr_ae ((hGpos k).mono fun _ h => Real.enorm_eq_ofReal h)
  have heLim : liminf (fun k => ∫⁻ z, ‖G k z‖ₑ ∂ν) atTop = ENNReal.ofReal V' := by
    simp_rw [hE]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim).liminf_eq
  have hG'i := integrable_of_tendsto hGlim (fun k => (hGi k).aestronglyMeasurable)
    (heLim.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hG'i,?_⟩
  have hv : 0 ≤ V' := ge_of_tendsto hLim (.of_forall fun k => integral_nonneg_of_ae (hGpos k))
  apply (ENNReal.ofReal_le_ofReal_iff hv).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm hG'i]
  exact (lintegral_enorm_le_liminf_of_tendsto hGlim (fun k => (hGi k).aemeasurable.enorm)).trans_eq heLim

private def RowL1Bound (s : Set ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∃ B : ℝ, ∀ᶠ u in 𝓝 x, IntegrableOn (F u) s ∧ (∫ z in s, ‖F u z‖) ≤ B

private theorem RowL1Bound.add {s F G x} (hF : RowL1Bound s F x) (hG : RowL1Bound s G x) :
    RowL1Bound s (fun u z => F u z + G u z) x := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hG
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with u hu hv
  refine ⟨hu.1.add hv.1,?_⟩
  calc (∫ z in s, ‖F u z + G u z‖) ≤ ∫ z in s, ‖F u z‖+‖G u z‖ :=
          integral_mono (hu.1.add hv.1).norm (hu.1.norm.add hv.1.norm) (fun _ => norm_add_le _ _)
    _ ≤ a+b := by rw [integral_add hu.1.norm hv.1.norm]; exact add_le_add hu.2 hv.2

private theorem RowL1Bound.constMul {s F x} {c : ℝ → ℝ}
    (hF : RowL1Bound s F x) (hc : ContinuousAt c x) :
    RowL1Bound s (fun u z => c u * F u z) x := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hc.norm.tendsto.isBoundedUnder_le
  refine ⟨(max b 0)*a,?_⟩
  filter_upwards [ha,hb] with u hu hv
  refine ⟨hu.1.const_mul _,?_⟩
  simp_rw [norm_mul, integral_const_mul]
  exact mul_le_mul (hv.trans (le_max_left _ _)) hu.2
    (integral_nonneg (fun _ => norm_nonneg _)) (le_max_right _ _)

private theorem RowL1Bound.congr {s F G x} (hF : RowL1Bound s F x)
    (hFG : ∀ᶠ u in 𝓝 x, ∀ z, F u z = G u z) : RowL1Bound s G x := by
  obtain ⟨a,ha⟩ := hF
  refine ⟨a,?_⟩
  filter_upwards [ha,hFG] with u hu he
  rwa [← funext he]

private theorem RowL1Bound.of_norm_le {s F G x} (hF : RowL1Bound s F x)
    (hG : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (G u) (volume.restrict s) ∧
      ∀ᵐ z ∂volume.restrict s, ‖G u z‖ ≤ ‖F u z‖) : RowL1Bound s G x := by
  obtain ⟨a,ha⟩ := hF
  refine ⟨a,?_⟩
  filter_upwards [ha,hG] with u hu hv
  have hi := Integrable.mono hu.1 hv.1 hv.2
  exact ⟨hi,(integral_mono_ae hi.norm hu.1.norm hv.2).trans hu.2⟩

private theorem rowL1Bound_poly_density {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ I.carrier) (P : ℝ[X]) :
    RowL1Bound I.carrier (fun u z => P.eval z * p.density t u z) x := by
  have hQ := kernelMoment_polynomial_contDiff p hMom ht (P^2+1)
  have hP := kernelMoment_polynomial_contDiff p hMom ht P
  simp only [eval_add,eval_pow,eval_one] at hQ
  obtain ⟨b,hb⟩ := (hQ.2.continuousOn.continuousAt (I.isOpen_carrier.mem_nhds hx)).tendsto.isBoundedUnder_le
  refine ⟨b,?_⟩
  filter_upwards [I.isOpen_carrier.mem_nhds hx,hb] with u hu hb'
  refine ⟨hP.1 u hu, le_trans (integral_mono_ae (hP.1 u hu).norm (hQ.1 u hu) ?_) hb'⟩
  filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with z hz
  simpa only [norm_mul,Real.norm_eq_abs, abs_of_nonneg (p.nonnegative t ht u hu z hz)] using
    mul_le_mul_of_nonneg_right (show |P.eval z| ≤ (P.eval z)^2+1 from abs_le.mpr
      ⟨by nlinarith [sq_nonneg (P.eval z + 1)], by nlinarith [sq_nonneg (P.eval z - 1)]⟩)
      (p.nonnegative t ht u hu z hz)

private theorem rowL1Bound_shifted_startDeriv {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t : ℝ} (ht : 0 < t) (hTP : ScalarTP2On I.carrier (p.density t))
    {x w : ℝ} (hx : x ∈ I.carrier) (hw : w ∈ I.carrier) (hpw : 0 < p.density t x w)
    (n : ℕ) (hn : Odd n) :
    RowL1Bound I.carrier (fun u z => (z^n-w^n)*deriv (fun s => p.density t s z) u) x := by
  let f := p.density t
  let g := fun u z => deriv (fun s => f s z) u
  let Z := fun z : ℝ => z^n-w^n
  let M := fun u => ∫ z in I.carrier, Z z * f u z
  let A := fun u z => Z z * (f u w * g u z - g u w * f u z)
  have hS : ContDiffOn ℝ (⊤ : ENat) (fun u => f u w) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hu => ⟨hu,hw⟩)
  have hN := I.isOpen_carrier.mem_nhds hx
  have hc : ContinuousAt (fun u => f u w) x := hS.continuousOn.continuousAt hN
  have hg : ContinuousAt (fun u => g u w) x :=
    (hS.continuousOn_deriv_of_isOpen I.isOpen_carrier (by simp)).continuousAt hN
  have hQ := (kernelMoment_polynomial_contDiff p hMom ht (X^n - Polynomial.C (w^n))).2
  simp only [eval_sub,eval_pow,eval_X,eval_C] at hQ
  change ContDiffOn ℝ 1 M I.carrier at hQ
  have hM := hQ.continuousOn.continuousAt hN
  have hM' := (hQ.continuousOn_deriv_of_isOpen I.isOpen_carrier le_rfl).continuousAt hN
  have hA : RowL1Bound I.carrier A x := by
    obtain ⟨b,hb⟩ := ((hc.mul hM').sub (hg.mul hM)).tendsto.isBoundedUnder_le
    refine ⟨b,?_⟩
    filter_upwards [hN,hb] with u hu hb'
    have hh := weighted_startMinor_bound_of_tp2 p hMom ht hTP u w hu hw n hn
    exact ⟨hh.1,hh.2.trans hb'⟩
  have hF := rowL1Bound_poly_density p hMom ht hx (X^n - Polynomial.C (w^n))
  simp only [eval_sub,eval_pow,eval_X,eval_C] at hF
  apply ((hA.add (hF.constMul hg)).constMul (hc.inv₀ hpw.ne')).congr
  filter_upwards [hc.eventually_ne hpw.ne'] with u hu z
  change (f u w)⁻¹ * (Z z * (f u w * g u z - g u w * f u z) + g u w * (Z z * f u z)) = Z z * g u z
  field_simp
  ring


private theorem RowL1Bound.norm {s F x} (hF : RowL1Bound s F x) :
    RowL1Bound s (fun u z => ‖F u z‖) x := by
  obtain ⟨b,hb⟩ := hF
  refine ⟨b,?_⟩
  filter_upwards [hb] with u hu
  exact ⟨hu.1.norm,by simpa only [norm_norm] using hu.2⟩

private theorem rowL1Bound_startDeriv_pow {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t : ℝ} (ht : 0 < t) (hTP : ScalarTP2On I.carrier (p.density t))
    {x : ℝ} (hx : x ∈ I.carrier) (d : ℕ) :
    RowL1Bound I.carrier (fun u z => z^d*deriv (fun s => p.density t s z) u) x := by
  let f := p.density t
  let g := fun u z => deriv (fun s => f s z) u
  obtain ⟨w,hw,hpw⟩ := p.exists_pos_target t ht x hx
  have hc : ContinuousAt (fun z => f x z) w :=
    ((p.smooth t ht).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hx,hz⟩)).continuousAt (I.isOpen_carrier.mem_nhds hw)
  have hn : ∀ᶠ v in 𝓝 w, v ∈ I.carrier ∧ 0 < f x v :=
    (show ∀ᶠ v in 𝓝 w, v ∈ I.carrier from I.isOpen_carrier.mem_nhds hw).and (hc.eventually (lt_mem_nhds hpw))
  obtain ⟨v,hv,hv'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds : 𝓝[>] w ≤ 𝓝 w)).and self_mem_nhdsWithin).exists
  have hvw : w < v := hv'
  have h₁ := rowL1Bound_shifted_startDeriv p hMom ht hTP hx hw hpw 1 (by decide)
  have h₂ := rowL1Bound_shifted_startDeriv p hMom ht hTP hx hv.1 hv.2 1 (by decide)
  have hG : RowL1Bound I.carrier g x := by
    apply (((h₁.add (h₂.constMul (c := fun _ => -1) continuousAt_const))).constMul
      (c := fun _ => (v-w)⁻¹) continuousAt_const).congr
    apply Eventually.of_forall
    intro u z
    dsimp [g,f]
    simp only [pow_one]
    field_simp [sub_ne_zero.mpr hvw.ne']
    ring
  let n := 2*d+1
  have hnodd : Odd n := ⟨d,rfl⟩
  have hh := rowL1Bound_shifted_startDeriv p hMom ht hTP hx hw hpw n hnodd
  have hnG : RowL1Bound I.carrier (fun u z => z^n*g u z) x := by
    apply (hh.add (hG.constMul (c := fun _ => w^n) continuousAt_const)).congr
    exact .of_forall (by intro u z; dsimp [g,f]; ring)
  apply (hG.norm.add hnG.norm).of_norm_le
  filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
  refine ⟨((continuousOn_id.pow d).mul (p.continuousOn_startDeriv t ht u hu)).aestronglyMeasurable
    I.measurableSet_carrier,?_⟩
  apply Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),norm_mul,norm_mul,norm_pow,norm_pow]
  change ‖z‖^d * ‖g u z‖ ≤ ‖g u z‖ + ‖z‖^n * ‖g u z‖
  rw [← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hz : ‖z‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) hz).trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
  · exact (pow_le_pow_right₀ (le_of_not_ge hz) (show d ≤ n by dsimp [n]; omega)).trans (by linarith)


private theorem compact_rowL1Bound {s J : Set ℝ} {F : ℝ → ℝ → ℝ} (hJ : IsCompact J)
    (h : ∀ x ∈ J, RowL1Bound s F x) :
    ∃ B, ∀ x ∈ J, IntegrableOn (F x) s volume ∧ (∫ z in s, ‖F x z‖) ≤ B := by
  apply hJ.induction_on (p := fun S => ∃ B, ∀ x ∈ S,
    IntegrableOn (F x) s volume ∧ (∫ z in s, ‖F x z‖) ≤ B)
  · exact ⟨0,by simp⟩
  · rintro _ _ hst ⟨B,hB⟩
    exact ⟨B,fun x hx => hB x (hst hx)⟩
  · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact ⟨(ha x hx).1,(ha x hx).2.trans (le_max_left _ _)⟩
    · exact ⟨(hb x hx).1,(hb x hx).2.trans (le_max_right _ _)⟩
  · intro x hx
    obtain ⟨b,hb⟩ := h x hx
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hb,b,fun _ hz => hz⟩

/-- Every complex polynomial weight of the first start derivative has a
uniform absolute integral on compact sets of interior starts. The inputs
are the scalar polynomial moment identity and two-by-two total positivity. -/
theorem compact_firstDerivative_moments_of_tp2 {I : Interval} {D : Coefficients}
    (p : ScalarTransitions I D) (hMom : PolynomialDensityAgreement I D p)
    {t : ℝ} (ht : 0 < t) (hTP : ScalarTP2On I.carrier (p.density t))
    {J : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I.carrier) (P : ℂ[X]) :
    ∃ B : ℝ, ∀ x ∈ J, IntegrableOn (polynomialWeightedDensityDerivative p P t 1 x) I.carrier ∧
      (∫ z in I.carrier, ‖polynomialWeightedDensityDerivative p P t 1 x z‖) ≤ B := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a,ha⟩ := hP
    obtain ⟨b,hb⟩ := hQ
    refine ⟨a+b,fun x hx => ?_⟩
    obtain ⟨hi,hA⟩ := ha x hx
    obtain ⟨hj,hB⟩ := hb x hx
    rw [show polynomialWeightedDensityDerivative p (P+Q) t 1 x =
      fun z => polynomialWeightedDensityDerivative p P t 1 x z +
        polynomialWeightedDensityDerivative p Q t 1 x z by
      funext z; simp only [polynomialWeightedDensityDerivative,eval_add,mul_add] ]
    refine ⟨hi.add hj,?_⟩
    calc _ ≤ ∫ z in I.carrier, ‖polynomialWeightedDensityDerivative p P t 1 x z‖ +
        ‖polynomialWeightedDensityDerivative p Q t 1 x z‖ :=
      integral_mono (hi.add hj).norm (hi.norm.add hj.norm) (fun _ => norm_add_le _ _)
      _ ≤ a+b := by rw [integral_add hi.norm hj.norm]; exact add_le_add hA hB
  | monomial n a =>
    let G := fun x z => z^n * deriv (fun s => p.density t s z) x
    obtain ⟨B,hB⟩ := compact_rowL1Bound hJ (fun x hx => rowL1Bound_startDeriv_pow p hMom ht hTP (hJI hx) n)
    refine ⟨‖a‖*B,fun x hx => ?_⟩
    obtain ⟨hi,hb⟩ := hB x hx
    rw [show polynomialWeightedDensityDerivative p (monomial n a) t 1 x =
      fun z => a * ((G x z : ℝ) : ℂ) by
      funext z; simp only [polynomialWeightedDensityDerivative,iteratedDeriv_one,eval_monomial,G,
        Complex.ofReal_mul,Complex.ofReal_pow]; ring]
    refine ⟨(Complex.ofRealCLM.integrable_comp hi).const_mul a,?_⟩
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- At every actual level, including the bottom level, the first start derivatives
with arbitrary complex polynomial weights admit a common L¹ bound on each
compact set of interior starts. -/
theorem actualEdge_compact_firstDerivative_moments_of_coordinateLaw (h : Standing I C N)
    (p : LevelTransitions I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily C.a (C.atLevel N (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U) (hAnchor : anchor ∈ I.carrier)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, (p i).coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t))
    {t : ℝ} (ht : 0 < t) {J : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I.carrier) (P : ℂ[X]) :
    ∃ B : ℝ, ∀ x ∈ J, IntegrableOn (polynomialWeightedDensityDerivative (p i) P t 1 x) I.carrier ∧
      (∫ z in I.carrier, ‖polynomialWeightedDensityDerivative (p i) P t 1 x z‖) ≤ B := by
  obtain ⟨hKM,hMom,_⟩ := canonicalScalar_newtonInputs_of_coordinateLaw (N := 2) h i (p i) H
    hNull hAnchor one_pos hLaw
  exact compact_firstDerivative_moments_of_tp2 (p i) hMom ht (scalarTP2On_of_km (p i) ht (hKM t ht))
    hJ hJI P

end
end ExactSolIPS
