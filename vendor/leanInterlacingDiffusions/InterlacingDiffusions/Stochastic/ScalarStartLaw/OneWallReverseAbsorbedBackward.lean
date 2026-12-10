module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReverseAbsorbedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConservativeTailFlux
public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CumulativeBackwardJets

/-! The actual absorbed primal full cumulative satisfies its backward
PDE when the dual reflects at its only regular endpoint and is conservative
at the other endpoint. These are the one-wall cases of (10)–(11). -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 300000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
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
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤)

local notation "density" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "Dom" => (Ioi (0 : ℝ) ×ˢ I)
local notation "hEnd" => (Or.inl hSigma)

include R D hc hk q₀ hSigma in
/-- The reflected dual's genuine opposite lifetime is infinite. -/
theorem reflected_lifetime_eq_top_ae (y : ↑(insert wall I : Set ℝ)) :
    ∀ᵐ ω ∂P, (F.actual y).lifetime ω = ⊤ :=
  (F.actual y).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk q₀.property hSigma

include R D hNull hc hk L hb hρ hNoise q₀ hSigma in
/-- The actual one-wall kernel is its entire path law in the conservative
reflected orientation, including a physical reflecting start. -/
theorem reflected_realTimeKernel_eq_map (y : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
    F.realTimeKernel hNull R D L hb hρ hNoise t y.val = P.map ((F.actual y).path t) := by
  rw [show F.realTimeKernel hNull R D L hb hρ hNoise t y.val = F.law y t from
    F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (y.val,t) y.property]
  unfold law
  rw [Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [F.reflected_lifetime_eq_top_ae R D hc hk q₀ hSigma y] with ω hω
  change (t : WithTop ℝ≥0) < (F.actual y).lifetime ω
  rw [hω]
  exact WithTop.coe_lt_top t

include R D hNull hc hk L hb hρ hNoise q₀ hSigma in
/-- The actual full absorbed CDF is the actual conservative reflected
path tail. No absorbed endpoint contribution is deleted. -/
theorem reverse_absorbedRealCDF_eq_reflected_path_tail
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    G.absorbedRealCDF t x.val y.val =
      (P.map ((F.actual ⟨y.val,mem_insert_of_mem wall y.property⟩).path t)).real (Ici x.val) := by
  let Y := F.actual ⟨y.val,mem_insert_of_mem wall y.property⟩
  have hm : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  have habs : Y.absorbedPath t =ᵐ[P] fun ω => (Y.path t ω : EReal) := by
    filter_upwards [F.reflected_lifetime_eq_top_ae R D hc hk q₀ hSigma _] with ω hω
    exact ite_eq_left (hω ▸ WithTop.coe_lt_top t)
  have hMe : Measurable (fun ω => (Y.path t ω : EReal)) := continuous_coe_real_ereal.measurable.comp hm
  rw [F.reverse_absorbedRealCDF_eq_reflected_absorbed_tail G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd ht x y]
  change (P.map (Y.absorbedPath t)).real (Ici (x.val : EReal)) = (P.map (Y.path t)).real (Ici x.val)
  rw [Measure.map_congr habs,measureReal_def,measureReal_def,Measure.map_apply hMe measurableSet_Ici,
    Measure.map_apply hm measurableSet_Ici]
  congr 2
  ext ω
  exact EReal.coe_le_coe_iff

include R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma in
/-- The full absorbed row's time increment is the actual dual's interior
forward flux, for either orientation of the reflecting dual endpoint. -/
theorem reverse_absorbedRealCDF_sub_eq_integral_flux (z : I)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    EqOn (fun x => G.absorbedRealCDF t.toNNReal x z.val-G.absorbedRealCDF s.toNNReal x z.val)
      (fun x => ∫ r in s..t,
        (b x-deriv a x)*density r.toNNReal u v z.val x-a x*deriv (density r.toNNReal u v z.val) x) I := by
  let Y := F.actual ⟨z.val,mem_insert_of_mem wall z.property⟩
  let p (r x : ℝ) := density r.toNNReal u v z.val x
  let dp (r x : ℝ) := deriv (density r.toNNReal u v z.val) x
  let e (w : ℝ × ℝ) : ℝ × ℝ × ℝ := (w.1,z.val,w.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hm : MapsTo e Dom (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := fun _ h => ⟨h.1,z.property,h.2⟩
  have hP :=
    (F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd u v huv.le).comp
      he.continuousOn hm
  dsimp only [Function.comp_def,e] at hP
  change ContinuousOn (uncurry p) Dom at hP
  have hDP :=
    ((F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).1).comp
      he.continuousOn hm
  dsimp only [Function.comp_def,e] at hDP
  change ContinuousOn (uncurry dp) Dom at hDP
  have hD (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) : HasDerivAt (p r) (dp r x) x :=
    (F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).2
      r hr z.val z.property x hx
  have hPos (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) : 0 ≤ p r x :=
    F.averagedDensity_nonneg G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hr) u v z ⟨x,hx⟩ huv
  have hDens (r : ℝ) (hr : 0 < r) :
      P.map (Y.path r.toNNReal) = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (p r x)) := by
    have hMap := F.reflected_realTimeKernel_eq_map R D hNull hc hk L hb hρ hNoise q₀ hSigma
      ⟨z.val,mem_insert_of_mem wall z.property⟩ r.toNNReal
    change F.realTimeKernel hNull R D L hb hρ hNoise r.toNNReal z.val = P.map (Y.path r.toNNReal) at hMap
    exact hMap.symm.trans (F.realTimeKernel_eq_withDensity_averagedDensity G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd (Real.toNNReal_pos.mpr hr) u v z huv)
  have hFlux := Y.map_path_tail_eq_integral_flux_of_conservative E R D
    (F.reflected_lifetime_eq_top_ae R D hc hk q₀ hSigma _) hP hDP hD hPos hDens hs hst
  intro x hx
  change G.absorbedRealCDF t.toNNReal x z.val-G.absorbedRealCDF s.toNNReal x z.val =
    ∫ r in s..t, (b x-deriv a x)*p r x-a x*dp r x
  rw [F.reverse_absorbedRealCDF_eq_reflected_path_tail G R D hNull hc hk L hb hρ hNoise q₀ hSigma
    (Real.toNNReal_pos.mpr (hs.trans_le hst)) ⟨x,hx⟩ z,
    F.reverse_absorbedRealCDF_eq_reflected_path_tail G R D hNull hc hk L hb hρ hNoise q₀ hSigma
      (Real.toNNReal_pos.mpr hs) ⟨x,hx⟩ z]
  exact hFlux hx


include R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma in
/-- The actual full absorbed scalar cumulative has the primal backward
jets, with the genuine one-wall reflected density as its spatial jets. -/
theorem exists_reverse_absorbedRealCDF_backward_jets (z : I) :
    let U (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JetsOn Dom U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -density t.toNNReal u v z.val x ∧
      J.hessian t x 1 1 = -deriv (density t.toNNReal u v z.val) x ∧
      J.time t x = a x * J.hessian t x 1 1 + (deriv a x-b x) * J.space t x 1 := by
  let U (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
  let p (r x : ℝ) := density r.toNNReal u v z.val x
  let dp (r x : ℝ) := deriv (density r.toNNReal u v z.val) x
  let e (w : ℝ × ℝ) : ℝ × ℝ × ℝ := (w.1,z.val,w.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hm : MapsTo e Dom (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := fun _ h => ⟨h.1,z.property,h.2⟩
  have hP :=
    (F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd u v huv.le).comp
      he.continuousOn hm
  dsimp only [Function.comp_def,e] at hP
  change ContinuousOn (uncurry p) Dom at hP
  have hDP :=
    ((F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).1).comp
      he.continuousOn hm
  dsimp only [Function.comp_def,e] at hDP
  change ContinuousOn (uncurry dp) Dom at hDP
  have hD (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) : HasDerivAt (p r) (dp r x) x :=
    (F.averagedDensity_terminal_deriv_joint G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).2
      r hr z.val z.property x hx
  have hStart (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) : HasDerivAt (U r) (-p r x) x :=
    F.reverse_absorbedRealCDF_start_hasDerivAt G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hr) u v ⟨x,hx⟩ z huv
  have hU : ContinuousOn (uncurry U) Dom :=
    (F.reverse_absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (fun _ h => ⟨h.1,h.2,z.property⟩)
  apply exists_cumulative_backward_jets_of_spatial_derivatives R.dual isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    (U := U) (phat := p) (dphat := dp) hU hP hDP hStart hD
  intro s hs t _ hst x hx
  have hs' : 0 < s := hs
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun _ h => hs'.trans_le h.1
  have hspace := scalarDiffusionGenerator_timeIntegral R.isOpen hst hx a (fun x => deriv a x-b x)
    (U := U) (Ux := fun r y => -p r y) (Uxx := fun r y => -dp r y)
    (hU.mono (prod_mono hsub Subset.rfl))
    (hP.neg.mono (prod_mono hsub Subset.rfl))
    (hDP.neg.mono (prod_mono hsub Subset.rfl))
    (fun r hr => hStart r (hsub hr)) (fun r hr y hy => (hD r (hsub hr) y hy).neg)
  change scalarDiffusionGenerator a (fun x => deriv a x-b x) (fun y => ∫ r in s..t, U r y) x = U t x-U s x
  rw [hspace]
  trans ∫ r in s..t, (b x-deriv a x)*p r x-a x*dp r x
  · exact intervalIntegral.integral_congr fun _ _ => by ring
  · exact (F.reverse_absorbedRealCDF_sub_eq_integral_flux G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
      z hs hst hx).symm

include F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma in
/-- The genuine absorbed B row has jointly continuous C¹,² backward jets
for either regular absorbing primal endpoint and an inaccessible opposite
dual endpoint. The full absorbed CDF is retained as the value. -/
theorem exists_reverse_absorbedRealCDF_joint_backward_jets :
    let U (z : I) (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JointFamilyOn Dom U, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 +
        (deriv a x-b x) * (J.jets z).space t x 1 := by
  obtain ⟨J,hJ⟩ := F.exists_reverse_absorbedRealCDF_joint_jets G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
  refine ⟨J,?_⟩
  intro z t x h
  obtain ⟨K,hK⟩ := F.exists_reverse_absorbedRealCDF_backward_jets G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma z
  have hK' := hK t h.1 x h.2
  have hJ' := hJ z t x h
  have hTime : (J.jets z).time t x = K.time t x :=
    ((J.jets z).hasDerivAt_time t x h).unique (K.hasDerivAt_time t x h)
  rw [hTime,← hK'.1.trans hJ'.1.symm,← hK'.2.1.trans hJ'.2.symm]
  exact hK'.2.2


omit hSigma in
include F G R D hNull hc hk L hb hρ hNoise q₀ u v huv in
/-- The source primal nonentrance test at the nonregular endpoint gives
all actual one-wall absorbed B backward jets. This is the literal N=∞
condition for the absorbed primal and implies conservativity of its
reflecting dual at the opposite endpoint. -/
theorem exists_reverse_absorbedRealCDF_joint_backward_jets_of_primalN
    (hN : if isLower then scalarFellerUpperN a (fun x => deriv a x-b x) I c (1/(a c*k)) q₀.val = ⊤
      else scalarFellerLowerN a (fun x => deriv a x-b x) I c (1/(a c*k)) q₀.val = ⊤) :
    let U (z : I) (t x : ℝ) := G.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JointFamilyOn Dom U, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 +
        (deriv a x-b x) * (J.jets z).space t x 1 := by
  have hS : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤ := by
    cases isLower
    · exact (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).symm.trans hN
    · exact (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).symm.trans hN
  exact F.exists_reverse_absorbedRealCDF_joint_backward_jets G R D hNull hc hk L hb hρ hNoise q₀ u v huv hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
