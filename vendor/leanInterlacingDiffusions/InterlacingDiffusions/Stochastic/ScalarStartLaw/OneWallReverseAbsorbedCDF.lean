module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCDF

/-! The full absorbed cumulative row in the opposite unequal convention
of (10)–(11), arXiv:1607.07182v3, is the actual reflecting dual upper tail.
Both orientations of the sole regular endpoint are included. The reflecting
coefficient b may be the finite (BC+) extension of the dual drift; its
absorbing partner has interior drift a' - b. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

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
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

include F hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- The entire actual absorbed primal CDF is the complement of the
reflecting dual's entire CDF. Possible opposite-end absorbed mass is retained. -/
theorem reverse_absorbedRealCDF_eq_one_sub {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    G.absorbedRealCDF t x.val y.val = 1-F.absorbedRealCDF t y.val x.val := by
  let X := G.interior x
  let μ := X.absorbedLaw t
  let _ : IsProbabilityMeasure μ := X.absorbedLaw_probability t
  have hAtom : μ {(y.val : EReal)} = 0 :=
    X.absorbedLaw_singleton_interior R.dual (fun N _ hN => hNull N hN) ht y.property
  have hMass := scalar_measureReal_Iic_add_Ici_of_no_atom μ (y.val : EReal) measurableSet_Ici hAtom
  rw [G.absorbedRealCDF_apply x.property,
    F.dual_absorbedTail_eq_CDF G hNull R D L hb hρ hnoise hc hk hq hEnd t y x]
  change μ.real (Iic (y.val : EReal)) = 1-μ.real (Ici (y.val : EReal))
  linarith only [hMass]

include F hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- Appendix 6 duality in the absorbing-primal orientation, for the
actual reflected dual continued through its opposite-end lifetime. -/
theorem reverse_absorbedRealCDF_eq_reflected_absorbed_tail
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    G.absorbedRealCDF t x.val y.val =
      ((F.actual ⟨y.val,mem_insert_of_mem wall y.property⟩).absorbedLaw t).real
        (Ici (x.val : EReal)) := by
  let Y := F.actual ⟨y.val,mem_insert_of_mem wall y.property⟩
  let μ := Y.absorbedLaw t
  have hPath : Measurable (Y.absorbedPath t) :=
    Y.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hPath.aemeasurable).mpr inferInstance
  have hAtom := Y.absorbedLaw_singleton_of_mem R D ht (mem_insert_of_mem wall x.property)
  have hMass := scalar_measureReal_Iic_add_Ici_of_no_atom μ (x.val : EReal) measurableSet_Ici hAtom
  rw [F.reverse_absorbedRealCDF_eq_one_sub G hNull R D L hb hρ hnoise hc hk hq hEnd ht x y,
    F.absorbedRealCDF_apply (mem_insert_of_mem wall y.property)]
  change 1-μ.real (Iic (x.val : EReal)) = μ.real (Ici (x.val : EReal))
  linarith only [hMass]

include F hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- The actual full absorbed row is jointly continuous in positive time,
interior start, and interior terminal threshold. -/
theorem reverse_absorbedRealCDF_joint_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => G.absorbedRealCDF w.1.toNNReal w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
  let e (w : ℝ × ℝ × ℝ) := (w.1,w.2.2,w.2.1)
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
  have hm : MapsTo e (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
    fun _ h => ⟨h.1,h.2.2,h.2.1⟩
  apply (continuousOn_const.sub ((F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hnoise
    hc hk hq hEnd).comp he.continuousOn hm)).congr
  intro w hw
  exact F.reverse_absorbedRealCDF_eq_one_sub G hNull R D L hb hρ hnoise hc hk hq hEnd
    (Real.toNNReal_pos.mpr hw.1) ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩

include hq hEnd in
/-- The genuine starting derivative of the full absorbed row is minus
the actual reflected dual Lebesgue density, with the arguments exchanged. -/
theorem reverse_absorbedRealCDF_start_hasDerivAt {t : ℝ≥0} (ht : 0 < t)
    (u v x y : I) (huv : u.val < v.val) :
    HasDerivAt (fun z => G.absorbedRealCDF t z y.val)
      (-F.averagedDensity G hNull R D L hb hρ hnoise hc hk t u v y.val x.val) x.val := by
  have hd := (hasDerivAt_const x.val (1 : ℝ)).sub
    (F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v y x huv)
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds x.property] with z hz
  exact F.reverse_absorbedRealCDF_eq_one_sub G hNull R D L hb hρ hnoise hc hk hq hEnd ht ⟨z,hz⟩ y

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
