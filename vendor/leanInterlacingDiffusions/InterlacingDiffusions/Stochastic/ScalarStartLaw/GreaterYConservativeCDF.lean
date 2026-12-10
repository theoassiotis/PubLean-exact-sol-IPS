module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCDF
public import InterlacingDiffusions.Stochastic.ScalarInteriorAtomlessness

/-! For opposite unequal sizes, both nonentrance tests on the primal
give nonarrival of the dual at both physical ends. The full primal CDF
is the upper tail of the actual conservative interior dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)


variable {v : ℝ} (hv : v ∈ I)
  (hNl : scalarFellerLowerN a b I c k v = ⊤)
  (hNu : scalarFellerUpperN a b I c k v = ⊤)

include R hc hk hv hNl hNu in
/-- Both primal nonentrance tests make every interior dual coordinate
conservative for its genuine lifetime. -/
theorem dual_lifetime_eq_top_ae_of_both_primalN (y : I) :
    ∀ᵐ ω ∂P, (G.interior y).lifetime ω = ⊤ := by
  let kD := 1/(a c*k)
  have hkD : 0 < kD := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  exact (G.interior y).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R.dual hc hkD hv
    ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans hNl)
    ((R.dual_fellerUpperSigma_eq_upperN hc hk hv).trans hNu)

include R hNull hc hk hv hNl hNu in
theorem absorbedRealCDF_eq_dual_kernel_tail_of_both_primalN
    (x y : I) (t : ℝ≥0) :
    F.absorbedRealCDF t x.val y.val = (G.kernel R.dual (y,t)).real (Ici x.val) := by
  have hn := dual_lifetime_eq_top_ae_of_both_primalN G R hc hk hv hNl hNu y
  let U := G.interior y
  have hm : Measurable (U.path t) := ((U.path_adapted t).mono (ℱ.le t)).measurable
  have hAlive : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < U.lifetime ω := by
    filter_upwards [hn] with ω he
    change (t : WithTop ℝ≥0) < (G.interior y).lifetime ω
    rw [he]
    exact WithTop.coe_lt_top t
  rw [F.absorbedRealCDF_apply x.property,
    lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc (fun N _ hN => hNull N hN)
      hk hv (Or.inr hNl) (Or.inr hNu) x y t,G.kernel_apply R.dual]
  change (U.absorbedLaw t).real (Ici (x.val : EReal)) = (U.killedLaw t).real (Ici x.val)
  have habs : U.absorbedPath t =ᵐ[P] fun ω => (U.path t ω : EReal) := by
    filter_upwards [hAlive] with ω ha
    exact ite_eq_left ha
  have hMe : Measurable (fun ω => (U.path t ω : EReal)) :=
    continuous_coe_real_ereal.measurable.comp hm
  unfold ScalarInteriorFamily.absorbedLaw ScalarInteriorFamily.killedLaw
  rw [Measure.map_congr habs,Measure.restrict_eq_self_of_ae_mem (show
      ∀ᵐ ω ∂P, ω ∈ {ω | (t : WithTop ℝ≥0) < U.lifetime ω} from hAlive),measureReal_def,measureReal_def,
    Measure.map_apply hMe measurableSet_Ici,
    Measure.map_apply hm measurableSet_Ici]
  congr 2
  ext ω
  exact EReal.coe_le_coe_iff

include G R hNull hc hk hv hNl hNu in
theorem continuousOn_absorbedRealCDF_of_both_primalN :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F.absorbedRealCDF q.1.1.toNNReal q.1.2 q.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  let A : Set ((ℝ × ℝ) × ℝ) := (Ioi (0 : ℝ) ×ˢ I) ×ˢ I
  let T := {t : ℝ≥0 // 0 < t}
  let e (q : A) : (I × T) × ℝ :=
    ((⟨q.val.2,q.property.2⟩,⟨q.val.1.1.toNNReal,Real.toNNReal_pos.mpr q.property.1.1⟩),q.val.1.2)
  have he : Continuous e := by
    apply Continuous.prodMk _ ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)
    apply Continuous.prodMk
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_real_toNNReal.comp ((continuous_fst.comp continuous_fst).comp
        continuous_subtype_val)).subtype_mk _
  let D (q : A) := (G.kernel R.dual ((e q).1.1,(e q).1.2.val)).real (Iic q.val.1.2)
  have hD : Continuous D := (G.continuous_cumulative_kernel_posTime R.dual hNull).comp he
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (continuous_const.sub hD).congr
  intro q
  let y := (e q).1.1
  let t := (e q).1.2.val
  let ν := G.kernel R.dual (y,t)
  have hn := dual_lifetime_eq_top_ae_of_both_primalN G R hc hk hv hNl hNu y
  have hAlive : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < (G.interior y).lifetime ω := by
    filter_upwards [hn] with ω h
    rw [h]
    exact WithTop.coe_lt_top t
  have hProb : IsProbabilityMeasure ν := by
    rw [show ν = (G.interior y).killedLaw t from G.kernel_apply R.dual y t]
    unfold ScalarInteriorFamily.killedLaw
    rw [Measure.restrict_eq_self_of_ae_mem (show
      ∀ᵐ ω ∂P, ω ∈ {ω | (t : WithTop ℝ≥0) < (G.interior y).lifetime ω} from hAlive)]
    exact (Measure.isProbabilityMeasure_map_iff
      (((G.interior y).path_adapted t).mono (ℱ.le t)).measurable.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν := hProb
  have hAtom : ν {q.val.1.2} = 0 :=
    (G.interior y).killedLaw_singleton_of_regular R.dual (e q).1.2.property q.val.1.2
  have hTail : ν.real (Ici q.val.1.2) = 1 - D q := by
    change ν.real (Ici q.val.1.2) = 1 - ν.real (Iic q.val.1.2)
    have hEqual : ν.real (Ici q.val.1.2) = ν.real (Ioi q.val.1.2) :=
      congrArg ENNReal.toReal (measure_congr (Ioi_ae_eq_Ici' hAtom).symm)
    rw [hEqual,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]
  exact ((absorbedRealCDF_eq_dual_kernel_tail_of_both_primalN F G R hNull hc hk hv hNl hNu
    ⟨q.val.1.2,q.property.1.2⟩ y t).trans hTail).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
