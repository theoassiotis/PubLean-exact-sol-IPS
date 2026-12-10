module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardLaw
public import MatrixBougerol.PicardLawTransportBrownian

/-! Transport of actual two-wall reflected paths across Brownian bases. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
  {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hB' : IsBrownianReal B' Q} {hB'a : StronglyAdapted 𝒢 B'}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {hind' : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B' t ω-B' s ω) inferInstance) (𝒢 s) Q}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (G : ScalarTwoRegularSiegmundFamily Q B' hB' 𝒢 hB'a hind' E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hNull' : ∀ N : Set Ω', Q N = 0 → MeasurableSet[𝒢 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))

include hlu hNull hNull' hb in
/-- The actual capped reflected path has the same law on any of the
strong Brownian bases with the same scalar start and coefficients. -/
theorem reflected_cappedPathLaw_eq_of_brownian_bases (x : Icc l u) (T : ℝ≥0) :
    Measure.map (fun ω s => (F.reflected x).path (min s T) ω) P =
      Measure.map (fun ω s => (G.reflected x).path (min s T) ω) Q := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let : Q.IsComplete := ⟨fun N hN => 𝒢.le 0 N (hNull' N hN)⟩
  let σ (r : ℝ) := Real.sqrt (2*a r)
  obtain ⟨Ls,hs,hbc⟩ := noise_and_drift_lipschitz hlu L hb E
  obtain ⟨Cs,hse,_,hsB⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Ls hs
  obtain ⟨Cb,hbe,_,hbB⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le L hbc
  obtain ⟨Z,hZ⟩ := F.exists_picardAgreement hlu hNull L Ls Cs Cb hse hbe hsB hbB T
  obtain ⟨Z',hZ'⟩ := G.exists_picardAgreement hlu hNull' L Ls Cs Cb hse hbe hsB hbB T
  have hDriver := MatrixBougerol.PicardLawTransportBrownian.brownian_path_identDistrib
    hB.toIsPreBrownianReal hB'.toIsPreBrownianReal
    (fun s => ((hBa s).mono (ℱ.le s)).measurable) (fun s => ((hB'a s).mono (𝒢.le s)).measurable)
  let lift (w : ℝ≥0 → ℝ) := (w,x.val)
  have hLift : Measurable lift := measurable_id.prodMk measurable_const
  have h := ((fixedWallPicardPrefix_joint_identDistrib hbe.continuous hlu (Z x) (Z' x)
    (hDriver.comp hLift)).comp measurable_snd).map_eq
  have hPath :
      (fun ω s => (Z x).solution.path (min s T) ω) =ᵐ[P]
        (fun ω s => (F.reflected x).path (min s T) ω) :=
    (hZ x).mono (fun _ hω => funext (fun s => hω (min s T) (min_le_right _ _)))
  have hPath' :
      (fun ω s => (Z' x).solution.path (min s T) ω) =ᵐ[Q]
        (fun ω s => (G.reflected x).path (min s T) ω) :=
    (hZ' x).mono (fun _ hω => funext (fun s => hω (min s T) (min_le_right _ _)))
  exact (Measure.map_congr hPath).symm.trans (h.trans (Measure.map_congr hPath'))

include hNull' in
/-- The unrestricted real terminal law of the actual reflected
coordinate is intrinsic to its closed start and coefficients. -/
theorem ambientReflectedTimeKernel_eq_of_brownian_bases (x : Icc l u) (t : ℝ≥0) :
    F.ambientReflectedTimeKernel hlu hNull L hb t x.val =
      Q.map ((G.reflected x).path t) := by
  change ((F.reflectedTimeLaw hlu t (projIcc l u hlu.le x.val)).map Subtype.val) = _
  rw [projIcc_of_mem hlu.le x.property,F.map_reflectedTimeLaw_coe hlu]
  have h := F.reflected_cappedPathLaw_eq_of_brownian_bases G hlu hNull hNull' L hb x t
  have hm : Measurable (fun ω s => (F.reflected x).path (min s t) ω) :=
    Measurable.of_eval fun s => (((F.reflected x).path_adapted (min s t)).mono (ℱ.le _)).measurable
  have hm' : Measurable (fun ω s => (G.reflected x).path (min s t) ω) :=
    Measurable.of_eval fun s => (((G.reflected x).path_adapted (min s t)).mono (𝒢.le _)).measurable
  have hEval := congrArg (Measure.map (fun w : ℝ≥0 → ℝ => w t)) h
  rw [Measure.map_map (measurable_pi_apply t) hm,Measure.map_map (measurable_pi_apply t) hm'] at hEval
  simpa only [Function.comp_def,min_self] using hEval

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
