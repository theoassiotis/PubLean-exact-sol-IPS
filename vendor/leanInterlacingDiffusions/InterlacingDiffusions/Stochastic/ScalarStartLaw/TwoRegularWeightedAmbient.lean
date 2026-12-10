module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignClosedTerminal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockWeightedInitial

/-! The physical two-wall weighted projection as an ambient measure identity. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
set_option quotPrecheck false
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

private theorem map_snd_actualTwoRegular_weightedUnequalDensity_of_strictTerminal {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ J) (hOrder : Monotone x) :
    let T : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z |
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n ∈ interiorStrictChamber I (2*n+1)}
    let ν : Measure ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := volume.restrict T
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  intro T ν μ q
  let S := (strictFibre x) ×ˢ T
  have hY := measurableSet_strictFibre x
  have hRestrict : (volume : Measure (Fin n → ℝ)).restrict (fibre x) =
      volume.restrict (strictFibre x) :=
    Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm
  have hμ : μ = volume.restrict (strictFibre x) := hRestrict
  have hRank : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → ℝ) =>
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n) := by
    apply continuous_pi
    intro i
    cases h : unequalFlowRankEquiv n i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
  have hW : MeasurableSet T := (isOpen_interiorStrictChamber R.isOpen (2*n+1)).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hInside (y : Fin n → ℝ) (hy : y ∈ strictFibre x) (i : Fin n) : y i ∈ I :=
    ⟨(hx i.castSucc).1.trans_lt (hy i).1,(hy i).2.trans_le (hx i.succ).2⟩
  have hTerm (z : (Fin (n+1) → ℝ) × (Fin n → ℝ)) (hz : z ∈ T) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inl i)),
      fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inr i))⟩
  have hCont : ContinuousOn q S := by
    let e (yz : (Fin n → ℝ) × ((Fin (n+1) → ℝ) × (Fin n → ℝ))) :=
      ((t : ℝ),(x,yz.1),yz.2)
    have he : Continuous e := continuous_const.prodMk
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have hD := (F.actualTwoRegularBlockDensity_continuousOn_positive hlu hNull Lb hb R G hc
      (fun i j => if i.val ≤ j.val then 1 else 0)).comp (f := e) he.continuousOn
      (s := S) (fun yz hyz =>
        ⟨NNReal.coe_pos.mpr ht,⟨mem_univ_pi.mpr hx,mem_univ_pi.mpr (hInside _ hyz.1)⟩,
          mem_univ_pi.mpr (hTerm _ hyz.2).1,mem_univ_pi.mpr (hTerm _ hyz.2).2⟩)
    have hM : ContinuousOn (fun yz : (Fin n → ℝ) × ((Fin (n+1) → ℝ) × (Fin n → ℝ)) =>
        ∏ i, mhat (yz.1 i)) S := by
      apply continuousOn_finsetProd
      intro i _
      exact (R.scaleDensity_continuousOn hc 1).comp
        ((continuous_apply i).comp continuous_fst).continuousOn
        (fun yz hz => hInside yz.1 hz.1 i)
    simpa only [q,e,Pi.mul_def,Function.comp_def,Real.toNNReal_coe,BlockFormula.unequalDensity_eq_diffusionBlockDensity]
      using hM.mul hD
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z) (hz : z ∈ T) :
      ∀ᵐ y ∂volume.restrict (strictFibre x), 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have hWeak : unequalInterlaces x y := fun i => ⟨(hy i).1.le,(hy i).2.le⟩
    have h := F.actualTwoRegularBlockDensity_nonneg_weak hlu hNull Lb hb R G hc (unequalFlowRankEquiv n) ht x z.1 y z.2 hx
      (hTerm z hz).1 (hInside y hy) (hTerm z hz).2 (monotone_unequalFlowRankEquiv hWeak) hz.1
    have hBlock : 0 ≤ BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x z.1 y z.2 := by
      simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,unequalFlowRankEquiv_symm_val,
        unequalFlowRankShift_upperRight] using h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c one_pos (y i)).le)) hBlock
  change Measure.map Prod.snd ((μ.prod (volume.restrict T)).withDensity _) = _
  rw [hμ, Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S T (fun _ => strictFibre x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  change Integrable (fun y => q (y,z)) (volume.restrict (strictFibre x)) ∧
    (∫ y, q (y,z) ∂volume.restrict (strictFibre x)) = _
  rw [← hRestrict]
  exact F.integral_actualTwoRegular_weighted_unequalDensity hlu hNull Lb hb R G hc ht x z.1 z.2 hx (hTerm z hz).1 (hTerm z hz).2 hOrder

/-- Positive-measure form of (25) with precisely the literal terminal
reference measure on the weak live carrier. -/
theorem map_snd_actualTwoRegular_weightedUnequalDensity_terminalInterlacing {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ J) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  have hW := volume_restrict_strictRanked_eq_terminalInterlacing (unequalFlowRankEquiv n) I
    {z | unequalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalUnequal
    (fun _ hz => monotone_unequalInterlaces_Y hz)
  simpa only [hW] using F.map_snd_actualTwoRegular_weightedUnequalDensity_of_strictTerminal hlu hNull Lb hb R G hc ht x hx hOrder

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
