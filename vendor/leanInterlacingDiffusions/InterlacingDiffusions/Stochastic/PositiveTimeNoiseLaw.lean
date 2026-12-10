module

public import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Recover the law of the accumulated Brownian coordinate on the
punctured path space by comparing whole centered restart tails. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {E G : Type*}

/-- The additive projection of a continuous restart record. -/
def additiveRecord {T : Type*} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace G]
    (p : C(T,E × G)) : C(T,G) :=
  (⟨Prod.snd,continuous_snd⟩ : C(E × G,G)).comp p

@[simp] theorem additiveRecord_apply {T : Type*} [TopologicalSpace T]
    [TopologicalSpace E] [TopologicalSpace G] (p : C(T,E × G)) (t : T) :
    additiveRecord p t = (p t).2 := rfl

/-- Center only the additive coordinate of a full path at the specified time. -/
def centerAdditive [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G]
    (s : ℝ≥0) (p : C(ℝ≥0,G)) : C(ℝ≥0,G) :=
  ⟨fun t => p t - p s,p.continuous.sub continuous_const⟩

@[simp] theorem centerAdditive_apply [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G]
    (s : ℝ≥0) (p : C(ℝ≥0,G)) (t : ℝ≥0) :
    centerAdditive s p t = p t - p s := rfl

/-- Whole future increments, read from a continuous additive path. -/
def elapsedAdditive [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G]
    (s : ℝ≥0) (p : C(ℝ≥0,G)) : C(ℝ≥0,G) :=
  centerAdditive 0 (shift s p)

@[simp] theorem elapsedAdditive_apply [TopologicalSpace G] [AddCommGroup G] [ContinuousSub G]
    (s : ℝ≥0) (p : C(ℝ≥0,G)) (t : ℝ≥0) :
    elapsedAdditive s p t = p (s+t) - p s := by simp [elapsedAdditive]

section Measurability

variable [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup G] [ContinuousSub G]

omit [SecondCountableTopology E] [AddCommGroup G] [ContinuousSub G] in
@[fun_prop] theorem measurable_additiveRecord {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [SecondCountableTopology T] :
    Measurable (additiveRecord (T := T) (E := E) (G := G)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t).snd

@[fun_prop] theorem measurable_centerAdditive (s : ℝ≥0) :
    Measurable (centerAdditive (G := G) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)

@[fun_prop] theorem measurable_elapsedAdditive (s : ℝ≥0) :
    Measurable (elapsedAdditive (G := G) s) :=
  (measurable_centerAdditive 0).comp (measurable_shift s)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- If each centered Brownian restart has the same whole-path driver law,
the joint accumulated driver, anchored at one positive time, has exactly
the law of the full driver centered at that time and then restricted to
positive times. The other coordinates need not identify the driver. -/
theorem map_additiveRecord_eq_of_centered_tails
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (hPos : ∀ n, 0 < a n)
    (ν : Measure C(PositiveTime,E × G)) [IsProbabilityMeasure ν]
    (μ : Measure C(ℝ≥0,G))
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨a 0,hPos 0⟩).2 = 0)
    (hTail : ∀ n,
      (ν.map (restrictCentered ⟨a n,hPos n⟩)).map additiveRecord =
        μ.map (elapsedAdditive (a n))) :
    ν.map additiveRecord = μ.map (puncture ∘ centerAdditive (a 0)) := by
  apply measure_eq_of_restrict_eq a hLim hPos
  intro n
  let s : PositiveTime := ⟨a n,hPos n⟩
  let e := a 0-a n
  have he : a n+e = a 0 := add_tsub_cancel_of_le (hAnti (Nat.zero_le n))
  have hObs : restrict s ∘ additiveRecord =ᵐ[ν]
      centerAdditive e ∘ additiveRecord ∘ restrictCentered s := by
    filter_upwards [hAnchor] with p hp
    ext t
    have hTime : (⟨s.val+e,s.property.trans_le (show s.val ≤ s.val+e from le_self_add)⟩ : PositiveTime) =
        ⟨a 0,hPos 0⟩ := Subtype.ext he
    simp only [Function.comp_apply,restrict_apply,additiveRecord_apply,centerAdditive_apply,
      restrictCentered,recenter_apply,show s.val+0 = s.val by simp]
    change (p ⟨a n+t,_⟩).2 = ((p ⟨a n+t,_⟩).2 - (p s).2) -
      ((p ⟨s.val+e,_⟩).2 - (p s).2)
    rw [hTime,hp]
    abel
  have hRef : (restrict s : C(PositiveTime,G) → C(ℝ≥0,G)) ∘
      puncture ∘ centerAdditive (a 0) =
      centerAdditive e ∘ elapsedAdditive (a n) := by
    funext p
    ext t
    simp only [Function.comp_apply,restrict_apply,puncture,ContinuousMap.restrict_apply,
      centerAdditive_apply,elapsedAdditive_apply,he]
    change p (a n+t) - p (a 0) = (p (a n+t)-p (a n))-(p (a 0)-p (a n))
    abel
  rw [Measure.map_map (measurable_restrict _) measurable_additiveRecord,
    Measure.map_congr hObs,
    ← Measure.map_map (measurable_centerAdditive _) (measurable_additiveRecord.comp (measurable_restrictCentered _)),
    ← Measure.map_map measurable_additiveRecord (measurable_restrictCentered _),
    hTail n, Measure.map_map (measurable_centerAdditive _) (measurable_elapsedAdditive _),
    Measure.map_map (measurable_restrict _) (measurable_puncture.comp (measurable_centerAdditive _)),hRef]

variable [CompleteSpace G]

/-- The anchored punctured noise can be recovered as a measurable full
path that starts at zero and has the original whole driver law. -/
theorem exists_attach_additiveRecord_of_centered_tails
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (hPos : ∀ n, 0 < a n)
    (ν : Measure C(PositiveTime,E × G)) [IsProbabilityMeasure ν]
    (μ : Measure C(ℝ≥0,G))
    (hZero : ∀ᵐ p ∂μ, p 0 = 0)
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨a 0,hPos 0⟩).2 = 0)
    (hTail : ∀ n,
      (ν.map (restrictCentered ⟨a n,hPos n⟩)).map additiveRecord =
        μ.map (elapsedAdditive (a n))) :
    ∃ B : C(PositiveTime,E × G) → C(ℝ≥0,G), Measurable B ∧ ν.map B = μ ∧
      (∀ p, B p 0 = 0) ∧
      ∀ᵐ p ∂ν, ∀ t : PositiveTime, (p t).2 = B p t.val - B p (a 0) := by
  let S : Set C(ℝ≥0,G) := {p | p 0 = 0}
  have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  let : PolishSpace S := hS.polishSpace
  let P := μ.comap (Subtype.val : S → C(ℝ≥0,G))
  have hP : P.map Subtype.val = μ := by
    rw [show P = _ from rfl,map_comap_subtype_coe hS.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ p ∂μ, p ∈ S from hZero)
  let U (q : S) := puncture (centerAdditive (a 0) q.val)
  have hUm : Measurable U :=
    measurable_puncture.comp ((measurable_centerAdditive _).comp measurable_subtype_coe)
  have hInj : Injective U := by
    intro p q hpq
    have hEq_at (t : ℝ≥0) (ht : 0 < t) :
        p.val t - p.val (a 0) = q.val t - q.val (a 0) :=
      congrArg (fun f : C(PositiveTime,G) => f ⟨t,ht⟩) hpq
    have hLp : Tendsto (fun n => p.val (a n) - p.val (a 0)) atTop (𝓝 (p.val 0 - p.val (a 0))) :=
      ((p.val.continuous.sub continuous_const).continuousAt (x := 0)).tendsto.comp hLim
    have hLq : Tendsto (fun n => q.val (a n) - q.val (a 0)) atTop (𝓝 (q.val 0 - q.val (a 0))) :=
      ((q.val.continuous.sub continuous_const).continuousAt (x := 0)).tendsto.comp hLim
    have hAt0 := tendsto_nhds_unique hLp (hLq.congr fun n => (hEq_at (a n) (hPos n)).symm)
    have hCenter : p.val (a 0) = q.val (a 0) := by
      simpa only [show p.val 0 = 0 from p.property,show q.val 0 = 0 from q.property,
        zero_sub,neg_inj] using hAt0
    apply Subtype.ext
    ext t
    by_cases ht : 0 < t
    · have he := hEq_at t ht
      rw [hCenter] at he
      exact (sub_add_cancel _ _).symm.trans
        ((congrArg (· + q.val (a 0)) he).trans (sub_add_cancel _ _))
    · have h₀ : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
      rw [h₀]
      exact p.property.trans q.property.symm
  have hEmb : MeasurableEmbedding U := hUm.measurableEmbedding hInj
  let z₀ : S := ⟨ContinuousMap.const _ 0,rfl⟩
  let inverse := Function.extend U id (fun _ => z₀)
  have hM : Measurable inverse := hEmb.measurable_extend measurable_id measurable_const
  have hInv (q : S) : inverse (U q) = q := hInj.extend_apply _ _ _
  have hLaw : ν.map additiveRecord = P.map U := by
    rw [map_additiveRecord_eq_of_centered_tails a hAnti hLim hPos ν μ hAnchor hTail,
      ← hP,Measure.map_map (measurable_puncture.comp (measurable_centerAdditive _)) measurable_subtype_coe]
    rfl
  let B := (Subtype.val : S → C(ℝ≥0,G)) ∘ inverse ∘
    additiveRecord (T := PositiveTime) (E := E)
  have hBM : Measurable B := measurable_subtype_coe.comp (hM.comp measurable_additiveRecord)
  refine ⟨B,hBM,?_,fun p => (inverse (additiveRecord p)).property,?_⟩
  · change ν.map (((Subtype.val : S → C(ℝ≥0,G)) ∘ inverse) ∘ additiveRecord) = μ
    rw [← Measure.map_map (measurable_subtype_coe.comp hM) measurable_additiveRecord,hLaw,
      Measure.map_map (measurable_subtype_coe.comp hM) hUm]
    convert hP using 2
    funext q
    exact congrArg Subtype.val (hInv q)
  · have hGood : MeasurableSet {p | U (inverse p) = p} :=
      measurableSet_eq_fun (hUm.comp hM) measurable_id
    have hAe : ∀ᵐ p ∂P.map U, U (inverse p) = p :=
      (ae_map_iff hUm.aemeasurable hGood).mpr (Eventually.of_forall fun q => by rw [hInv])
    rw [← hLaw] at hAe
    filter_upwards [(ae_map_iff measurable_additiveRecord.aemeasurable hGood).mp hAe] with p hp t
    exact (congrArg (fun f : C(PositiveTime,G) => f t) hp).symm

end Measurability

/-- The continuous law of the constructed finite Brownian drivers,
including jointly stationary centered tails. -/
theorem exists_constructedBrownianDriver_continuousLaw (ι : Type*) [Fintype ι] :
    let Ω := ConstructedBrownianDriverSpace ι
    let Q := constructedBrownianDriverMeasure ι
    let B := constructedBrownianDriver ι
    ∃ F : Ω → C(ℝ≥0,ι → ℝ), Measurable F ∧
      (∀ᵐ ω ∂Q, ∀ t i, F ω t i = B i t ω) ∧
      (∀ᵐ p ∂Q.map F, p 0 = 0) ∧
      ∀ s : ℝ≥0, (Q.map F).map (elapsedAdditive s) = Q.map F := by
  intro Ω Q B
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability ι
  let ℱ := constructedBrownianDriverFiltration ι
  have hC := constructedBrownianDrivers_contract ι
  have hBm (i t) : Measurable (B i t) := ((hC.2.1 i t).mono (ℱ.le t)).measurable
  let X (t : ℝ≥0) (ω : Ω) (i : ι) := B i t ω
  have hXm (t) : Measurable (X t) := Measurable.of_eval fun i => hBm i t
  have hXc : ∀ᵐ ω ∂Q, Continuous (fun t => X t ω) :=
    (ae_all_iff.mpr fun i => (hC.1 i).cont).mono fun ω hω => continuous_pi hω
  obtain ⟨F,hF,hXF⟩ := ScalarStartLaw.exists_measurable_continuous_path_of_eval Q X hXm hXc
  have hPoint : ∀ᵐ ω ∂Q, ∀ t i, F ω t i = B i t ω := hXF.mono fun _ h t i => congrFun (h t) i
  refine ⟨F,hF,hPoint,?_,?_⟩
  · apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
    filter_upwards [hPoint,ae_all_iff.mpr (fun i => (hC.1 i).eval_zero_ae_eq_zero)] with ω ho h0
    exact funext fun i => (ho 0 i).trans (h0 i)
  · intro s
    let P := Q.map F
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    change P.map (elapsedAdditive s) = P
    apply ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
    intro A
    let R (p : C(ℝ≥0,ι → ℝ)) (j : A) := p j.val
    let restrict₀ (p : ℝ≥0 → ι → ℝ) (j : A) := p j.val
    have hR : Measurable R := Measurable.of_eval fun j => ContinuousMap.measurable_eval j.val
    have hrr : Measurable restrict₀ := Measurable.of_eval fun j => measurable_pi_apply j.val
    have hID := (brownianVectorFuture_identDistrib_const hC.1 hBm
      (constructedBrownianDrivers_iIndepFun_paths ι) s).comp hrr
    have hFuture : R ∘ elapsedAdditive s ∘ F =ᵐ[Q]
        restrict₀ ∘ brownianFuture X (fun _ => s) := by
      filter_upwards [hXF] with ω hω
      funext j i
      simp only [Function.comp_apply,R,elapsedAdditive_apply,Pi.sub_apply,restrict₀,
        brownianFuture, hω]
    have hInitial : R ∘ F =ᵐ[Q] fun ω => restrict₀ (fun t => X t ω) := by
      filter_upwards [hXF] with ω hω
      funext j
      exact hω j.val
    change (P.map (elapsedAdditive s)).map R = P.map R
    rw [Measure.map_map hR (measurable_elapsedAdditive s),Measure.map_map
      (hR.comp (measurable_elapsedAdditive s)) hF,Measure.map_map hR hF]
    exact (Measure.map_congr hFuture).trans (hID.map_eq.trans (Measure.map_congr hInitial).symm)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
