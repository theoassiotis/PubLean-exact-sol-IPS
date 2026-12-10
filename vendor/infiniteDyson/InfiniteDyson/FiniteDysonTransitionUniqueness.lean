module

public import InfiniteDyson.FiniteDysonTransitionLaw
public import Mathlib.MeasureTheory.PiSystem

/-! Conditional Gaussian transitions determine all finite cylinders of the
ordered process from its deterministic initial row. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function MeasurableSpace
open InterlacingDiffusions
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InfiniteDyson

private def finiteStateEvent {Ω S : Type*} (Y : Time → Ω → S)
    (J : Finset Time) (C : Time → Set S) : Set Ω :=
  ⋂ t ∈ J, Y t ⁻¹' C t

private theorem measurableSet_finiteStateEvent {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {ℱ : Filtration Time m}
    {Y : Time → Ω → S} (hY : Adapted ℱ Y)
    {J : Finset Time} {C : Time → Set S} (hC : ∀ t ∈ J, MeasurableSet (C t))
    {s : Time} (hs : ∀ t ∈ J, t ≤ s) :
    MeasurableSet[ℱ s] (finiteStateEvent Y J C) := by
  have hi (t : Time) (ht : t ∈ J) := (hY t).mono (ℱ.mono (hs t ht)) le_rfl (hC t ht)
  let : MeasurableSpace Ω := ℱ s
  exact Finset.measurableSet_biInter J hi

private theorem finiteStateEvent_insert {Ω S : Type*} (Y : Time → Ω → S) (J : Finset Time)
    (C : Time → Set S) (t : Time) :
    finiteStateEvent Y (insert t J) C = Y t ⁻¹' C t ∩ finiteStateEvent Y J C := by
  classical
  ext ω
  simp only [finiteStateEvent, mem_iInter, mem_preimage, mem_inter_iff, Finset.mem_insert]
  aesop

private theorem finiteStateEvent_update {Ω S : Type*} (Y : Time → Ω → S) (J : Finset Time)
    (C : Time → Set S) {t : Time} (ht : t ∈ J) (A : Set S) :
    finiteStateEvent Y J (Function.update C t (C t ∩ A)) =
      Y t ⁻¹' A ∩ finiteStateEvent Y J C := by
  classical
  ext ω
  simp only [finiteStateEvent, mem_iInter, mem_preimage, mem_inter_iff]
  constructor
  · intro h
    have h₀ := h t ht
    rw [update_self] at h₀
    refine ⟨h₀.2, fun r hr => ?_⟩
    by_cases he : r = t
    · simpa only [he] using h₀.1
    · simpa only [update_of_ne he] using h r hr
  · intro h r hr
    by_cases he : r = t
    · subst r
      rw [update_self]
      exact ⟨h.2 t hr, h.1⟩
    · simpa only [update_of_ne he] using h.2 r hr

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration Time m} {ℱ' : Filtration Time m'} {n : ℕ}
    {Y : Time → Ω → StrictY n} {Z : Time → Ω' → StrictY n}

/-- Same initial state and same conditional transition kernels give the same
entire path law in the cylinder sigma field. -/
theorem gaussianDyson_pathLaw_eq
    (hY : Adapted ℱ Y) (hZ : Adapted ℱ' Z)
    (hPY : HasGaussianDysonTransitions P ℱ Y)
    (hQZ : HasGaussianDysonTransitions Q ℱ' Z)
    (x : StrictY n) (h0Y : ∀ᵐ ω ∂P, Y 0 ω = x)
    (h0Z : ∀ᵐ ω ∂Q, Z 0 ω = x) :
    P.map (fun ω t => Y t ω) = Q.map (fun ω t => Z t ω) := by
  classical
  have hYm (t : Time) : Measurable (Y t) := (hY t).mono (ℱ.le t) le_rfl
  have hZm (t : Time) : Measurable (Z t) := (hZ t).mono (ℱ'.le t) le_rfl
  have hpathY : Measurable (fun ω t => Y t ω) := Measurable.of_eval hYm
  have hpathZ : Measurable (fun ω t => Z t ω) := Measurable.of_eval hZm
  have hinit : P.map (Y 0) = Q.map (Z 0) := by
    rw [Measure.map_congr h0Y, Measure.map_congr h0Z]
    simp [Measure.map_const]
  have hJ (J : Finset Time) : ∀ (C : Time → Set (StrictY n)),
      (∀ t ∈ J, MeasurableSet (C t)) →
        P (finiteStateEvent Y J C) = Q (finiteStateEvent Z J C) := by
    induction J using Finset.induction_on_max with
    | empty =>
        intro C _
        simp [finiteStateEvent]
    | insert t J hmax ih =>
        intro C hC
        have hCt : MeasurableSet (C t) := hC t (Finset.mem_insert_self t J)
        have hCJ (u : Time) (hu : u ∈ J) : MeasurableSet (C u) :=
          hC u (Finset.mem_insert_of_mem hu)
        let AY := finiteStateEvent Y J C
        let AZ := finiteStateEvent Z J C
        obtain ⟨s, hle, hAY, hAZ, hprior⟩ :
            ∃ s : Time, s ≤ t ∧ MeasurableSet[ℱ s] AY ∧ MeasurableSet[ℱ' s] AZ ∧
              (P.restrict AY).map (Y s) = (Q.restrict AZ).map (Z s) := by
          rcases J.eq_empty_or_nonempty with hJ₀ | hJ₀
          · subst J
            have hAY₀ : AY = univ := by simp [AY, finiteStateEvent]
            have hAZ₀ : AZ = univ := by simp [AZ, finiteStateEvent]
            refine ⟨0, bot_le, hAY₀ ▸ MeasurableSet.univ, hAZ₀ ▸ MeasurableSet.univ, ?_⟩
            simpa only [hAY₀, hAZ₀, Measure.restrict_univ] using hinit
          · let s := J.max' hJ₀
            have hsJ : s ∈ J := Finset.max'_mem J hJ₀
            have hleJ : ∀ r ∈ J, r ≤ s := fun r hr => Finset.le_max' J r hr
            have hps : MeasurableSet[ℱ s] AY := measurableSet_finiteStateEvent hY hCJ hleJ
            have hqs : MeasurableSet[ℱ' s] AZ := measurableSet_finiteStateEvent hZ hCJ hleJ
            refine ⟨s, (hmax s hsJ).le, hps, hqs, ?_⟩
            ext D hD
            rw [Measure.map_apply (hYm s) hD, Measure.map_apply (hZm s) hD,
              Measure.restrict_apply ((hYm s) hD), Measure.restrict_apply ((hZm s) hD)]
            change P (Y s ⁻¹' D ∩ finiteStateEvent Y J C) =
              Q (Z s ⁻¹' D ∩ finiteStateEvent Z J C)
            rw [← finiteStateEvent_update Y J C hsJ D, ← finiteStateEvent_update Z J C hsJ D]
            apply ih
            intro r hr
            by_cases he : r = s
            · subst r
              simpa only [update_self] using (hCJ s hr).inter hD
            · simpa only [update_of_ne he] using hCJ r hr
        have hnew : (P.restrict AY).map (Y t) = (Q.restrict AZ).map (Z t) := by
          rw [hPY s t hle AY hAY, hQZ s t hle AZ hAZ, hprior]
        have hval := congrArg (fun μ : Measure (StrictY n) => μ (C t)) hnew
        change (P.restrict AY).map (Y t) (C t) = (Q.restrict AZ).map (Z t) (C t) at hval
        rw [Measure.map_apply (hYm t) hCt, Measure.map_apply (hZm t) hCt,
          Measure.restrict_apply ((hYm t) hCt), Measure.restrict_apply ((hZm t) hCt)] at hval
        rw [finiteStateEvent_insert, finiteStateEvent_insert]
        exact hval
  let e (t : Time) := MeasurableSpace.comap (fun a : Time → StrictY n => a t) inferInstance
  let D := piiUnionInter (fun t => {A : Set (Time → StrictY n) | MeasurableSet[e t] A}) univ
  have hGen : (inferInstance : MeasurableSpace (Time → StrictY n)) = generateFrom D := by
    change MeasurableSpace.pi = generateFrom D
    rw [show generateFrom D = ⨆ t ∈ (univ : Set Time), e t from
      generateFrom_piiUnionInter_measurableSet e univ]
    simp [e, MeasurableSpace.pi]
  have hπ : IsPiSystem D :=
    isPiSystem_piiUnionInter _ (fun t => @isPiSystem_measurableSet _ (e t)) univ
  have : IsProbabilityMeasure (P.map (fun ω t => Y t ω)) :=
    (Measure.isProbabilityMeasure_map_iff hpathY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (fun ω t => Z t ω)) :=
    (Measure.isProbabilityMeasure_map_iff hpathZ.aemeasurable).mpr inferInstance
  apply ext_of_generate_finite D hGen hπ
  · rintro V ⟨J, _, A, hA, rfl⟩
    have hA' (t : Time) (ht : t ∈ J) :
        ∃ C : Set (StrictY n), MeasurableSet C ∧ (fun a : Time → StrictY n => a t) ⁻¹' C = A t :=
      hA t ht
    let C (t : Time) := if ht : t ∈ J then (hA' t ht).choose else univ
    have hCm (t : Time) (ht : t ∈ J) : MeasurableSet (C t) := by
      simp only [C, dite_eq_left ht]
      exact (hA' t ht).choose_spec.1
    have hAC (t : Time) (ht : t ∈ J) :
        (fun a : Time → StrictY n => a t) ⁻¹' C t = A t := by
      simp only [C, dite_eq_left ht]
      exact (hA' t ht).choose_spec.2
    have hAm : MeasurableSet (⋂ t ∈ J, A t) :=
      Finset.measurableSet_biInter J fun t ht => hAC t ht ▸ (measurable_pi_apply t) (hCm t ht)
    rw [Measure.map_apply hpathY hAm, Measure.map_apply hpathZ hAm]
    have heY : (fun ω t => Y t ω) ⁻¹' (⋂ t ∈ J, A t) = finiteStateEvent Y J C := by
      ext ω
      simp only [mem_preimage, mem_iInter, finiteStateEvent]
      exact ⟨fun h t ht => show (fun r => Y r ω) ∈ _ from hAC t ht ▸ h t ht,
        fun h t ht => show (fun r => Y r ω) ∈ _ from hAC t ht ▸ h t ht⟩
    have heZ : (fun ω t => Z t ω) ⁻¹' (⋂ t ∈ J, A t) = finiteStateEvent Z J C := by
      ext ω
      simp only [mem_preimage, mem_iInter, finiteStateEvent]
      exact ⟨fun h t ht => show (fun r => Z r ω) ∈ _ from hAC t ht ▸ h t ht,
        fun h t ht => show (fun r => Z r ω) ∈ _ from hAC t ht ▸ h t ht⟩
    rw [heY, heZ]
    exact hJ J C hCm
  · simp

end InfiniteDyson
