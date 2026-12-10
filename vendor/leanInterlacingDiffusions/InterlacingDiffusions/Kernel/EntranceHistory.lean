module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Kernel.IntertwinedEntranceLaw
import Mathlib.Tactic

/-! Full positive-time observation history for a supplied actual entrance
process. Starting below any finite collection of positive observation times
suffices for the full positive-past conditional law, by the pi-lambda bridge.
No process construction or Markov property is assumed for a projection. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- The literal transition family after the deterministic positive shift e. -/
def entranceShiftTransitions {A : Type*} [MeasurableSpace A]
    (P : MarkovTransitionFamily A) (e : ℝ≥0) : MarkovTransitionFamily A where
  kernel s t := P.kernel (e+s) (e+t)
  markov _ _ := inferInstance
  identity s := P.identity (e+s)
  composition s t u hst htu := P.composition _ _ _ (by simpa only [add_comm] using add_le_add_left hst e)
    (by simpa only [add_comm] using add_le_add_left htu e)

/-- All positive observation times up to and including s; time zero is not
silently included when the state carrier describes only interior rows. -/
@[instance_reducible] def entranceHistorySpace {Ω A : Type*} [MeasurableSpace A]
    (X : ℝ≥0 → Ω → A) (s : ℝ≥0) : MeasurableSpace Ω :=
  observationSpace (fun r : Ioc (0 : ℝ≥0) s => X r.val)

/-- Actual bounded-test Markov conditional law in the whole positive past. -/
def HasEntranceHistoryMarkovProperty {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → A) (P : MarkovTransitionFamily A) : Prop :=
  ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : A → ℝ, Measurable f →
    ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      μ[(fun ω => f (X t ω)) | entranceHistorySpace X s] =ᵐ[μ]
        fun ω => ∫ a, f a ∂P.kernel s t (X s ω)

lemma entranceHistorySpace_le {Ω A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace A]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t)) (s : ℝ≥0) : entranceHistorySpace X s ≤ mΩ :=
  observationSpace_le _ (fun r => hX r.val)

lemma measurable_entranceHistorySpace_current {Ω A : Type*} [MeasurableSpace A]
    (X : ℝ≥0 → Ω → A) (s : ℝ≥0) (hs : 0 < s) :
    Measurable[entranceHistorySpace X s] (X s) :=
  measurable_observationSpace (fun r : Ioc (0 : ℝ≥0) s => X r.val) ⟨s,hs,le_rfl⟩

lemma exists_positive_le_finite_history {s : ℝ≥0} (hs : 0 < s)
    (I : Finset (Ioc (0 : ℝ≥0) s)) :
    ∃ e : ℝ≥0, 0 < e ∧ e ≤ s ∧ ∀ r ∈ I, e ≤ r.val := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨s,hs,le_rfl,by simp⟩
  | @insert r I hr ih =>
    obtain ⟨e,he,hes,heI⟩ := ih
    refine ⟨min e r.val,lt_min he r.property.1,(min_le_left _ _).trans hes,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (heI q hq)

/-- Full natural-filtration Markov laws after every positive shift imply the
conditional law in the entire positive observation history. The proof uses
all finite positive histories, not merely a fixed shift or finite schedule. -/
theorem entranceHistoryMarkov_of_shifted_natural_markov
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (P : MarkovTransitionFamily A)
    (hshift : ∀ e : ℝ≥0, 0 < e → HasNaturalMarkovProperty μ (fun u => X (e+u))
      (fun u => hX (e+u)) (entranceShiftTransitions P e)) :
    HasEntranceHistoryMarkovProperty μ X P := by
  intro s t hs hst f hf C hC
  let g := fun ω => ∫ a, f a ∂P.kernel s t (X s ω)
  have hgK : StronglyMeasurable (fun a => ∫ b, f b ∂P.kernel s t a) := hf.stronglyMeasurable.integral_kernel
  have hg : Integrable g μ := markov_bounded_integrable μ g
    (hgK.measurable.comp (hX s).measurable) C (fun ω => markov_kernel_integral_bound _ f C hC _)
  have hfi : Integrable (fun ω => f (X t ω)) μ := markov_bounded_integrable μ _
    (hf.comp (hX t).measurable) C (fun _ => hC _)
  have hgm : AEStronglyMeasurable[entranceHistorySpace X s] g μ :=
    (hgK.comp_measurable (measurable_entranceHistorySpace_current X s hs)).aestronglyMeasurable
  apply condExp_iSup_of_finite_intersections μ
    (fun r : Ioc (0 : ℝ≥0) s => (inferInstance : MeasurableSpace A).comap (X r.val))
    (fun r => (hX r.val).measurable.comap_le) _ g hfi hg hgm
  intro I V hV
  obtain ⟨e,he,hes,heI⟩ := exists_positive_le_finite_history hs I
  let F := Filtration.natural (fun u => X (e+u)) (fun u => hX (e+u))
  have hset : MeasurableSet[F (s-e)] (⋂ r ∈ I, V r) := by
    apply Finset.measurableSet_biInter
    intro r hr
    have hm := (Filtration.stronglyAdapted_natural (fun u => hX (e+u)) (r.val-e)).mono
      (F.mono (tsub_le_tsub_right r.property.2 e))
    have hm' : StronglyMeasurable[F (s-e)] (X r.val) := by
      simpa only [add_tsub_cancel_of_le (heI r hr)] using hm
    exact hm'.measurable.comap_le _ (hV r hr)
  have hcond := hshift e he (s-e) (t-e) (tsub_le_tsub_right hst e) f hf C hC
  have het : e ≤ t := hes.trans hst
  have hcond' : μ[(fun ω => f (X t ω)) | F (s-e)] =ᵐ[μ] g := by
    simpa only [entranceShiftTransitions,add_tsub_cancel_of_le hes,add_tsub_cancel_of_le het] using hcond
  calc
    (∫ ω in ⋂ r ∈ I, V r, g ω ∂μ) = ∫ ω in ⋂ r ∈ I, V r, μ[(fun ω => f (X t ω)) | F (s-e)] ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hcond'.symm)
    _ = ∫ ω in ⋂ r ∈ I, V r, f (X t ω) ∂μ := setIntegral_condExp (F.le _) hfi hset

end InterlacingDiffusions
