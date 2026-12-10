module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayRestart
public import InterlacingDiffusions.Kernel.EntranceHistoryAmbient
public import InterlacingDiffusions.Kernel.EntranceHistoryInitial

/-! Positive-time conditional laws of the physical Brownian array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

/-- Almost sure equality of entire paths transfers a conditional identity
between the original natural histories. -/
theorem condExp_natural_of_ae_path_eq {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t))
    (hEq : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) (s : ℝ≥0)
    (F G : Ω → ℝ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hGm : AEStronglyMeasurable[Filtration.natural X hX s] G μ)
    (hLaw : μ[F | Filtration.natural Y hY s] =ᵐ[μ] G) :
    μ[F | Filtration.natural X hX s] =ᵐ[μ] G := by
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.natural X hX).le s)
    hF (fun _ _ _ => hG.integrableOn) ?_ hGm
  intro A hA _
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨V,hV,rfl⟩ := hA
  let AY := (fun ω (r : Iic s) => Y r.val ω) ⁻¹' V
  have hAY : MeasurableSet[Filtration.natural Y hY s] AY := by
    rw [Filtration.natural_eq_comap]
    exact ⟨V,hV,rfl⟩
  have hAE : ((fun ω (r : Iic s) => X r.val ω) ⁻¹' V) =ᵐ[μ] AY := by
    filter_upwards [hEq] with ω he
    have hh : (fun r : Iic s => X r.val ω) = fun r : Iic s => Y r.val ω := funext fun r => he r.val
    simp only [AY,Set.mem_preimage,hh]
  calc
    _ = ∫ ω in AY, G ω ∂μ := setIntegral_congr_set hAE
    _ = ∫ ω in AY, μ[F | Filtration.natural Y hY s] ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hLaw.symm)
    _ = ∫ ω in AY, F ω ∂μ := setIntegral_condExp ((Filtration.natural Y hY).le s) hF hAY
    _ = _ := setIntegral_congr_set hAE.symm

/-- The Dyson kernel commutes with a common time translation. -/
theorem brownianGTTransitions_translate (n : ℕ) (e s t : ℝ≥0) :
    (brownianGTTransitions n).kernel (e+s) (e+t) = (brownianGTTransitions n).kernel s t := by
  change transportKernelBetween _ _ (gaussianDyson (n+1) ((e+t)-(e+s))) =
    transportKernelBetween _ _ (gaussianDyson (n+1) (t-s))
  rw [add_tsub_add_eq_tsub_left]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}

local notation "GRow" => GTInteriorRow (univ : Set ℝ)
local notation "z" => brownianGTPoint
local notation "K" => brownianGTTransitions

/-- Physical continuous rows of the closed Gelfand–Tsetlin map. -/
def brownianGTClosedRow (D : Ω → ClosedGTInputs) (n : ℕ) (t : ℝ≥0) (ω : Ω) : GTPhysicalRow n :=
  fun i => closedGTMap (D ω) n i t

private theorem measurable_closedRow_observe (n : ℕ) :
    Measurable (observationIn (z n) (id : GTPhysicalRow n → GTPhysicalRow n)) :=
  measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (n+1)).measurableSet (z n) measurable_id

/-- The original conditional law of the physical rows viewed from a time
at which their strict initial observation has the Gibbs law. -/
theorem brownianGTClosedRow_markov_after {N : ℕ} {e : ℝ≥0}
    (H : BrownianGTShiftedBasis B ℱ μ N e) (D : Ω → ClosedGTInputs)
    (hX : ∀ n t, StronglyMeasurable (brownianGTClosedRow D n t))
    (ξ : ∀ n, Ω → GRow n) (ν : Measure (GRow N)) [IsProbabilityMeasure ν]
    (hξ : ∀ n, Measurable[ℱ e] (ξ n))
    (hGibbs : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink brownianGTLink N)
    (hRead : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i, (ξ n ω).val i = closedGTMap (D ω) n i e)
    (hDrive : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i t,
      (D ω).path n i (e+t) - (D ω).path n i e = brownianGTShiftDriver B e n i t ω) :
    ∀ n ≤ N, ∀ s t : ℝ≥0, s ≤ t → ∀ f : GTPhysicalRow n → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (brownianGTClosedRow D n (e+t) ω)) |
          Filtration.natural (fun u => brownianGTClosedRow D n (e+u)) (fun u => hX n (e+u)) s] =ᵐ[μ]
          fun ω => ∫ a, f a.val ∂(K n).kernel (e+s) (e+t) (gtObserve z (brownianGTClosedRow D) n (e+s) ω) := by
  obtain ⟨G,hEq⟩ := exists_brownianGTArray_restart_closedGTMap H D ξ ν hξ hGibbs hRead hDrive
  intro n hn s t hst f hf C hC
  let X := fun u => brownianGTClosedRow D n (e+u)
  let Y := (G.ref n).path
  let F := fun ω => f (X t ω)
  let observe := observationIn (z n) (id : GTPhysicalRow n → GTPhysicalRow n)
  let Kst := (K n).kernel s t
  let g := fun x => ∫ a, f ((a : GRow n).val) ∂Kst x
  let pred := fun ω => g (observe (X s ω))
  have hXM : ∀ u, StronglyMeasurable (X u) := fun u => hX n (e+u)
  have hYM : ∀ u, StronglyMeasurable (Y u) := fun u => ((G.ref n).adapted u).mono
    ((brownianGTShiftFiltration ℱ e).le u)
  have hAgree : ∀ᵐ ω ∂μ, ∀ u, X u ω = Y u ω :=
    hEq.mono fun _ h u => (h n hn u).symm
  have hf' : Measurable (fun a : GRow n => f a.val) := hf.comp measurable_subtype_coe
  have hPredM : StronglyMeasurable[Filtration.natural X hXM s] pred :=
    hf'.stronglyMeasurable.integral_kernel.comp_measurable
      ((measurable_closedRow_observe n).comp (Filtration.stronglyAdapted_natural hXM s).measurable)
  have hF : Integrable F μ := markov_bounded_integrable μ _ (hf.comp (hXM t).measurable) C (fun _ => hC _)
  have hPred : Integrable pred μ := markov_bounded_integrable μ _
    (hPredM.measurable.mono ((Filtration.natural X hXM).le s) le_rfl) C
    (fun _ => markov_kernel_integral_bound Kst (fun a => f a.val) C (fun a => hC a.val) _)
  have hYY := G.law.2.2.1 n hn s t hst f hf C hC
  have hFY : F =ᵐ[μ] fun ω => f (Y t ω) := hAgree.mono fun _ he => congrArg f (he t)
  have hPredY : (fun ω => g (observe (Y s ω))) =ᵐ[μ] pred :=
    hAgree.mono fun _ he => congrArg (g ∘ observe) (he s).symm
  have hShift : μ[F | Filtration.natural Y hYM s] =ᵐ[μ] pred :=
    (condExp_congr_ae hFY).trans (hYY.trans hPredY)
  rw [brownianGTTransitions_translate]
  exact condExp_natural_of_ae_path_eq μ X Y hXM hYM hAgree s F pred
    hF hPred hPredM.aestronglyMeasurable hShift

set_option maxHeartbeats 2000000 in
/-- Starting the checked Brownian array at every positive Gibbs observation
identifies each actual row in its full original natural history. -/
theorem brownianGTClosedRow_positive_markov {N : ℕ}
    (D : Ω → ClosedGTInputs) (hX : ∀ n t, StronglyMeasurable (brownianGTClosedRow D n t))
    (ξ : ℝ≥0 → ∀ n, Ω → GRow n) (ν : ℝ≥0 → Measure (GRow N))
    (hν : ∀ e, 0 < e → IsProbabilityMeasure (ν e))
    (H : ∀ e, 0 < e → BrownianGTShiftedBasis B ℱ μ N e)
    (hξ : ∀ e, 0 < e → ∀ n, Measurable[ℱ e] (ξ e n))
    (hGibbs : ∀ e, 0 < e → μ.map (fun ω => (ξ e N ω,lowerRowsAt (fun n _ => ξ e n) 0 N ω)) =
      (ν e) ⊗ₘ lowerRowsLink brownianGTLink N)
    (hRead : ∀ e, 0 < e → ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i, (ξ e n ω).val i = closedGTMap (D ω) n i e)
    (hDrive : ∀ e, 0 < e → ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i t,
      (D ω).path n i (e+t) - (D ω).path n i e = brownianGTShiftDriver B e n i t ω) :
    ∀ n ≤ N, ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : GTPhysicalRow n → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (brownianGTClosedRow D n t ω)) |
          Filtration.natural (brownianGTClosedRow D n) (hX n) s] =ᵐ[μ]
          fun ω => ∫ a, f a.val ∂(K n).kernel s t (gtObserve z (brownianGTClosedRow D) n s ω) := by
  intro n hn s t hs hst f hf C hC
  let X := brownianGTClosedRow D n
  let F := fun ω => f (X t ω)
  let observe := observationIn (z n) (id : GTPhysicalRow n → GTPhysicalRow n)
  let Kst := (K n).kernel s t
  let g := fun x => ∫ a, f ((a : GRow n).val) ∂Kst x
  let pred := fun ω => g (observe (X s ω))
  have hF : Integrable F μ := markov_bounded_integrable μ _ (hf.comp (hX n t).measurable) C (fun _ => hC _)
  have hf' : Measurable (fun a : GRow n => f a.val) := hf.comp measurable_subtype_coe
  have hgm : StronglyMeasurable g := hf'.stronglyMeasurable.integral_kernel
  have hPred : Integrable pred μ := markov_bounded_integrable μ _
    (hgm.measurable.comp ((measurable_closedRow_observe n).comp (hX n s).measurable)) C
    (fun _ => markov_kernel_integral_bound Kst (fun a => f a.val) C (fun a => hC a.val) _)
  have hPredM : AEStronglyMeasurable[entranceHistorySpace X s] pred μ :=
    (hgm.comp_measurable ((measurable_closedRow_observe n).comp
      (measurable_entranceHistorySpace_current X s hs))).aestronglyMeasurable
  have hCont (ω : Ω) : ContinuousAt (fun u => X u ω) 0 :=
    (continuous_pi fun i => (closedGTMap (D ω) n i).continuous).continuousAt
  rw [← entranceHistorySpace_eq_natural_of_initial_measurable X (hX n) s
    (measurable_initial_entranceHistorySpace_of_continuousAt X s hs hCont)]
  refine condExp_entranceHistory_of_shifted μ X (hX n) s hs F pred hF hPred hPredM ?_
  intro e he hes
  let _ := hν e he
  have hh := brownianGTClosedRow_markov_after (H e he) D hX (ξ e) (ν e)
    (hξ e he) (hGibbs e he) (hRead e he) (hDrive e he)
    n hn (s-e) (t-e) (tsub_le_tsub_right hst e) f hf C hC
  simpa only [X,F,pred,g,Kst,observe,gtObserve,add_tsub_cancel_of_le hes,
    add_tsub_cancel_of_le (hes.trans hst)] using hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
