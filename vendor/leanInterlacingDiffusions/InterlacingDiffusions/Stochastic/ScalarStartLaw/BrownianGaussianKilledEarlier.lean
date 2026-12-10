module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianUnitStoppedEquation
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceExhaustion
public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime

/-! Earlier-event Gaussian Karlin–McGregor transitions on the original
full-line Feller coordinate drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {N : ℕ} {B : Fin (N+1) → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "a" => fullLineBrownianA
local notation "b" => fullLineBrownianB
local notation "R" => fullLineBrownianR
local notation "hc" => (mem_univ (0 : ℝ))
local notation "e" => (fullLineBrownianChamberEquiv (N+1))

/-- On the constructed collision clock, the literal additive Brownian row
has the earlier-event version of the Gaussian determinant transition. -/
theorem brownianGaussianKilled_earlier_event
    {E : ScalarInteriorExhaustion (univ : Set ℝ) 0}
    (F₀ : LifetimeScalarKernelFamily a b E (hB 0) ℱ (hBa 0) (hind 0))
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : GTInteriorRow (univ : Set ℝ) N)
    (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
      (exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : (univ : Set ℝ)))
        (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : (univ : Set ℝ)))))
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin N), 2*δ j ≤ x.val i.succ - x.val i.castSucc) :
    let X (t : ℝ≥0) (ω : Ω) (i : Fin (N+1)) := x.val i + B i t ω
    let τ := DualInterlacingClock.lifetime F δ
    ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) (e x) X τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) (e x) X τ s).bind (gaussianKM (N+1) (t-s)) := by
  intro X τ s t hst A hA
  let Y := DualInterlacingClock.path F
  have hEq : ∀ᵐ ω ∂P, ∀ r, X r ω = Y r ω := by
    filter_upwards [ae_all_iff.mpr fun i => ScalarInteriorFamily.ae_fullLineBrownian_path_eq (F i)] with ω hw r
    exact funext fun i => ((hw i).2 r).symm
  have hEv := DualInterlacingClock.lt_lifetime_iff_no_collision F δ hδ hδ₀ hGap
  have hτ (r : ℝ≥0) : MeasurableSet {ω | (r : WithTop ℝ≥0) < τ ω} :=
    ℱ.le r _ ((DualInterlacingClock.lifetime_isStoppingTime F δ).measurableSet_gt r)
  have hS := (isOpen_strictChamber (N+1)).measurableSet
  have hI := (isOpen_interiorStrictChamber (I := (univ : Set ℝ)) isOpen_univ (N+1)).measurableSet
  have hXm (r : ℝ≥0) : Measurable (X r) := Measurable.of_eval fun i =>
    (((hBa i r).mono (ℱ.le r)).measurable).const_add _
  have hLive : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω → X r ω ∈ strictChamber (N+1) := by
    filter_upwards [hEq,hEv,ae_all_iff.mpr fun i => (hB i).cont] with ω hXY hNo hC r hr
    have hxC : Continuous (fun u => X u ω) := continuous_pi fun i => continuous_const.add (hC i)
    apply strictMono_of_no_collision _ hxC
    · rw [hXY 0]
      change StrictMono (DualInterlacingClock.path F 0 ω)
      rw [DualInterlacingClock.path_initial F]
      exact x.property.1
    · intro u hu
      rw [hXY u]
      by_contra h
      exact (hNo r |>.mp hr).1 ⟨u,hu,h⟩
  have hCaught (r : ℝ≥0) : (nnrealKilledCarrierMeasure (P.restrict A) (e x) X τ r).map Subtype.val =
      lifetimeCollisionKilledLaw (P.restrict A) Y (fun i => (F i).lifetime) r := by
    rw [nnrealKilledCarrierMeasure_map_subtypeVal hS (e x) X τ hXm hτ (ae_restrict_of_ae hLive)]
    simp only [Real.toNNReal_coe,lifetimeCollisionKilledLaw]
    have hSets : {ω | (r : WithTop ℝ≥0) < τ ω} =ᵐ[P.restrict A]
        (collisionEvent Y r)ᶜ ∩ {ω | ∀ i, (r : WithTop ℝ≥0) < (F i).lifetime ω} :=
      (ae_restrict_of_ae hEv).mono fun ω h => propext (h r)
    rw [Measure.restrict_congr_set hSets]
    exact Measure.map_congr (ae_restrict_of_ae (ae_restrict_of_ae (hEq.mono fun _ hw => hw r)))
  apply (MeasurableEmbedding.subtype_coe hS).map_injective
  rw [hCaught t,Measure.map_comp _ _ measurable_subtype_coe]
  let d := t-s
  let K := actualFellerKMKernel F₀ R hNull hc (show (0 : ℝ) < 1 from one_pos) (n := N+1) d
  have hA' := lifetimeCollisionKilledLaw_earlier_event_actualKM F₀ R hNull
    hc (show (0 : ℝ) < 1 from one_pos) hNull hPaths hVector x F hst A hA
  change lifetimeCollisionKilledLaw (P.restrict A) Y (fun i => (F i).lifetime) t =
    strictChamberAmbientKernel hI K ∘ₘ lifetimeCollisionKilledLaw (P.restrict A) Y (fun i => (F i).lifetime) s at hA'
  rw [← hCaught s] at hA'
  rw [Measure.bind_map measurable_subtype_coe.aemeasurable (Kernel.aemeasurable _)] at hA'
  rw [hA']
  apply Measure.bind_congr_right
  apply ae_of_all
  intro z
  let w := (fullLineBrownianChamberEquiv (N+1)).symm z
  change strictChamberAmbientKernel hI K w.val = (Kernel.map (gaussianKM (N+1) d) Subtype.val) z
  rw [strictChamberAmbientKernel_apply hI K w,Kernel.map_apply _ measurable_subtype_coe,
    ← show (K w).map e = gaussianKM (N+1) d z by
      simpa only [w,MeasurableEquiv.apply_symm_apply] using
        fullLineBrownian_actualKM_map F₀ R rfl hNull (show (0 : ℝ) < 1 from one_pos) d w,
    Measure.map_map measurable_subtype_coe (MeasurableEquiv.measurable e)]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
