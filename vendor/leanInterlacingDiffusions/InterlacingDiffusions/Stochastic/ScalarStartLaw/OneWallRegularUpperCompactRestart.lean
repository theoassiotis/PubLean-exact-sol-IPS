module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactCollisionWindow

/-! Conditional one-wall upper compact collision killing, obtained by
applying the same Borel survival readout to the actual restarted paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ}

local notation "Pair" => (Fin (n+1) → ℝ)
local notation "Chart" => (Fin (n+1) → Icc l u)
local notation "Paths" => (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)

/-- Actual compact conditional transition, including the original strict
artificial coordinate lifetimes and the full closed collision test. -/
theorem exists_oneWallCappedCollisionKernel
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ i (y : Icc l u), CompactScalarOneWallSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b isLower l u (fun _ => y.1))
    (H s t : ℝ≥0) (hH : s+t < H) :
    let V (x : Chart) (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i (x i)).path ω r
    let live (x : Chart) (r : ℝ≥0) := oneWallCappedCollisionSurvival (V x) isLower l u H r
    ∃ K : Kernel Chart Pair,
      (∀ y, K y = oneWallCappedCollisionKilledLaw P (V y) isLower l u H t) ∧
      ∀ (x : Chart) (A : Set Ω), MeasurableSet[ℱ s] A →
        Measure.map (V x (s+t)) (P.restrict (A ∩ live x (s+t))) =
          (Measure.map (fun ω i => projIcc l u hlu.le (V x s ω i)) (P.restrict (A ∩ live x s))).bind K := by
  intro V live
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hb
  let Z (i : Fin (n+1)) (y : Icc l u) (S : ℝ≥0) :
      FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i) σe be hσe.continuous l u S
        (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB i) (hBa := hBa i) (hind := hind i)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu S
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  let Kpath : Kernel Chart Paths :=
    ⟨fun y => Measure.map (fixedWallJointContinuousCappedPath hσe (fun i z => Z i z H) y) P,
      measurable_fixedWallJointContinuousCappedPath_law hσe hbe hσb hlu (fun i z => Z i z H)⟩
  let K := compactCollisionReadoutKernel Kpath gl gu H t
  have ht : t < H := (le_add_self : t ≤ s+t).trans_lt hH
  have hRead (y : Chart) :
      K y = oneWallCappedCollisionKilledLaw P (V y) isLower l u H t := by
    let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z i (y i) H).solution.path r ω
    have hXc (ω : Ω) : Continuous (fun r => X r ω) :=
      continuous_pi fun i => (Z i (y i) H).continuous_path ω
    let W := continuousCappedVectorFuture X hXc (fun _ => 0) H
    let D := compactCollisionPathSurvival (n := n+1) gl gu H t
    let E := (collisionEvent X t)ᶜ ∩ compactVectorSurvival X gl gu H (fun _ => t)
    have hW : Measurable W := by
      apply measurable_continuousCappedVectorFuture
      · exact fun r => Measurable.of_eval fun i =>
          (((Z i (y i) H).solution.adapted r).mono (ℱ.le r)).measurable
      · exact measurable_const
    have hWP : Kpath y = Measure.map W P := by
      change (Measure.map _ P) = Measure.map W P
      congr 1
      funext ω i
      ext r
      change (Z i (y i) H).solution.path (min r H) ω = X (0+min r H) ω i
      rw [zero_add]
    have hEvt : W ⁻¹' D = E := by
      ext ω
      exact compactCollisionPathSurvival_capped_zero X hXc gl gu ht ω
    have hObs : (fun ω i => W ω i t) = X t := by
      funext ω i
      change X (0+min t H) ω i = _
      rw [min_eq_left ht.le,zero_add]
    have hC := ae_oneWallCappedCollisionSurvival_eq_guarded y (fun i => F i (y i))
      (fun i => Z i (y i) H) hlu.le Lσ Lb hσ hb hσeq hbeq ht ht
    have hSet : E =ᵐ[P] live y t := hC.mono fun _ h => propext h.1.symm
    have hVmeas : MeasurableSet (live y t) := ℱ.le t _
      (measurableSet_oneWallCappedCollisionSurvival (V y)
        (fun r => by
          let : MeasurableSpace Ω := ℱ r
          exact (Measurable.of_eval fun i => ((F i (y i)).adapted r).measurable).stronglyMeasurable)
        (fun ω => continuous_pi fun i => ((F i (y i)).path ω).continuous) isLower l u H t)
    rw [compactCollisionReadoutKernel_apply,hWP,
      Measure.restrict_map hW (measurableSet_compactCollisionPathSurvival gl gu H t),
      Measure.map_map (measurable_compactPath_evaluation t) hW,hEvt]
    change Measure.map (fun ω i => W ω i t) (P.restrict E) =
      Measure.map (V y t) (P.restrict (live y t))
    rw [hObs,Measure.restrict_congr_set hSet]
    exact Measure.map_congr ((ae_restrict_iff' hVmeas).mpr
      (hC.mono fun _ h hd => (h.2 t le_rfl hd).symm))
  refine ⟨K,hRead,?_⟩
  intro x A hA
  let U := s+H
  let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z i (x i) U).solution.path r ω
  let Bx (r : ℝ≥0) := (collisionEvent X r)ᶜ ∩ compactVectorSurvival X gl gu H (fun _ => r)
  have hXc (ω : Ω) : Continuous (fun r => X r ω) :=
    continuous_pi fun i => (Z i (x i) U).continuous_path ω
  have hXa : StronglyAdapted ℱ X := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval fun i => ((Z i (x i) U).solution.adapted r).measurable).stronglyMeasurable
  let W := continuousCappedVectorFuture X hXc (fun _ => s) H
  let D := A ∩ Bx s
  let τ : Ω → ℝ≥0 := fun _ => s
  have hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const ℱ s
  have hDG : MeasurableSet[ℱ s] D := hA.inter (by
    apply (measurableSet_collisionEvent ℱ X hXa hXc s).compl.inter
    rw [← IsStoppingTime.measurableSpace_const ℱ s]
    exact measurableSet_compactVectorSurvival_stopped X hXa hXc gl gu H hτ)
  have hD : MeasurableSet[hτ.measurableSpace] D :=
    (IsStoppingTime.measurableSpace_const ℱ s).symm ▸ hDG
  have hW : Measurable W :=
    measurable_continuousCappedVectorFuture X hXc
      (fun r => ((hXa r).mono (ℱ.le r)).measurable) (fun _ => s) measurable_const H
  have hLaw : Measure.map W (P.restrict D) =
      (Measure.map (fun ω i => projIcc l u hlu.le (X s ω i)) (P.restrict D)).bind Kpath :=
    fixedWallJointContinuousCappedPath_stoppedFuture_law_eq_bind hσe hbe hσb hbb hlu (fun i y => Z i y H)
      hNull hPaths hVector x (fun i => Z i (x i) U) hτ (ae_of_all _ fun _ => le_rfl) hD
  have hStep := map_compactCollision_readout_of_pathLaw Kpath gl gu H t W hW _ hLaw
  have hTsU : s+t < U := add_lt_add_right ht s
  have hsH : s < H := (le_self_add : s ≤ s+t).trans_lt hH
  have hsU : s < U := (le_self_add : s ≤ s+t).trans_lt hTsU
  have hCmp₀ := ae_oneWallCappedCollisionSurvival_eq_guarded x (fun i => F i (x i))
    (fun i => Z i (x i) U) hlu.le Lσ Lb hσ hb hσeq hbeq hsH hsU
  have hCmp₁ := ae_oneWallCappedCollisionSurvival_eq_guarded x (fun i => F i (x i))
    (fun i => Z i (x i) U) hlu.le Lσ Lb hσ hb hσeq hbeq hH hTsU
  have hD₀ : D =ᵐ[P] A ∩ live x s := hCmp₀.mono fun _ h => propext (and_congr_right fun _ => h.1.symm)
  have hD₁ : (D ∩ W ⁻¹' compactCollisionPathSurvival gl gu H t) =ᵐ[P] A ∩ live x (s+t) := by
    filter_upwards [hCmp₁] with ω h
    have hSplit := compactCollisionSurvival_split X hXc gl gu H s t hH ω
    change ((ω ∈ A ∧ ω ∈ Bx s) ∧ W ω ∈ compactCollisionPathSurvival gl gu H t) =
      (ω ∈ A ∧ ω ∈ live x (s+t))
    exact propext (and_assoc.trans (and_congr_right fun _ => hSplit.symm.trans h.1.symm))
  have hV (r : ℝ≥0) : MeasurableSet[ℱ r] (live x r) :=
    measurableSet_oneWallCappedCollisionSurvival (V x)
      (fun w => by
        let : MeasurableSpace Ω := ℱ w
        exact (Measurable.of_eval fun i => ((F i (x i)).adapted w).measurable).stronglyMeasurable)
      (fun ω => continuous_pi fun i => ((F i (x i)).path ω).continuous) isLower l u H r
  have hEval : (fun ω i => W ω i t) =ᵐ[P.restrict (A ∩ live x (s+t))] V x (s+t) := by
    apply (ae_restrict_iff' ((ℱ.le s _ hA).inter (ℱ.le _ _ (hV (s+t))))).mpr
    filter_upwards [hCmp₁] with ω h hω
    funext i
    change X (s+min t H) ω i = V x (s+t) ω i
    rw [min_eq_left ht.le]
    exact (congrFun (h.2 (s+t) le_rfl hω.2) i).symm
  have hInit :
      (fun ω i => projIcc l u hlu.le (X s ω i)) =ᵐ[P.restrict (A ∩ live x s)]
        (fun ω i => projIcc l u hlu.le (V x s ω i)) := by
    apply (ae_restrict_iff' ((ℱ.le s _ hA).inter (ℱ.le s _ (hV s)))).mpr
    filter_upwards [hCmp₀] with ω h hω
    exact congrArg (fun y i => projIcc l u hlu.le (y i)) (h.2 s le_rfl hω.2).symm
  rw [Measure.restrict_congr_set hD₁,Measure.restrict_congr_set hD₀,
    Measure.map_congr hEval,Measure.map_congr hInit] at hStep
  exact hStep

end InterlacingDiffusions.Stochastic.ScalarStartLaw
