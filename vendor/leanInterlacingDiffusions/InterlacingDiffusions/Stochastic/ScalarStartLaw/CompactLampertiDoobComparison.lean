module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiLifetimeComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonTubeLikelihoodComparison
public import InterlacingDiffusions.Kernel.LampertiChartTerminalTest
public import InterlacingDiffusions.Kernel.CoalescingDoobEntrance
public import InterlacingDiffusions.Analysis.ConfluentLampertiWeight

/-! Terminal comparison after the Doob determinant weight is applied to
the actual lifetime source inside one compact Lamperti chart. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- Ambient comparison carrier for the positive part of a scalar
Karlin–McGregor determinant. -/
def ambientStrictDeterminantMeasure {n : ℕ} (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
    (fun y => ENNReal.ofReal (determinantKernel p x y))

private theorem lintegral_map_ambientStrictDeterminantMeasure_doob
    (hIOpen : IsOpen I) {n : ℕ} (x : interiorStrictChamber I n) (T : ℝ≥0)
    (q : ℝ≥0 → ℝ → ℝ → ℝ) (hq : ∀ i, Measurable (q T (x.val i)))
    (h : Fin n → ℝ → ℝ) (rate : ℝ)
    (hPos : ∀ z : interiorStrictChamber I n, 0 < evaluationDeterminant h z.val)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hI : S ⊆ interiorStrictChamber I n)
    {Φ : (Fin n → ℝ) → Fin n → ℝ} (hΦ : Measurable Φ)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hGΦ : ∀ z, G (Φ z) = S.indicator
      (fun y => ENNReal.ofReal (Real.exp (-rate * T) *
        (evaluationDeterminant h y / evaluationDeterminant h x.val))) z) :
    (∫⁻ z, G z ∂(ambientStrictDeterminantMeasure (q T) x.val).map Φ) =
      (interiorChamberReferenceMeasure (volume : Measure ℝ) I).withDensity
        (strictDoobDeterminantDensity q h rate T x) (Subtype.val ⁻¹' S) := by
  let d (y : Fin n → ℝ) := ENNReal.ofReal (determinantKernel (q T) x.val y)
  let w (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-rate * T) *
    (evaluationDeterminant h y / evaluationDeterminant h x.val))
  let f (y : Fin n → ℝ) := ENNReal.ofReal (doobDeterminantDensity (q T) h T rate y x.val)
  let μ : Measure (Fin n → ℝ) := volume
  have hd : Measurable d := by
    apply Measurable.ennreal_ofReal
    unfold determinantKernel
    have H : Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) :=
      continuous_id.matrixOf.matrix_det
    exact H.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j =>
        (hq i).comp (measurable_pi_apply j))
  have hInt : (∫⁻ y, G (Φ y) ∂((μ.restrict (strictChamber n)).withDensity d)) =
      ∫⁻ y in S, f y ∂μ := by
    change (∫⁻ y, (G ∘ Φ) y ∂((μ.restrict (strictChamber n)).withDensity d)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hd (hG.comp hΦ)]
    calc
      _ = ∫⁻ y, S.indicator f y ∂μ.restrict (strictChamber n) := by
        apply lintegral_congr
        intro y
        rw [Pi.mul_apply, Function.comp_apply, hGΦ]
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy, indicator_of_mem hy]
          change d y * w y = f y
          have hw : 0 ≤ Real.exp (-rate * T) *
              (evaluationDeterminant h y / evaluationDeterminant h x.val) :=
            mul_nonneg (Real.exp_pos _).le (div_nonneg (hPos ⟨y,hI hy⟩).le (hPos x).le)
          unfold d w f
          rw [← mul_comm, ← ENNReal.ofReal_mul hw]
          congr 1
          change _ = Real.exp (-rate * (T : ℝ)) * evaluationDeterminant h y *
            (determinantKernel (q T) x.val y / evaluationDeterminant h x.val)
          ring
        · rw [indicator_of_notMem hy,indicator_of_notMem hy,mul_zero]
      _ = _ := by
        rw [lintegral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr]
        exact fun y hy => (hI hy).1
  rw [lintegral_map hG hΦ, withDensity_apply _ (hS.preimage measurable_subtype_coe),
    interiorChamberReferenceMeasure_volume hIOpen, ambientStrictDeterminantMeasure]
  rw [show (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) = μ from volume_pi.symm]
  change (∫⁻ y, G (Φ y) ∂((μ.restrict (strictChamber n)).withDensity d)) =
    ∫⁻ y : interiorStrictChamber I n in Subtype.val ⁻¹' S, f y.val ∂μ.comap Subtype.val
  rw [hInt, setLIntegral_subtype (isOpen_interiorStrictChamber hIOpen n).measurableSet
    (Subtype.val ⁻¹' S) f, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hI]

/-- The actual strict Doob row dominates the Dyson chart tube submeasure,
with one lower factor for the diffusion likelihood and one for the residual
determinant and time weights. -/
theorem compactLamperti_Doob_dominates_DysonTube
    {N : ℕ} {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ z, |β z| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : interiorStrictChamber I (N+1)) (hxChart : ∀ i, x.val i ∈ Ioo l u)
    {T : ℝ≥0} (hT : 0 < T) (hTC : T < 1)
    (d : ℝ≥0 → ℝ → ℝ → ℝ) (hd : ∀ i, Measurable (d T (x.val i)))
    (hDom : actualLifetimeRegularKMMeasure F R hNull hc hk T x.val ≤
      ambientStrictDeterminantMeasure (d T) x.val)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun z : interiorStrictChamber I (N+1) => evaluationDeterminant h z.val))
    (hPos : ∀ z : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h z.val)
    {S : Set (interiorStrictChamber I (N+1))} (hS : MeasurableSet S)
    (hSChart : ∀ z ∈ S, ∀ i, z.val i ∈ Ioo l u)
    {m r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η)
    (hTube : Ioo (m-r) (m+r) ⊆ Ioo (scalarLampertiPrimitive a c l) (scalarLampertiPrimitive a c u))
    (hResidual : ∀ z ∈ S, lampertiCoordinates a c z.val ∈ Metric.ball (fun _ => m) r →
      η ≤ Real.exp (-rate * T) *
        (lampertiDeterminantWeight h (scalarLampertiPrimitive a c) z.val /
          lampertiDeterminantWeight h (scalarLampertiPrimitive a c) x.val)) :
    ENNReal.ofReal η *
        ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
          (-(M : ℝ)*(2*r) - (L : ℝ)*(T : ℝ) - (M : ℝ)^2/2*(T : ℝ)))) *
        canonicalBrownianDysonTubeTerminalMeasure (lampertiChamber R hc x) m r T
          (lampertiCoordinates a c '' (Subtype.val '' S)) ≤
      (interiorChamberReferenceMeasure (volume : Measure ℝ) I).withDensity
        (strictDoobDeterminantDensity d h rate T x) S := by
  let n := N+1
  let φ := scalarLampertiPrimitive a c
  let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
  let V := interiorStrictChamber (Ioo l u) n
  let J := interiorStrictChamber I n
  let C := Subtype.val '' S
  let A := lampertiCoordinates a c '' C
  let W (z : Fin n → ℝ) := ENNReal.ofReal
    (Real.exp (-rate * T) * (evaluationDeterminant h z / evaluationDeterminant h x.val))
  let q := lampertiChamber R hc x
  have hI : C ⊆ J := Subtype.coe_image_subset _ _
  have hC : MeasurableSet C :=
    (MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet).measurableSet_image.mpr hS
  have hCV : C ⊆ V := by
    rintro z ⟨z',hz',rfl⟩
    exact ⟨z'.property.1,hSChart z' hz'⟩
  have hVI : V ⊆ J := fun z hz =>
    ⟨hz.1,fun i => hseg (Ioo_subset_Icc_self (hz.2 i))⟩
  have hW : Measurable (fun z : V => W z.val) := by
    have he : Measurable (fun z : V => (⟨z.val,hVI z.property⟩ : J)) :=
      measurable_subtype_coe.subtype_mk
    have hw := hMeas.comp he
    exact ((hw.div_const _).const_mul _).ennreal_ofReal
  obtain ⟨G,hG,hPull⟩ := exists_measurable_lampertiChart_terminal_test R hc hlu hseg hC hCV W hW
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  have hA : MeasurableSet A := measurableSet_lampertiCoordinates_image R hc hC hI
  have hSG : ∀ z ∈ A, z ∈ Metric.ball (fun _ => m) r → StrictMono z →
      ENNReal.ofReal η * ENNReal.ofReal (vandermonde z / vandermonde q.val) ≤ G z := by
    rintro z ⟨y,⟨y',hy',rfl⟩,rfl⟩ hBall hStrict
    have hY : y'.val ∈ C := ⟨y',hy',rfl⟩
    have he : Φ y'.val = lampertiCoordinates a c y'.val := funext fun i =>
      retractCoefficient_eq hlu (Ioo_subset_Icc_self ((hCV hY).2 i))
    rw [← he, hPull, indicator_of_mem hY, ← ENNReal.ofReal_mul hη]
    apply ENNReal.ofReal_le_ofReal
    have hV := div_nonneg (vandermonde_pos hStrict).le (vandermonde_pos q.property).le
    have hEq := evaluationDeterminant_ratio_eq_lamperti (h := h) (φ := φ)
      (u := x.val) (v := y'.val) q.property
      ((lampertiChamber R hc y').property)
    change _ ≤ Real.exp (-rate * (T : ℝ)) * (evaluationDeterminant h y'.val / evaluationDeterminant h x.val)
    rw [he, hEq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hResidual y' hy' hBall) hV
  have hPhys := compactLamperti_reference_le_actualLifetimeRegularKMMeasure F R hNull hc hk
    hlu hseg hβ hM hβeq x.val x.property.1 hxChart hT hTC
  have hPhysicalIntegral := lintegral_map_ambientStrictDeterminantMeasure_doob R.isOpen x T d hd h rate
    hPos hC hI hΦ.measurable hG hPull
  have hTarget : (Subtype.val : J → Fin n → ℝ) ⁻¹' C = S := Subtype.val_injective.preimage_image S
  rw [hTarget] at hPhysicalIntegral
  rw [← hPhysicalIntegral]
  exact (canonicalBrownianDysonTubeTerminalMeasure_mul_le_lintegral_openSurvival
    q m hr T L M hTube hA hG (ENNReal.ofReal η) hSG).trans
      (lintegral_mono' (hPhys.trans (Measure.map_mono hDom hΦ.measurable)) le_rfl)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
