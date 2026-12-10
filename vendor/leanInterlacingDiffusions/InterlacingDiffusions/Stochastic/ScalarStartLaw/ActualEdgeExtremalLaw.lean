module

public import InterlacingDiffusions.Analysis.EdgeExtremalIntegral
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeProductTrace
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarJointSmooth

/-! Corollary 4.3 of arXiv:1607.07182v3 as a consumer of the actual
edge transition law. The extremum is the final coordinate in the printed
right-edge and left-edge rank conventions. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ContDiff

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The right edge is tested below the threshold and the left edge above. -/
def edgeExtremalEvent {n : ℕ} (side : Bool) (z : ℝ) : Set (Fin (n+1) → ℝ) :=
  if side then (fun y => y (Fin.last n)) ⁻¹' Ici z
  else (fun y => y (Fin.last n)) ⁻¹' Iic z

theorem measurableSet_edgeExtremalEvent {n : ℕ} (side : Bool) (z : ℝ) :
    MeasurableSet (edgeExtremalEvent (n := n) side z) := by
  cases side
  · exact (measurable_pi_apply (Fin.last n)) measurableSet_Iic
  · exact (measurable_pi_apply (Fin.last n)) measurableSet_Ici

private theorem edgeExtremalEvent_inter_lower {n : ℕ} (I : Set ℝ) (z : ℝ) :
    edgeExtremalEvent (n := n) false z ∩ edgeStrictInterior false I = edgeLowerTerminalRegion I z := by
  ext y
  change (y (Fin.last n) ≤ z ∧ (∀ i, y i ∈ I) ∧ StrictMono y) ↔
    (StrictMono y ∧ ∀ j, y j ∈ I ∩ Iic z)
  exact ⟨fun h => ⟨h.2.2,fun j => ⟨h.2.1 j, (h.2.2.monotone (Fin.le_last j)).trans h.1⟩⟩,
    fun h => ⟨(h.2 (Fin.last n)).2,fun j => (h.2 j).1,h.1⟩⟩

private theorem edgeExtremalEvent_inter_upper {n : ℕ} (I : Set ℝ) (z : ℝ) :
    edgeExtremalEvent (n := n) true z ∩ edgeStrictInterior true I = edgeUpperTerminalRegion I z := by
  ext y
  change (z ≤ y (Fin.last n) ∧ (∀ i, y i ∈ I) ∧ StrictAnti y) ↔
    (StrictAnti y ∧ ∀ j, y j ∈ I ∩ Ici z)
  exact ⟨fun h => ⟨h.2.2,fun j => ⟨h.2.1 j, h.1.trans (h.2.2.antitone (Fin.le_last j))⟩⟩,
    fun h => ⟨(h.2 (Fin.last n)).2,fun j => (h.2 j).1,h.1⟩⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "V" => fun side i => edgeScalarEntryBySide side I (p i)

include a₂ a₁ a₀ b₁ b₀ ha hb in
/-- Both literal extremal determinants follow from their transition law.
The matrix indices and the minus in every entry for the left edge are
exactly those of Corollary 4.3. -/
theorem actualEdge_extremal_measure_of_transition (side : Bool) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) {z : ℝ} (hz : z ∈ I)
    (ν : Measure (Fin (n+1) → ℝ)) [IsFiniteMeasure ν]
    (hNN : ∀ y ∈ edgeStrictInterior side I, 0 ≤ edgeDeterminant (V side) t x y)
    (hLaw : ν = (volume.restrict (edgeStrictInterior side I)).withDensity
      (fun y => ENNReal.ofReal (edgeDeterminant (V side) t x y))) :
    ν.real (edgeExtremalEvent side z) = edgeExtremalDeterminant side I p t x z := by
  let U : Set (Fin (n+1) → ℝ) := edgeStrictInterior side I
  let A : Set (Fin (n+1) → ℝ) := edgeExtremalEvent side z
  let Q := edgeDeterminant (V side) t x
  have hU : MeasurableSet U := (isOpen_edgeStrictInterior side (regular 0).isOpen).measurableSet
  have hA : MeasurableSet A := measurableSet_edgeExtremalEvent side z
  have ht₀ := Real.toNNReal_pos.mpr ht
  have hp (i : Fin (n+1)) : Measurable (p i t (x i)) := by
    let c : I × {t : ℝ≥0 // 0 < t} := (⟨x i,hx i⟩,⟨t.toNNReal,ht₀⟩)
    exact (actualLifetimeRegularDensity_measurable (families i) (regular i) hNull hanchor
      hscale).comp ((measurable_const (a := c)).prodMk measurable_id)
  have hQM : Measurable Q := by
    let M (y : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
      Matrix.of fun i j => V side i ((i.val : ℤ)-j.val) t (x i) (y j)
    have hM : Measurable M := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      let k : ℤ := (i.val : ℤ)-j.val
      have hI := (regular i).isOpen.measurableSet
      change Measurable (fun y : Fin (n+1) → ℝ =>
        edgeScalarEntryBySide side I (p i) k t (x i) (y j))
      cases side
      · exact (measurable_edgeLowerScalarEntry_terminal hI (p i) t (x i) (hp i) k).comp
          (measurable_pi_apply j)
      · exact (measurable_edgeUpperScalarEntry_terminal hI (p i) t (x i) (hp i) k).comp
          (measurable_pi_apply j)
    exact continuous_id.matrix_det.measurable.comp hM
  have hNonneg : 0 ≤ᵐ[volume.restrict U] Q := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with y hy using hNN y hy
  have hMass : ν univ = ∫⁻ y, ENNReal.ofReal (Q y) ∂volume.restrict U := by
    rw [hLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInt : IntegrableOn Q U :=
    ⟨hQM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hNonneg).mpr (by
      rw [← hMass]
      exact measure_lt_top _ _)⟩
  have hIntA : IntegrableOn Q (A ∩ U) := hInt.mono_set inter_subset_right
  have hNonnegA : 0 ≤ᵐ[volume.restrict (A ∩ U)] Q := by
    filter_upwards [ae_restrict_mem (μ := volume) (hA.inter hU)] with y hy using hNN y hy.2
  have hν : ν.real A = ∫ y in A ∩ U, Q y := by
    rw [measureReal_def,hLaw,withDensity_apply _ hA,Measure.restrict_restrict hA,
      integral_eq_lintegral_of_nonneg_ae hNonnegA hQM.aestronglyMeasurable]
  have hAC : ContDiffOn ℝ ∞ a I :=
    (show ContDiff ℝ ∞ (fun w : ℝ => a₂*w^2+a₁*w+a₀) by fun_prop).contDiffOn.congr ha
  have hc (i : Fin (n+1)) : ContDiffOn ℝ ∞ (p i t (x i)) I := by
    have hBC : ContDiffOn ℝ ∞ (d i) I :=
      (show ContDiff ℝ ∞ (fun w : ℝ => b₁ i*w+b₀ i) by fun_prop).contDiffOn.congr (hb i)
    have hC := actualLifetimeRegularDensity_contDiffOn_pair_of_smooth
      (families i) (regular i) hNull hanchor hscale hAC hBC ht₀
    exact hC.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨hx i,hy⟩)
  have hMom (i : Fin (n+1)) (f : Polynomial ℝ) :
      Integrable (fun w => f.eval w * p i t (x i) w) volume := by
    let u : I := ⟨x i,hx i⟩
    have hf := (families i).integrable_kernel_polynomial_of_quadratic_affine (regular i)
      a₂ a₁ a₀ (b₁ i) (b₀ i) ha (hb i) f u t.toNNReal
    have hD := actualLifetimeRegularDensity_properties (families i) (regular i) hNull hanchor hscale ht₀
    rw [(hD.1 u).2] at hf
    apply ((integrable_withDensity_iff_integrable_smul₀' (hp i).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf).congr
    exact Eventually.of_forall fun w => by
      dsimp only
      have hpos : 0 ≤ p i t (x i) w := hD.2.1 u w
      rw [ENNReal.toReal_ofReal hpos, smul_eq_mul, mul_comm]
  change ν.real A = _
  rw [hν]
  simp only [A,U,Q] at hIntA ⊢
  cases side
  · rw [edgeExtremalEvent_inter_lower I z] at hIntA ⊢
    apply integral_edgeLowerDeterminant_terminal (by omega) (regular 0).isOpen
      (regular 0).ordConnected p t x hz hp hc _ hIntA
    intro i m y _
    apply ((hMom i (((Polynomial.C y - Polynomial.X)^m) *
      Polynomial.C ((m.factorial : ℝ)⁻¹))).integrableOn (s := I ∩ Iic y)).congr
    exact Eventually.of_forall fun w => by
      simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,
        Polynomial.eval_X,edgePrimitiveWeight,div_eq_mul_inv]
  · rw [edgeExtremalEvent_inter_upper I z] at hIntA ⊢
    apply integral_edgeUpperDeterminant_terminal (by omega) (regular 0).isOpen
      (regular 0).ordConnected p t x hz hp hc _ hIntA
    intro i m y _
    apply ((hMom i (((Polynomial.X - Polynomial.C y)^m) *
      Polynomial.C ((m.factorial : ℝ)⁻¹))).integrableOn (s := I ∩ Ici y)).congr
    exact Eventually.of_forall fun w => by
      simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,
        Polynomial.eval_X,edgePrimitiveWeight,div_eq_mul_inv]

include a₂ a₁ a₀ b₁ b₀ ha hb in
/-- Apply the edge distribution formula to any measurable observation
with the actual edge transition law. -/
theorem actualEdge_extremal_probability_of_transition (side : Bool)
    {t : ℝ} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) {z : ℝ} (hz : z ∈ I)
    (X : Ω → Fin (n+1) → ℝ) (hX : Measurable X)
    (hNN : ∀ y ∈ edgeStrictInterior side I, 0 ≤ edgeDeterminant (V side) t x y)
    (hLaw : Measure.map X P = (volume.restrict (edgeStrictInterior side I)).withDensity
      (fun y => ENNReal.ofReal (edgeDeterminant (V side) t x y))) :
    P.real {sample | if side then z ≤ X sample (Fin.last n) else X sample (Fin.last n) ≤ z} =
      edgeExtremalDeterminant side I p t x z := by
  let ν := Measure.map X P
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have h := actualEdge_extremal_measure_of_transition d families regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb side ht x hx hz ν hNN hLaw
  have hA : X ⁻¹' edgeExtremalEvent side z =
      {sample | if side then z ≤ X sample (Fin.last n) else X sample (Fin.last n) ≤ z} := by
    cases side <;> rfl
  rw [measureReal_def, show ν (edgeExtremalEvent side z) = _ from
    Measure.map_apply hX (measurableSet_edgeExtremalEvent side z), hA] at h
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
