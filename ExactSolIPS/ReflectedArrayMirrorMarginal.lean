module

public import ExactSolIPS.ReflectedArrayMarginal
public import ExactSolIPS.ReflectedArrayMirror

/-!
Downward signed edge marginal in Proposition 4.6, obtained by mirroring the
actual triangular Lebesgue array and applying the generic upward auxiliary
integral. The scalar polynomial moments produce the needed signed Fubini
bounds. Column-reversal and upper-primitive signs are evaluated explicitly.
The independently named Schütz transition law remains a premise only when
identifying the marginal with a separately specified reflected process.
-/

@[expose] public section
open MeasureTheory Set Matrix
open scoped BigOperators Topology NNReal
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Generic ordered right-edge density from the literal top determinant. -/
def rightPrimitiveDeterminantDensity (I : Interval) {N : ℕ}
    (f : Fin N → ℝ → ℝ) (v : Fin N → ℝ) : ℝ :=
  if Monotone v then (Matrix.of (fun i j : Fin N =>
    leftIntegral I (N-(j.val+1)) (f i) (v j))).det else 0

/-- Fixed right-edge fibre evaluation, using scalar moments rather than
postulating a marginal law. -/
theorem integral_reflectedArrayDeterminantDensity_rightEdge
    (I : Interval) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) I.carrier)
    (hMom : ∀ i, PolynomialWeightIntegrable I (f i))
    (v : Fin N → ℝ) (hv : ∀ i, v i ∈ I.carrier) :
    (∫ A, reflectedArrayDeterminantDensity I f A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) (finiteEdgeExtension v)) =
      rightPrimitiveDeterminantDensity I f v := by
  let edges := finiteEdgeExtension v
  have hInterior : ∀ k < N, edges k ∈ I.carrier := by
    intro k hk
    simpa only [edges, finiteEdgeExtension, dite_eq_left hk] using hv ⟨k,hk⟩
  have he : reflectedArrayDeterminantDensity I f =ᵐ[
      rightPinnedArrayReference N (volume.restrict I.carrier) edges]
      rightInterlacingArrayTest f := by
    filter_upwards [rightPinnedArray_mem_carrier_ae I N edges hInterior] with A hA
    have hs : ReflectedArraySupport I A ↔ ReflectedArrayInterlaces A :=
      ⟨And.right, fun hi => ⟨hA,hi⟩⟩
    simp only [reflectedArrayDeterminantDensity, hs, rightInterlacingArrayTest]
  unfold rightPrimitiveDeterminantDensity
  split_ifs with hmono
  · have hEdges : MonotoneOn edges (Iio N) := by
      intro a ha b hb hab
      change a < N at ha
      change b < N at hb
      simpa only [edges, finiteEdgeExtension, dite_eq_left ha, dite_eq_left hb] using
        hmono (show (⟨a,ha⟩ : Fin N) ≤ ⟨b,hb⟩ from hab)
    rw [integral_congr_ae he, ← integral_rightAuxiliaryArray_eq_interlacing
      (volume.restrict I.carrier) edges f hEdges
      (rightHistoryStageIntegrability_of_local_scalar_bounds I edges f hf hMom hInterior)]
    have h := integral_rightAuxiliaryArray_primitiveDet I edges f hMom hInterior
      (rightHistoryStageIntegrability_of_local_scalar_bounds I edges f hf hMom hInterior)
    simpa only [edges, finiteEdgeExtension_apply] using h
  · apply integral_eq_zero_of_ae
    filter_upwards [rightPinnedArray_mem_carrier_ae I N edges hInterior,
      reflectedArrayEdge_up_pinned_ae N (volume.restrict I.carrier) edges] with A hA hEdge
    have he : reflectedArrayEdge .up A = v := by
      simpa only [edges, finiteEdgeExtension_apply] using hEdge
    have hn : ¬ReflectedArraySupport I A := by
      intro h
      apply hmono
      rw [← he]
      exact h.2.rightEdge_monotone
    simp only [reflectedArrayDeterminantDensity, ite_eq_right hn, Pi.zero_apply]

/-- Generic signed Borel pushforward, retaining precisely the scalar
continuity and polynomial absolute moments needed by the array proof. -/
theorem integral_reflectedArrayDeterminantDensity_rightEdge_borel
    (I : Interval) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) I.carrier)
    (hMom : ∀ i, PolynomialWeightIntegrable I (f i))
    (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    (∫ A in (reflectedArrayEdge .up) ⁻¹' B, reflectedArrayDeterminantDensity I f A
      ∂reflectedArrayReference I N) =
      ∫ v in B, rightPrimitiveDeterminantDensity I f v
        ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier) := by
  have hEdge : Measurable (reflectedArrayEdge (N := N) .up) :=
    Measurable.of_eval fun j => measurable_pi_apply (⟨j, Fin.last j.val⟩ : ReflectedArraySite N)
  have hρ := integrable_reflectedArrayDeterminantDensity_of_moments I f hMom
  have hF : Integrable (fun A => reflectedArrayDeterminantDensity I f A *
      B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge .up A)) (reflectedArrayReference I N) := by
    have h := hρ.indicator (hB.preimage hEdge)
    apply h.congr
    filter_upwards [] with A
    by_cases hA : reflectedArrayEdge .up A ∈ B <;> simp [hA]
  have h := integral_reflectedArrayReference_edge_test I N
    (reflectedArrayDeterminantDensity I f) (B.indicator (fun _ => (1 : ℝ))) hF
  have heq : (fun A => reflectedArrayDeterminantDensity I f A *
      B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge .up A)) =
      ((reflectedArrayEdge .up) ⁻¹' B).indicator (reflectedArrayDeterminantDensity I f) := by
    funext A
    by_cases hA : reflectedArrayEdge .up A ∈ B <;> simp [hA]
  rw [heq, integral_indicator (hB.preimage hEdge)] at h
  rw [h, ← integral_indicator hB]
  apply integral_congr_ae
  have hInterior : ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier),
      ∀ i, v i ∈ I.carrier := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => volume.restrict I.carrier)).eventually
      (ae_restrict_mem I.measurableSet_carrier)
  filter_upwards [hInterior] with v hv
  rw [integral_reflectedArrayDeterminantDensity_rightEdge I f hf hMom v hv]
  by_cases hV : v ∈ B <;> simp [hV]

/-- Coordinatewise scalar reflection of the finite edge reference. -/
theorem measurePreserving_edgeNeg (I : Interval) (N : ℕ) :
    MeasurePreserving (fun v : Fin N → ℝ => -v)
      (Measure.pi (fun _ : Fin N => volume.restrict I.carrier))
      (Measure.pi (fun _ : Fin N => volume.restrict I.mirror.carrier)) :=
  measurePreserving_pi _ _ (fun _ => I.measurePreserving_neg_mirror)

/-- The downward Borel marginal of the actual signed array, expressed as
unsigned primitives on the reflected interval. All scalar analytic premises
are the named starting-derivative estimates already used on the upward side. -/
theorem integral_reflectedArrayDensity_leftEdge_mirrored_borel
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    (∫ A in (reflectedArrayEdge .down) ⁻¹' B, reflectedArrayDensity p x t A
      ∂reflectedArrayReference I N) =
      Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k) *
      ∫ v in B, rightPrimitiveDeterminantDensity I.mirror
        (fun i u => reflectedArrayTerminalFunctions p x t i (-u)) (-v)
        ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier) := by
  let f := reflectedArrayTerminalFunctions p x t
  let g : Fin N → ℝ → ℝ := fun i u => f i (-u)
  let B' : Set (Fin N → ℝ) := (fun v => -v) ⁻¹' B
  have hB' : MeasurableSet B' := hB.preimage measurable_neg
  have hScalar (i : Fin N) : PolynomialWeightIntegrable I (f i) ∧
      ContinuousOn (f i) I.carrier := by
    have hN : 1 ≤ N := by have := i.isLt; omega
    have h := hBounds N (N-(i.val+1)) hN le_rfl t ht (x i) (hx i)
    have heq : f i = levelStartDerivative p N (N-(i.val+1)) t (x i) := by
      funext y
      exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
    rwa [heq]
  have hgCont : ∀ i, ContinuousOn (g i) I.mirror.carrier := by
    intro i
    exact (hScalar i).2.comp continuous_neg.continuousOn (by
      intro u hu
      simpa only [Interval.mirror_mirror] using (I.mirror.neg_mem_mirror_carrier u).mpr hu)
  have hgMom : ∀ i, PolynomialWeightIntegrable I.mirror (g i) :=
    fun i => (hScalar i).1.mirror
  have hEdge : Measurable (reflectedArrayEdge (N := N) .down) :=
    Measurable.of_eval fun j => measurable_pi_apply (⟨j,0⟩ : ReflectedArraySite N)
  have hMirror := integral_reflectedArrayDensity_mirror p x t
    (((reflectedArrayEdge .down) ⁻¹' B).indicator (fun _ => (1:ℝ)))
  have heqL : (fun A => ((reflectedArrayEdge .down) ⁻¹' B).indicator (fun _ => (1:ℝ)) A *
      reflectedArrayDensity p x t A) =
      ((reflectedArrayEdge .down) ⁻¹' B).indicator (reflectedArrayDensity p x t) := by
    funext A
    by_cases ha : reflectedArrayEdge .down A ∈ B <;> simp [ha]
  rw [heqL, integral_indicator (hB.preimage hEdge)] at hMirror
  rw [hMirror]
  congr 1
  have heqR : (fun A => ((reflectedArrayEdge .down) ⁻¹' B).indicator (fun _ => (1:ℝ))
      (reflectedArrayMirror A) * reflectedArrayDeterminantDensity I.mirror g A) =
      ((reflectedArrayEdge .up) ⁻¹' B').indicator (reflectedArrayDeterminantDensity I.mirror g) := by
    funext A
    have he : reflectedArrayEdge .down (reflectedArrayMirror A) = -reflectedArrayEdge .up A := by
      funext j
      exact reflectedArrayEdge_mirror_down A j
    simp only [Set.indicator, mem_preimage, he, B']
    split_ifs <;> simp
  change (∫ A, _ * reflectedArrayDeterminantDensity I.mirror g A ∂_) = _
  rw [heqR, integral_indicator
    (hB'.preimage (Measurable.of_eval fun j =>
      measurable_pi_apply (⟨j,Fin.last j.val⟩ : ReflectedArraySite N))),
    integral_reflectedArrayDeterminantDensity_rightEdge_borel I.mirror g hgCont hgMom B' hB']
  have hNeg := (measurePreserving_edgeNeg I N).setIntegral_preimage_emb
    (MeasurableEquiv.piCongrRight (fun _ : Fin N => MeasurableEquiv.neg ℝ)).measurableEmbedding
    (rightPrimitiveDeterminantDensity I.mirror g) B'
  have hs : (fun v : Fin N → ℝ => -v) ⁻¹' B' = B := by
    ext v
    simp [B']
  rw [hs] at hNeg
  exact hNeg.symm

theorem measurableSet_antitone_vector (N : ℕ) :
    MeasurableSet {v : Fin N → ℝ | Antitone v} := by
  simp only [Antitone, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

theorem reflectedTransitionMeasure_down_eq_restrict (I : Interval) (N : ℕ) :
    reflectedTransitionMeasure .down I N =
      (Measure.pi (fun _ : Fin N => volume.restrict I.carrier)).restrict
        {v : Fin N → ℝ | Antitone v} := by
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (measurableSet_antitone_vector N)]
  unfold reflectedTransitionMeasure
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Direction.chamber]
  exact and_comm

/-- Downward Proposition 4.6 as a signed Borel pushforward. Reflection and
upper-primitive signs have both been evaluated, not supplied as a marginal
hypothesis. The scalar neighboring-kernel convolution remains explicit. -/
theorem integral_reflectedArrayDensity_leftEdge_borel
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    (∫ A in (reflectedArrayEdge .down) ⁻¹' B, reflectedArrayDensity p x t A
      ∂reflectedArrayReference I N) =
      ∫ v in B, reflectedTransitionDeterminant .down p t x v
        ∂reflectedTransitionMeasure .down I N := by
  rw [integral_reflectedArrayDensity_leftEdge_mirrored_borel p hBounds x hx t ht B hB,
    ← integral_const_mul]
  have hTop : reflectedArrayTerminalFunctions p x t = reflectedTopRowFunctions p t x := by
    funext i y
    exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
  have hAE : (fun v : Fin N → ℝ =>
      Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k) *
        rightPrimitiveDeterminantDensity I.mirror
          (fun i u => reflectedArrayTerminalFunctions p x t i (-u)) (-v)) =ᵐ[
      Measure.pi (fun _ : Fin N => volume.restrict I.carrier)]
      {v : Fin N → ℝ | Antitone v}.indicator (reflectedTransitionDeterminant .down p t x) := by
    have hInterior : ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier),
        ∀ i, v i ∈ I.carrier := by
      rw [ae_all_iff]
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => volume.restrict I.carrier)).eventually
        (ae_restrict_mem I.measurableSet_carrier)
    filter_upwards [hInterior] with v hv
    have hm : Monotone (-v) ↔ Antitone v := by
      constructor <;> intro h i j hij <;> simpa only [Pi.neg_apply, neg_le_neg_iff] using h hij
    by_cases hvOrd : Antitone v
    · rw [Set.indicator_of_mem hvOrd]
      unfold rightPrimitiveDeterminantDensity
      rw [ite_eq_left (hm.mpr hvOrd), hTop]
      have hd := reflectedTransitionDeterminant_down_eq_unsignedTopPrimitives
        hAdjacent hBounds x v hx hv t ht
      simpa only [Pi.neg_apply, neg_mul] using hd.symm
    · rw [Set.indicator_of_notMem hvOrd]
      unfold rightPrimitiveDeterminantDensity
      rw [ite_eq_right (mt hm.mp hvOrd), mul_zero]
  rw [integral_congr_ae (ae_restrict_of_ae hAE), reflectedTransitionMeasure_down_eq_restrict,
    Measure.restrict_comm hB, ← integral_indicator (measurableSet_antitone_vector N)]

/-- The stated convolution and derivative bounds identify the signed-array edge marginal
with the descending reflected law, using its Schütz determinant density. -/
theorem hasReflectedEdgeMarginal_down_of_rightAdjacentDerivativeConvolution
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (P : Process Ω N) (t : ℝ≥0) (ht : 0 < t)
    (hlaw : HasReflectedDeterminantLaw .down p x P t) :
    HasReflectedEdgeMarginal (reflectedArrayReference I N) (reflectedArrayDensity p x t) .down P t := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  apply hasReflectedEdgeMarginal_of_determinant .down p x P t
    (reflectedArrayReference I N) (reflectedArrayDensity p x t) hlaw
  intro B hB
  have hEdge : Measurable (reflectedArrayEdge (N := N) .down) :=
    Measurable.of_eval fun j => measurable_pi_apply (⟨j,0⟩ : ReflectedArraySite N)
  have hρ := integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx t htR
  have heq : (fun A => reflectedArrayDensity p x t A *
      B.indicator (fun _ => (1:ℝ)) (reflectedArrayEdge .down A)) =
      ((reflectedArrayEdge .down) ⁻¹' B).indicator (reflectedArrayDensity p x t) := by
    funext A
    by_cases ha : reflectedArrayEdge .down A ∈ B <;> simp [ha]
  rw [heq]
  exact ⟨hρ.indicator (hB.preimage hEdge), by
    rw [integral_indicator (hB.preimage hEdge)]
    exact integral_reflectedArrayDensity_leftEdge_borel p hAdjacent hBounds x hx t htR B hB⟩

/-- Source-aligned analytic inputs: (42), differentiated primitive exchange
from local domination, scalar polynomial exchange (only the constant test
is needed for centering), and the independently named reflected law. -/
theorem hasReflectedEdgeMarginal_down_of_localDomination
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ReflectedLeftIntegralLocalDomination p)
    (hEx : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val+1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (P : Process Ω N) (t : ℝ≥0) (ht : 0 < t)
    (hlaw : HasReflectedDeterminantLaw .down p x P t) :
    HasReflectedEdgeMarginal (reflectedArrayReference I N) (reflectedArrayDensity p x t) .down P t :=
  hasReflectedEdgeMarginal_down_of_rightAdjacentDerivativeConvolution p
    (reflectedRightAdjacentDerivativeConvolution_of_left
      (reflectedAdjacentDerivativeConvolution_of_identity p hAdjacent
        (reflectedLeftIntegralDerivativeExchange_of_localDomination p hBounds hLocal)) hEx)
    hBounds x hx P t ht hlaw

end
end ExactSolIPS
