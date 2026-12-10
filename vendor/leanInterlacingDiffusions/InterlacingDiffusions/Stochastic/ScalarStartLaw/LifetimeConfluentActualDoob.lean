module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentLampertiEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralGroundDoob

/-! The normalized confluent row is an entrance for the actual
Karlin–McGregor Doob semigroup under the source eigenfunction condition. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}

local notation "J" => interiorStrictChamber I n
local notation "μ" => (interiorChamberReferenceMeasure (n := n) (volume : Measure ℝ) I)
local notation "d" => actualLifetimeRegularDensity F R hNull hc hk
local notation "K" => actualFellerKMKernel F R hNull hc hk

theorem measurable_lifetime_strictDoobDeterminantDensity
    (h : Fin n → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun y : J => evaluationDeterminant h y.val)) (t : ℝ≥0) :
    Measurable (uncurry (strictDoobDeterminantDensity (I := I) d h rate t)) := by
  by_cases ht : 0 < t
  · let τ : ScalarPositiveTime := ⟨t,ht⟩
    have hEntry (i j : Fin n) : Measurable (fun z : J × J => d t (z.1.val i) (z.2.val j)) := by
      have hx : Measurable (fun z : J × J => (⟨z.1.val i,z.1.property.2 i⟩ : I)) := by
        exact ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
      have hy : Measurable (fun z : J × J => z.2.val j) :=
        (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
      exact (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
        ((hx.prodMk (measurable_const (a := τ))).prodMk hy)
    have hDet : Measurable (fun z : J × J => determinantKernel (d t) z.1.val z.2.val) := by
      have H : Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) :=
        continuous_id.matrixOf.matrix_det
      exact H.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => hEntry i j)
    change Measurable (fun z : J × J => ENNReal.ofReal
      (Real.exp (-rate * t) * evaluationDeterminant h z.2.val *
        (determinantKernel (d t) z.1.val z.2.val / evaluationDeterminant h z.1.val)))
    exact ((measurable_const.mul (hMeas.comp measurable_snd)).mul
      (hDet.div (hMeas.comp measurable_fst))).ennreal_ofReal
  · have h₀ : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst t
    have hd : ∀ x y, d 0 x y = 0 := by
      intro x y
      classical
      simp [actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity, halfTimeRieszDensity,
        actualLifetimeRieszRow, actualKernelL2Riesz]
    have he : uncurry (strictDoobDeterminantDensity (I := I) d h rate 0) =
        fun _ : J × J => ENNReal.ofReal (if n = 0 then 1 else 0) := by
      cases n with
      | zero =>
          funext z
          simp [uncurry, strictDoobDeterminantDensity, doobDeterminantDensity, evaluationDeterminant]
      | succ n =>
          funext z
          simp only [uncurry, strictDoobDeterminantDensity, doobDeterminantDensity, hd,
            NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, Nat.succ_ne_zero, ite_false]
          have hDet : evaluationDeterminant (fun (_ : Fin (n+1)) (_ : ℝ) => (0 : ℝ)) z.1.val = 0 := by
            change (0 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).det = 0
            exact Matrix.det_zero
          rw [hDet, zero_div, mul_zero]
    rw [he]
    exact measurable_const

/-- The literal density row is the actual h-transform at every positive
time. Its equality uses the Lebesgue density of the killed physical row. -/
theorem densityKernel_lifetime_strictDoobDeterminant_eq_actual
    (h : Fin n → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun y : J => evaluationDeterminant h y.val))
    (hPos : ∀ y : J, 0 < evaluationDeterminant h y.val)
    {t : ℝ≥0} (ht : 0 < t) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t) =
      actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t)
        (fun y : J => ENNReal.ofReal (evaluationDeterminant h y.val)) := by
  let : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let ι : J → Fin n → ℝ := Subtype.val
  have hJM := (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hEmb : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hJM
  let H := Function.extend ι (fun z : J => evaluationDeterminant h z.val) (fun _ => 0)
  have hHM : Measurable H := hEmb.measurable_extend hMeas measurable_const
  have hH (z : J) : H z.val = evaluationDeterminant h z.val :=
    hEmb.injective.extend_apply _ _ _
  ext z S hS
  have hEq :
      densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t) z =
        actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t)
          (fun y : J => ENNReal.ofReal (evaluationDeterminant h y.val)) z := by
    apply hEmb.map_injective
    let f (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * H y / H z.val *
      determinantKernel (d t) z.val y)
    have hf : Measurable f := by
      have hDet : Measurable (fun y : Fin n → ℝ => determinantKernel (d t) z.val y) := by
        have he (i : Fin n) : Measurable (d t (z.val i)) := by
          let zi : I := ⟨z.val i,z.property.2 i⟩
          let τ : ScalarPositiveTime := ⟨t,ht⟩
          exact (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
            (measurable_const.prodMk measurable_id : Measurable fun y : ℝ => ((zi,τ),y))
        have hcDet : Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) :=
          continuous_id.matrixOf.matrix_det
        exact hcDet.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j =>
          (he i).comp (measurable_pi_apply j))
      exact (((hHM.const_mul _).div_const _).mul hDet).ennreal_ofReal
    have hFormula : strictDoobDeterminantDensity (I := I) d h rate t z = f ∘ ι := by
      funext y
      unfold strictDoobDeterminantDensity doobDeterminantDensity f
      change ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * evaluationDeterminant h y.val *
          (determinantKernel (d t) z.val y.val / evaluationDeterminant h z.val)) = _
      change _ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * H y.val / H z.val *
        determinantKernel (d t) z.val y.val)
      rw [hH, hH]
      congr 1
      ring
    rw [densityKernel_apply μ (measurable_lifetime_strictDoobDeterminantDensity F R hNull hc hk h rate hMeas t),
      hFormula, map_withDensity_observable _ _ _ hEmb.measurable hf,
      interiorChamberReferenceMeasure_volume R.isOpen, map_comap_subtype_coe hJM]
    have hp : ∀ y ∈ interiorStrictChamber I n, 0 < H y := by
      intro y hy
      simpa only [hH (⟨y,hy⟩ : J)] using hPos (⟨y,hy⟩ : J)
    have he : (fun y : J => ENNReal.ofReal (H y.val)) =
        (fun y : J => ENNReal.ofReal (evaluationDeterminant h y.val)) := funext fun y =>
      congrArg ENNReal.ofReal (hH y)
    rw [← he]
    exact (actualFellerKMDoobKernel_map_weighted_density F R hNull hc hk H hHM hp rate t ht z).symm
  rw [hEq]

/-- Actual lifetime-source entrance for the determinant eigenfunction.
The Markov normalization and Chapman–Kolmogorov premises are discharged
by the checked killed eigenfunction relation and source semigroup. -/
theorem lifetimeConfluentDoob_entranceLaw_of_actual_eigenfunction
    {N : ℕ} {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {x : ℝ} (hx : x ∈ I) (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((N+1)-1 : ℕ) (fun z => d t z y) x)
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val) :
    let H (y : interiorStrictChamber I (N+1)) := ENNReal.ofReal (evaluationDeterminant h y.val)
    let Q (t : ℝ≥0) := actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d h rate x
    (∀ t y, ∫⁻ z, H z ∂K t y = fellerDoobEigenvalue rate t * H y) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw Q ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  intro H Q ν hEig
  let σ := interiorChamberReferenceMeasure (n := N+1) (volume : Measure ℝ) I
  let : SigmaFinite σ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let G (t : ℝ≥0) := densityKernel σ (strictDoobDeterminantDensity (I := I) d h rate t)
  have hEq (t : ℝ≥0) (ht : 0 < t) : G t = Q t :=
    densityKernel_lifetime_strictDoobDeterminant_eq_actual F R hNull hc hk h rate hMeas hPos ht
  obtain ⟨_,hMarkov,hCK⟩ := actualFellerKMDoobKernel_semigroup F R hNull hc hk
    (fellerDoobEigenvalue rate) H hMeas.ennreal_ofReal
    (fun y => ⟨ENNReal.ofReal_pos.mpr (hPos y), ENNReal.ofReal_lt_top⟩)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hEig
  have hMarkovG (t : ℝ≥0) (ht : 0 < t) : IsMarkovKernel (G t) := hEq t ht ▸ hMarkov t
  have hCKG (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) : G t ∘ₖ G s = G (s+t) := by
    rw [hEq s hs, hEq t ht, hEq _ (add_pos hs ht)]
    exact (hCK s t).symm
  obtain ⟨hν,hEnter,hTendsto⟩ := lifetimeConfluentDoob_entranceLaw_all_ranks F R hNull hc hk
    hb hdual hx h rate hh hW hJet hMeas hPos
    (measurable_lifetime_strictDoobDeterminantDensity F R hNull hc hk h rate hMeas) hMarkovG hCKG
  refine ⟨hν,?_,hTendsto⟩
  intro s t hs ht
  rw [← hEq t ht]
  exact hEnter s t hs ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
