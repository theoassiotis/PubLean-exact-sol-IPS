import ExactSolIPS.NoncollidingChainLaw
import ExactSolIPS.CorrelationSlices
import ExactSolIPS.DoobTilt
import InfiniteDyson.FiniteGaussianAntisymmetrization

   
                                                                       
                                         
                                                                         
                                                                           
                                                                 
  

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open ExactSolIPS InfiniteDyson
open scoped BigOperators ENNReal NNReal

set_option backward.isDefEq.respectTransparency false

/-- Labelled symmetric-test density for a finite grid measure, independent of
any process realization. -/
def HasLabelledGridDensity {N M : ℕ} (μ : Measure (Fin M → Fin N → ℝ))
    (ρ : (Fin M → Fin N → ℝ) → ℝ) : Prop :=
  ∀ G : (Fin M → Fin N → ℝ) → ℂ, Measurable G → (∃ C : ℝ, ∀ y, ‖G y‖ ≤ C) →
    (∀ (σ : Fin M → Equiv.Perm (Fin N)) y, G (fun l i => y l (σ l i)) = G y) →
    (∫ y, G y ∂μ) = ∫ y, G y * (ρ y : ℂ)

/-- The iterated ordered row reference is exactly the restriction of the
ordinary array Lebesgue measure to all physical strict chambers. -/
theorem orderedArrayMeasure_eq_restrict (I : Interval) (N M : ℕ) :
    (Measure.pi fun _ : Fin M => orderedRowMeasure I N) =
      (volume : Measure (Fin M → Fin N → ℝ)).restrict
        {y | ∀ k, ExactSolIPS.strictChamber I (y k)} := by
  have hset : {y : Fin M → Fin N → ℝ | ∀ k, ExactSolIPS.strictChamber I (y k)} =
      Set.univ.pi (fun _ : Fin M => {z : Fin N → ℝ | ExactSolIPS.strictChamber I z}) := by
    ext y
    simp
  rw [volume_pi, hset, Measure.restrict_pi_pi]
  rfl

/-- Ordered integrability of a symmetric physical integrand implies full
integrability, and its full integral has exactly `(N!)^M` equal chamber terms. -/
theorem integrable_integral_array_symmetric_of_ordered
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N M : ℕ} (I : Interval) (F : (Fin M → Fin N → ℝ) → E)
    (hSym : ∀ (σ : Fin M → Equiv.Perm (Fin N)) y, F (finiteRowCoordinatePerm σ y) = F y)
    (hSupport : ∀ y, (¬∀ k i, y k i ∈ I.carrier) → F y = 0)
    (hOrd : Integrable F (Measure.pi fun _ : Fin M => orderedRowMeasure I N)) :
    Integrable F ∧
      (∫ y, F y) = (N.factorial ^ M) •
        (∫ y, F y ∂Measure.pi fun _ : Fin M => orderedRowMeasure I N) := by
  classical
  let S := finiteRowStrictChamber M N
  let T := {y : Fin M → Fin N → ℝ | ∀ k, ExactSolIPS.strictChamber I (y k)}
  have hS : MeasurableSet S := measurableSet_finiteRowStrictChamber M N
  have hT : MeasurableSet T := by
    simp only [T, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun k =>
      (measurableSet_strictChamber I N).preimage (measurable_pi_apply k))
  have hν : (Measure.pi fun _ : Fin M => orderedRowMeasure I N) = volume.restrict T :=
    orderedArrayMeasure_eq_restrict I N M
  have hInd : S.indicator F = T.indicator F := by
    funext y
    by_cases hs : y ∈ S
    · by_cases ht : y ∈ T
      · simp [Set.indicator, hs, ht]
      · have hphys : ¬∀ k i, y k i ∈ I.carrier := by
          intro hp
          exact ht (fun k => ⟨hp k,hs k⟩)
        simp [Set.indicator, hs, ht, hSupport y hphys]
    · have ht : y ∉ T := fun h => hs (fun k => (h k).2)
      simp [Set.indicator, hs, ht]
  have hOrdS : IntegrableOn F S volume := by
    apply (integrable_indicator_iff hS).mp
    rw [hInd]
    apply (integrable_indicator_iff hT).mpr
    rwa [hν] at hOrd
  have hPerm (σ : Fin M → Equiv.Perm (Fin N)) :
      IntegrableOn F (finitePermutedRowChamber σ) volume := by
    have h := (measurePreserving_finiteRowCoordinatePerm σ).integrableOn_comp_preimage
      (finiteRowCoordinatePerm σ).measurableEmbedding |>.mpr hOrdS
    change IntegrableOn (fun y => F (finiteRowCoordinatePerm σ y))
      (finitePermutedRowChamber σ) volume at h
    simpa only [hSym] using h
  have hCover : ∀ᵐ y : Fin M → Fin N → ℝ ∂volume,
      y ∈ ⋃ σ : Fin M → Equiv.Perm (Fin N), finitePermutedRowChamber σ := by
    rw [iUnion_finitePermutedRowChamber]
    apply Filter.eventually_all.mpr
    intro k
    rw [volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin M =>
      (volume : Measure (Fin N → ℝ))) k).ae (by
        rw [volume_pi]
        exact InterlacingDiffusions.ae_injective_tuple volume N)
  have hFull : Integrable F := by
    have hi := integrableOn_finite_iUnion.mpr hPerm
    have hu : IntegrableOn F Set.univ volume := hi.mono_set_ae (by
      filter_upwards [hCover] with y hy
      exact fun _ => hy)
    simpa only [integrableOn_univ] using hu
  have hPiece (σ : Fin M → Equiv.Perm (Fin N)) :
      (∫ y in finitePermutedRowChamber σ, F y) = ∫ y in S, F y := by
    have h := (measurePreserving_finiteRowCoordinatePerm σ).setIntegral_preimage_emb
      (finiteRowCoordinatePerm σ).measurableEmbedding F S
    change (∫ y in finitePermutedRowChamber σ, F (finiteRowCoordinatePerm σ y)) =
      ∫ y in S, F y at h
    simpa only [hSym] using h
  have hST : (∫ y in S, F y) = ∫ y in T, F y := by
    rw [← integral_indicator hS, hInd, integral_indicator hT]
  refine ⟨hFull, ?_⟩
  calc
    _ = ∫ y in ⋃ σ : Fin M → Equiv.Perm (Fin N), finitePermutedRowChamber σ, F y :=
      integral_eq_setIntegral hCover F
    _ = ∑ σ : Fin M → Equiv.Perm (Fin N), ∫ y in finitePermutedRowChamber σ, F y :=
      integral_iUnion_fintype measurableSet_finitePermutedRowChamber
        (pairwise_disjoint_finitePermutedRowChamber M N) hPerm
    _ = ∑ _σ : Fin M → Equiv.Perm (Fin N), ∫ y in S, F y := by simp_rw [hPiece]
    _ = (N.factorial ^ M) • ∫ y in S, F y := by simp [Fintype.card_perm]
    _ = _ := by rw [hST, ← hν]

/-- An actual ordered joint measure gives all bounded complex observation
expectations, with integrability of the weighted ordered tests proved. -/
theorem orderedGrid_integral_of_law
    {N M : ℕ} {I : Interval}
    (μ : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (Fin M → Fin N → ℝ) → ℝ)
    (hLaw : μ =
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hρ : AEMeasurable ρ (Measure.pi fun _ : Fin M => orderedRowMeasure I N))
    (hρpos : 0 ≤ᵐ[Measure.pi fun _ : Fin M => orderedRowMeasure I N] ρ)
    (G : (Fin M → Fin N → ℝ) → ℂ) (hG : Measurable G)
    (hBound : ∃ C : ℝ, ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y => G y * (ρ y : ℂ))
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N) ∧
    (∫ y, G y ∂μ) =
      ∫ y, G y * (ρ y : ℂ) ∂Measure.pi fun _ : Fin M => orderedRowMeasure I N := by
  let ν := Measure.pi fun _ : Fin M => orderedRowMeasure I N
  have hProb : IsProbabilityMeasure (ν.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
    rw [← hLaw]
    infer_instance
  let : IsProbabilityMeasure (ν.withDensity (fun y => ENNReal.ofReal (ρ y))) := hProb
  obtain ⟨C,hC⟩ := hBound
  have hGInt : Integrable G (ν.withDensity (fun y => ENNReal.ofReal (ρ y))) :=
    Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hC)
  have hFin : ∀ᵐ y ∂ν, ENNReal.ofReal (ρ y) < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hEq : (fun y => (ENNReal.ofReal (ρ y)).toReal • G y) =ᵐ[ν]
      (fun y => G y * (ρ y : ℂ)) := by
    filter_upwards [hρpos] with y hy
    simp only [ENNReal.toReal_ofReal hy, Complex.real_smul, mul_comm]
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal hFin).mp hGInt).congr hEq, ?_⟩
  calc
    _ = ∫ y, G y ∂ν.withDensity (fun y => ENNReal.ofReal (ρ y)) := by rw [hLaw]
    _ = ∫ y, (ENNReal.ofReal (ρ y)).toReal • G y ∂ν :=
      integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal hFin G
    _ = _ := integral_congr_ae hEq

theorem orderedObservation_integral_of_law
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval}
    (P : Process Ω N) (times : Fin M → ℝ≥0)
    (ρ : (Fin M → Fin N → ℝ) → ℝ)
    (hLaw : Measure.map (fun ω => fun k => P.path (times k) ω) P.law =
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hρ : AEMeasurable ρ (Measure.pi fun _ : Fin M => orderedRowMeasure I N))
    (hρpos : 0 ≤ᵐ[Measure.pi fun _ : Fin M => orderedRowMeasure I N] ρ)
    (G : (Fin M → Fin N → ℝ) → ℂ) (hG : Measurable G)
    (hBound : ∃ C : ℝ, ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y => G y * (ρ y : ℂ))
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N) ∧
    (∫ ω, G (fun k => P.path (times k) ω) ∂P.law) =
      ∫ y, G y * (ρ y : ℂ) ∂Measure.pi fun _ : Fin M => orderedRowMeasure I N := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hObs : Measurable (fun ω => fun k => P.path (times k) ω) :=
    Measurable.of_eval (fun k => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl))
  let : IsProbabilityMeasure (Measure.map (fun ω => fun k => P.path (times k) ω) P.law) :=
    (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  have h := orderedGrid_integral_of_law _ ρ hLaw hρ hρpos G hG hBound
  refine ⟨h.1, ?_⟩
  rw [← integral_map hObs.aemeasurable hG.aestronglyMeasurable]
  exact h.2

/-- Row symmetrization of the actual ordered law gives the precise labelled
full-product density, including full-product integrability and `(N!)^M`. -/
theorem hasLabelledGridDensity_of_orderedLaw
    {N M : ℕ} {I : Interval}
    (μ : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (Fin M → Fin N → ℝ) → ℝ)
    (hLaw : μ =
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hρ : AEMeasurable ρ (Measure.pi fun _ : Fin M => orderedRowMeasure I N))
    (hρpos : 0 ≤ᵐ[Measure.pi fun _ : Fin M => orderedRowMeasure I N] ρ)
    (hSym : ∀ (σ : Fin M → Equiv.Perm (Fin N)) y, ρ (finiteRowCoordinatePerm σ y) = ρ y)
    (hSupport : ∀ y, (¬∀ k i, y k i ∈ I.carrier) → ρ y = 0) :
    HasLabelledGridDensity μ (fun y => ρ y / (N.factorial : ℝ)^M) := by
  intro G hG hBound hGSym
  have hOrd := orderedGrid_integral_of_law μ ρ hLaw hρ hρpos G hG hBound
  have hSymF (σ : Fin M → Equiv.Perm (Fin N)) y :
      G (finiteRowCoordinatePerm σ y) * (ρ (finiteRowCoordinatePerm σ y) : ℂ) =
        G y * (ρ y : ℂ) := by
    rw [hSym]
    change G (fun l i => y l (σ l i)) * (ρ y : ℂ) = _
    rw [hGSym]
  have hFull := integrable_integral_array_symmetric_of_ordered I
    (fun y => G y * (ρ y : ℂ)) hSymF
    (fun y hy => by rw [hSupport y hy, Complex.ofReal_zero, mul_zero]) hOrd.1
  rw [hOrd.2]
  have hC : (N.factorial : ℂ)^M ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero N)
  have hIntegral : (∫ y, G y * (ρ y : ℂ)) =
      (N.factorial : ℂ)^M * ∫ y, G y * (ρ y : ℂ)
        ∂Measure.pi fun _ : Fin M => orderedRowMeasure I N := by
    simpa only [nsmul_eq_mul, Nat.cast_pow] using hFull.2
  calc
    _ = (∫ y, G y * (ρ y : ℂ)) / (N.factorial : ℂ)^M := by rw [hIntegral]; field_simp
    _ = ∫ y, (G y * (ρ y : ℂ)) / (N.factorial : ℂ)^M := (integral_div _ _).symm
    _ = _ := by
      congr 1
      funext y
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring

theorem hasLabelledObservationDensity_of_orderedLaw
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval}
    (P : Process Ω N) (times : Fin M → ℝ≥0)
    (ρ : (Fin M → Fin N → ℝ) → ℝ)
    (hLaw : Measure.map (fun ω => fun k => P.path (times k) ω) P.law =
      (Measure.pi fun _ : Fin M => orderedRowMeasure I N).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hρ : AEMeasurable ρ (Measure.pi fun _ : Fin M => orderedRowMeasure I N))
    (hρpos : 0 ≤ᵐ[Measure.pi fun _ : Fin M => orderedRowMeasure I N] ρ)
    (hSym : ∀ (σ : Fin M → Equiv.Perm (Fin N)) y, ρ (finiteRowCoordinatePerm σ y) = ρ y)
    (hSupport : ∀ y, (¬∀ k i, y k i ∈ I.carrier) → ρ y = 0) :
    HasLabelledObservationDensity P times (fun y => ρ y / (N.factorial : ℝ)^M) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hObs : Measurable (fun ω => fun k => P.path (times k) ω) :=
    Measurable.of_eval (fun k => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl))
  let : IsProbabilityMeasure (Measure.map (fun ω => fun k => P.path (times k) ω) P.law) :=
    (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  have hGrid := hasLabelledGridDensity_of_orderedLaw _ ρ hLaw hρ hρpos hSym hSupport
  intro G hG hBound hGSym
  rw [← integral_map hObs.aemeasurable hG.aestronglyMeasurable]
  exact hGrid G hG hBound hGSym

#print axioms integrable_integral_array_symmetric_of_ordered
#print axioms orderedObservation_integral_of_law
#print axioms hasLabelledObservationDensity_of_orderedLaw

/-- All intermediate determinant signs cancel, leaving only the initial-row
sign. This is the exact independent-row symmetry needed by the source chain. -/
theorem finiteKilledChainWeight_rowPerm {N M : ℕ}
    (p : Fin M → ℝ → ℝ → ℝ) (x : Fin N → ℝ) (y : Fin M → Fin N → ℝ)
    (ρ : Equiv.Perm (Fin N)) (σ : Fin M → Equiv.Perm (Fin N)) :
    finiteKilledChainWeight p (x ∘ ρ) (finiteRowCoordinatePerm σ y) =
      ((Equiv.Perm.sign ρ : ℤ) : ℝ) * finiteKilledChainWeight p x y := by
  induction M generalizing x ρ with
  | zero =>
    exact finiteVandermonde_coordinatePerm ρ x
  | succ M ih =>
    change InterlacingDiffusions.determinantKernel (p 0) (x ∘ ρ) (y 0 ∘ σ 0) *
      finiteKilledChainWeight (Fin.tail p) (y 0 ∘ σ 0)
        (finiteRowCoordinatePerm (Fin.tail σ) (Fin.tail y)) = _
    rw [ih, determinantKernel_coordinatePerm_left]
    have hr : InterlacingDiffusions.determinantKernel (p 0) x (y 0 ∘ σ 0) =
        ((Equiv.Perm.sign (σ 0) : ℤ) : ℝ) *
          InterlacingDiffusions.determinantKernel (p 0) x (y 0) :=
      Matrix.det_permute' (σ 0) (Matrix.of (fun i j => p 0 (x i) (y 0 j)))
    rw [hr]
    have hs : ((Equiv.Perm.sign (σ 0) : ℤ) : ℝ)^2 = 1 := by norm_cast; simp
    change _ = ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
      (InterlacingDiffusions.determinantKernel (p 0) x (y 0) *
        finiteKilledChainWeight (Fin.tail p) (y 0) (Fin.tail y))
    calc
      _ = ((Equiv.Perm.sign ρ : ℤ) : ℝ) * (((Equiv.Perm.sign (σ 0) : ℤ) : ℝ)^2) *
          (InterlacingDiffusions.determinantKernel (p 0) x (y 0) *
            finiteKilledChainWeight (Fin.tail p) (y 0) (Fin.tail y)) := by ring
      _ = _ := by rw [hs,mul_one]

/-- A colliding observation row forces the chronological determinant product
to vanish pointwise, including a collision in the final row. -/
theorem finiteKilledChainWeight_eq_zero_of_collision {N M : ℕ}
    (p : Fin M → ℝ → ℝ → ℝ) (x : Fin N → ℝ) (y : Fin M → Fin N → ℝ)
    (hCollision : ∃ k, ¬ Function.Injective (y k)) : finiteKilledChainWeight p x y = 0 := by
  induction M generalizing x with
  | zero => obtain ⟨k,_⟩ := hCollision; exact Fin.elim0 k
  | succ M ih =>
    obtain ⟨k,hk⟩ := hCollision
    refine Fin.cases ?_ (fun j hj => ?_) k hk
    · intro h0
      obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h0
      have hd : InterlacingDiffusions.determinantKernel (p 0) x (y 0) = 0 :=
        Matrix.det_zero_of_column_eq hne (fun a => by dsimp; rw [hij])
      change InterlacingDiffusions.determinantKernel (p 0) x (y 0) * _ = 0
      rw [hd,zero_mul]
    · change InterlacingDiffusions.determinantKernel (p 0) x (y 0) *
        finiteKilledChainWeight (Fin.tail p) (y 0) (Fin.tail y) = 0
      rw [ih (Fin.tail p) (y 0) (Fin.tail y) ⟨j,hj⟩,mul_zero]

/-- The Vandermonde and the product convention agree exactly. -/
theorem private_vandermonde_eq {N : ℕ} (y : Fin N → ℝ) :
    InterlacingDiffusions.vandermonde y = ExactSolIPS.vandermonde y := by
  classical
  have hset (i : Fin N) : Finset.Ioi i = Finset.univ.filter (fun j : Fin N => i < j) := by
    ext j
    simp
  simp only [InterlacingDiffusions.vandermonde, Matrix.det_vandermonde,
    ExactSolIPS.vandermonde, hset]

/-- Previous-row conventions in the chain and the array agree. -/
theorem private_previousRow_eq {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → Fin N → ℝ) (i : Fin M) :
    finiteChronologicalPreviousRow x y i = initialRows x y i.castSucc := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ M =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [initialRows]
    · simp only [finiteChronologicalPreviousRow, Fin.val_succ, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, Nat.add_sub_cancel,
        initialRows, Fin.castSucc_succ, Fin.cons_succ]
      rfl

/-- The complete source Newton expression is a scalar multiple of the actual
finite determinant chain, for all rows, including collisions. -/
theorem newtonFactorizedArrayDensity_eq_privateChain {N M : ℕ}
    (C : Coefficients) (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ) :
    newtonFactorizedArrayDensity C p τ x y =
      (Real.exp (-((τ (M+1) : ℝ)-(τ 0 : ℝ)) * vandermondeEigenvalue C N) /
        ExactSolIPS.vandermonde x) *
      finiteKilledChainWeight (fun i : Fin (M+1) => p ((τ (i.val+1) : ℝ)-(τ i.val : ℝ))) x y := by
  rw [newtonFactorizedArrayDensity, det_newtonDividedDifferenceRows,
    det_backwardFlow_newtonTerminalPolynomial_real,
    finiteKilledChainWeight_eq_prod, finiteChronologicalTerminalRow_eq_last,
    private_vandermonde_eq]
  simp_rw [private_previousRow_eq]
  rw [Fin.prod_univ_succ]
  simp only [initialRows, Fin.cons_zero, Fin.castSucc_zero, Fin.val_zero, zero_add,
    Fin.val_succ, Fin.castSucc_succ, Fin.cons_succ, Nat.add_assoc]
  unfold scalarTransitionDeterminant InterlacingDiffusions.determinantKernel
  have hof (f : Fin N → Fin N → ℝ) : Matrix.of f = f := rfl
  simp only [hof]
  ring

/-- The actual §5 Newton density is symmetric under arbitrary independent
coordinate permutations of every observed row. No ordering is assumed here. -/
theorem newtonFactorizedArrayDensity_rowPerm {N M : ℕ}
    (C : Coefficients) (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ)
    (σ : Fin (M+1) → Equiv.Perm (Fin N)) :
    newtonFactorizedArrayDensity C p τ x (finiteRowCoordinatePerm σ y) =
      newtonFactorizedArrayDensity C p τ x y := by
  rw [newtonFactorizedArrayDensity_eq_privateChain, newtonFactorizedArrayDensity_eq_privateChain]
  have h := finiteKilledChainWeight_rowPerm
    (fun i : Fin (M+1) => p ((τ (i.val+1) : ℝ)-(τ i.val : ℝ))) x y (Equiv.refl _) σ
  simpa only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl, Int.cast_one,
    Units.val_one, one_mul] using congrArg (fun a : ℝ =>
      (Real.exp (-((τ (M+1) : ℝ)-(τ 0 : ℝ)) * vandermondeEigenvalue C N) /
        ExactSolIPS.vandermonde x) * a) h

/-- A collision at any observation time makes the precise source Newton
factorization vanish pointwise. -/
theorem newtonFactorizedArrayDensity_eq_zero_of_collision {N M : ℕ}
    (C : Coefficients) (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ)
    (hCollision : ∃ k, ¬ Function.Injective (y k)) :
    newtonFactorizedArrayDensity C p τ x y = 0 := by
  rw [newtonFactorizedArrayDensity_eq_privateChain,
    finiteKilledChainWeight_eq_zero_of_collision _ _ _ hCollision, mul_zero]

/-- The physical cutoff extends a density by zero beyond the scalar state
interval in each observed coordinate; it does not impose ordering. -/
def physicalArrayDensity {N M : ℕ} (I : Interval)
    (ρ : (Fin M → Fin N → ℝ) → ℝ) (y : Fin M → Fin N → ℝ) : ℝ := by
  classical
  exact if ∀ k i, y k i ∈ I.carrier then ρ y else 0

theorem physicalArrayDensity_rowPerm {N M : ℕ} (I : Interval)
    (ρ : (Fin M → Fin N → ℝ) → ℝ)
    (hρ : ∀ (σ : Fin M → Equiv.Perm (Fin N)) y, ρ (finiteRowCoordinatePerm σ y) = ρ y)
    (σ : Fin M → Equiv.Perm (Fin N)) (y : Fin M → Fin N → ℝ) :
    physicalArrayDensity I ρ (finiteRowCoordinatePerm σ y) = physicalArrayDensity I ρ y := by
  classical
  have hp : (∀ k i, (finiteRowCoordinatePerm σ y) k i ∈ I.carrier) ↔
      ∀ k i, y k i ∈ I.carrier := by
    constructor
    · intro h k i
      simpa only [finiteRowCoordinatePerm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply, Equiv.apply_symm_apply] using h k ((σ k).symm i)
    · intro h k i
      exact h k (σ k i)
  simp only [physicalArrayDensity, hp, hρ]

/-- The physically supported Newton density for the labelled full product. -/
def physicalNewtonArrayDensity {N M : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) :
    (Fin (M+1) → Fin N → ℝ) → ℝ :=
  physicalArrayDensity I (newtonFactorizedArrayDensity C p τ x)

@[simp]
theorem physicalNewtonArrayDensity_rowPerm {N M : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (σ : Fin (M+1) → Equiv.Perm (Fin N)) (y : Fin (M+1) → Fin N → ℝ) :
    physicalNewtonArrayDensity I C p τ x (finiteRowCoordinatePerm σ y) =
      physicalNewtonArrayDensity I C p τ x y :=
  physicalArrayDensity_rowPerm I _ (fun σ y => newtonFactorizedArrayDensity_rowPerm C p τ x y σ) σ y

@[simp]
theorem physicalNewtonArrayDensity_eq_zero_of_collision {N M : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ)
    (hCollision : ∃ k, ¬ Function.Injective (y k)) :
    physicalNewtonArrayDensity I C p τ x y = 0 := by
  classical
  simp [physicalNewtonArrayDensity, physicalArrayDensity,
    newtonFactorizedArrayDensity_eq_zero_of_collision C p τ x y hCollision]

/-- The physical cutoff is measurable and permutation invariant. -/
theorem measurableSet_physicalArray (I : Interval) (N M : ℕ) :
    MeasurableSet {y : Fin M → Fin N → ℝ | ∀ k i, y k i ∈ I.carrier} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun i =>
    I.measurableSet_carrier.preimage ((measurable_pi_apply i).comp (measurable_pi_apply k))))

theorem measurable_physicalArrayDensity {N M : ℕ} (I : Interval)
    {ρ : (Fin M → Fin N → ℝ) → ℝ} (hρ : Measurable ρ) :
    Measurable (physicalArrayDensity I ρ) := by
  classical
  exact hρ.ite (measurableSet_physicalArray I N M) measurable_const

/-- The actual source density is unchanged on the physical interval by the
measurable scalar representative already checked in the law bridge. -/
theorem physicalNewtonArrayDensity_eq_measurableDensity {N M : ℕ}
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) :
    physicalNewtonArrayDensity (M := M) I C p.density τ x =
      physicalNewtonArrayDensity I C p.measurableDensity τ x := by
  classical
  funext y
  by_cases hy : ∀ k i, y k i ∈ I.carrier
  · simp only [physicalNewtonArrayDensity, physicalArrayDensity, ite_eq_left hy]
    rw [newtonFactorizedArrayDensity_eq_privateChain, newtonFactorizedArrayDensity_eq_privateChain]
    congr 1
    rw [finiteKilledChainWeight_eq_prod, finiteKilledChainWeight_eq_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    simp only [private_previousRow_eq]
    unfold InterlacingDiffusions.determinantKernel
    congr 1
    funext i j
    have hprev : ∀ k i, initialRows x y k i ∈ I.carrier := by
      intro k i
      exact Fin.cases (hx i) (fun l => hy l i) k
    exact (p.measurableDensity_eq _ (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self k.val)))
      _ _ (hprev k.castSucc i) (hy k j)).symm
  · simp only [physicalNewtonArrayDensity, physicalArrayDensity, ite_eq_right hy]

/-- Joint measurability of the source Newton density with physical cutoff is
derived from the scalar smoothness, not added as an analytic premise. -/
theorem measurable_physicalNewtonArrayDensity {N M : ℕ}
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) :
    Measurable (physicalNewtonArrayDensity (M := M) I C p.density τ x) := by
  rw [physicalNewtonArrayDensity_eq_measurableDensity p τ hτ x hx]
  apply measurable_physicalArrayDensity
  have h : (newtonFactorizedArrayDensity C p.measurableDensity τ x) =
      (fun y => (Real.exp (-((τ (M+1) : ℝ)-(τ 0 : ℝ)) * vandermondeEigenvalue C N) /
        ExactSolIPS.vandermonde x) * finiteKilledChainWeight
          (fun i : Fin (M+1) => p.measurableDensity ((τ (i.val+1) : ℝ)-(τ i.val : ℝ))) x y) :=
    funext (fun y => newtonFactorizedArrayDensity_eq_privateChain C p.measurableDensity τ x y)
  rw [h]
  apply measurable_const.mul
  exact measurable_finiteKilledChainWeight _ x (fun i => p.measurable_measurableDensity _
    (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self i.val))))

/-- The real physically supported §5 array density is nonnegative on the
ordered reference once the one-step Doob positivity obligation is available. -/
theorem ae_nonnegative_physicalNewtonArrayDensity {N M : ℕ}
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (τ : ℕ → ℝ≥0) (x : Fin N → ℝ) (hx : ExactSolIPS.strictChamber I x)
    (hNonnegative : ∀ (k : ℕ) (z w : Fin N → ℝ),
      ExactSolIPS.strictChamber I z → ExactSolIPS.strictChamber I w →
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w) :
    0 ≤ᵐ[Measure.pi fun _ : Fin (M+1) => orderedRowMeasure I N]
      physicalNewtonArrayDensity I C p.density τ x := by
  classical
  filter_upwards [ae_observationArray_strictChamber I N (M+1)] with y hy
  have hphys : ∀ k i, y k i ∈ I.carrier := fun k => (hy k).1
  simp only [physicalNewtonArrayDensity, physicalArrayDensity, ite_eq_left hphys]
  rw [← chronologicalDoobDensity_eq_newtonFactorizedArrayDensity C p.density τ x y hx.2
    (fun k => (hy k).2)]
  apply Finset.prod_nonneg
  intro i _
  exact hNonnegative i.val _ _ (strictChamber_cons x y hx hy i.castSucc) (hy i)

/-- The exact labelled physical-grid density used in the marked-chain
argument, with one factor N! for every observed row. -/
def labelledNewtonArrayDensity {N M : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (y : Fin (M+1) → Fin N → ℝ) : ℝ :=
  physicalNewtonArrayDensity I C p τ x y / (N.factorial : ℝ)^(M+1)

/-- Actual source-aligned labelled array law from the process and its
strict-start density. Measurability, physical support, independent-row symmetry,
and collision vanishing are proved above. The sole additional real-density
input is nonnegativity of the one-step real Doob rows. -/
theorem ExactSolIPS.IsNoncolliding.hasLabelledNewtonObservationDensity
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : ExactSolIPS.strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (M : ℕ)
    (hNonnegative : ∀ (k : ℕ) (z w : Fin N → ℝ),
      ExactSolIPS.strictChamber I z → ExactSolIPS.strictChamber I w →
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w) :
    HasLabelledObservationDensity P (fun i : Fin (M+1) => τ (i.val+1))
      (labelledNewtonArrayDensity I C p.density τ x) := by
  have hLaw : Measure.map (fun ω => fun i : Fin (M+1) => P.path (τ (i.val+1)) ω) P.law =
      (Measure.pi fun _ : Fin (M+1) => orderedRowMeasure I N).withDensity
        (fun y => ENNReal.ofReal (physicalNewtonArrayDensity I C p.density τ x y)) := by
    rw [hP.observationArray_newtonDensity hx τ hτ hτ₀ M hNonnegative]
    apply withDensity_congr_ae
    filter_upwards [ae_observationArray_strictChamber I N (M+1)] with y hy
    have hphys : ∀ k i, y k i ∈ I.carrier := fun k => (hy k).1
    simp only [physicalNewtonArrayDensity, physicalArrayDensity, ite_eq_left hphys]
  apply hasLabelledObservationDensity_of_orderedLaw P _ _ hLaw
    (measurable_physicalNewtonArrayDensity p τ hτ x hx.1).aemeasurable
    (ae_nonnegative_physicalNewtonArrayDensity p τ x hx hNonnegative)
    (fun σ y => physicalNewtonArrayDensity_rowPerm I C p.density τ x σ y)
  intro y hy
  classical
  simp only [physicalNewtonArrayDensity, physicalArrayDensity, ite_eq_right hy]

@[simp]
theorem labelledNewtonArrayDensity_eq_zero_of_collision {N M : ℕ}
    (I : Interval) (C : Coefficients) (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (x : Fin N → ℝ) (y : Fin (M+1) → Fin N → ℝ)
    (hCollision : ∃ k, ¬ Function.Injective (y k)) :
    labelledNewtonArrayDensity I C p τ x y = 0 := by
  rw [labelledNewtonArrayDensity, physicalNewtonArrayDensity_eq_zero_of_collision I C p τ x y hCollision,
    zero_div]

#print axioms newtonFactorizedArrayDensity_rowPerm
#print axioms newtonFactorizedArrayDensity_eq_zero_of_collision
#print axioms measurable_physicalNewtonArrayDensity
#print axioms ExactSolIPS.IsNoncolliding.hasLabelledNewtonObservationDensity

/-- The physical strict chamber is open, including intervals with infinite
endpoints. This allows the selected smooth determinant version to inherit the
almost-everywhere sign proved by the actual killed-law producer. -/
theorem isOpen_physicalStrictChamber (I : Interval) (N : ℕ) :
    IsOpen {y : Fin N → ℝ | ExactSolIPS.strictChamber I y} := by
  have hPhys : IsOpen {y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => I.isOpen_carrier.preimage (continuous_apply i))
  have hOrd : IsOpen {y : Fin N → ℝ | StrictMono y} := by
    change IsOpen {y : Fin N → ℝ | ∀ i j, i < j → y i < y j}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_iInter_of_finite (fun _ : i < j =>
      isOpen_lt (f := fun y : Fin N → ℝ => y i) (g := fun y => y j)
        (continuous_apply i) (continuous_apply j))
  exact hPhys.inter hOrd

/-- The selected scalar determinant is continuous on the physical
strict terminal chamber at each positive time. -/
theorem continuousOn_scalarTransitionDeterminant {N : ℕ} {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) :
    ContinuousOn (scalarTransitionDeterminant p.density t x)
      {y | ExactSolIPS.strictChamber I y} := by
  classical
  have hEntry (i j : Fin N) : ContinuousOn (fun y : Fin N → ℝ => p.density t (x i) (y j))
      {y | ExactSolIPS.strictChamber I y} := by
    have hc : ContinuousOn (fun y : Fin N → ℝ => (x i, y j))
        {y | ExactSolIPS.strictChamber I y} :=
      (continuous_const.prodMk (continuous_apply j)).continuousOn
    exact (p.smooth t ht).continuousOn.comp hc (fun y hy => ⟨hx i,hy.1 j⟩)
  unfold scalarTransitionDeterminant
  simp only [Matrix.det_apply']
  exact continuousOn_finsetSum _ (fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ (fun i _ => hEntry (σ i) i)))

/-- An actual killed-law producer's a.e. determinant sign upgrades to the
precise smooth density version at every interior strict terminal row. -/
theorem scalarTransitionDeterminant_nonnegative_of_ae {N : ℕ} {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier)
    (hAE : 0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t x)
    (y : Fin N → ℝ) (hy : ExactSolIPS.strictChamber I y) :
    0 ≤ scalarTransitionDeterminant p.density t x y := by
  let S := {y : Fin N → ℝ | ExactSolIPS.strictChamber I y}
  have hRef : chamberLebesgue I N = (volume : Measure (Fin N → ℝ)).restrict S := by
    rw [volume_pi]
    rfl
  have hEq : (fun y => min (scalarTransitionDeterminant p.density t x y) 0) =ᵐ[volume.restrict S]
      (fun _ => (0:ℝ)) := by
    rw [← hRef]
    filter_upwards [hAE] with z hz
    exact min_eq_right hz
  have hCont : ContinuousOn (fun y => min (scalarTransitionDeterminant p.density t x y) 0) S :=
    continuous_min.comp_continuousOn
      ((continuousOn_scalarTransitionDeterminant p t ht x hx).prodMk continuousOn_const)
  have hPoint := Measure.eqOn_of_ae_eq hEq hCont continuousOn_const (by
    rw [(isOpen_physicalStrictChamber I N).interior_eq]
    exact subset_closure)
  exact min_eq_right_iff.mp (hPoint hy)

/-- The current killed-law producer's a.e. sign suffices for positivity of the
real strict-start Doob density; no pointwise sign premise is needed. -/
theorem doobDensity_nonnegative_of_ae_determinant {N : ℕ} {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x y : Fin N → ℝ)
    (hx : ExactSolIPS.strictChamber I x) (hy : ExactSolIPS.strictChamber I y)
    (hAE : 0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t x) :
    0 ≤ doobDensity C p.density t x y := by
  unfold doobDensity
  exact mul_nonneg (div_nonneg
    (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hy.2).le)
    (vandermonde_pos_of_strictMono hx.2).le)
    (scalarTransitionDeterminant_nonnegative_of_ae p t ht x hx.1 hAE y hy)

/-- The actual labelled source density bridge with precisely the a.e.
determinant-sign output already supplied by the killed-law producer. -/
theorem ExactSolIPS.IsNoncolliding.hasLabelledNewtonObservationDensity_of_ae_determinant
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : ExactSolIPS.strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (M : ℕ)
    (hDet : ∀ (k : ℕ) (z : Fin N → ℝ), ExactSolIPS.strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z) :
    HasLabelledObservationDensity P (fun i : Fin (M+1) => τ (i.val+1))
      (labelledNewtonArrayDensity I C p.density τ x) := by
  apply hP.hasLabelledNewtonObservationDensity hx τ hτ hτ₀ M
  intro k z w hz hw
  exact doobDensity_nonnegative_of_ae_determinant p _
    (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self k))) z w hz hw (hDet k z hz)

#print axioms ExactSolIPS.IsNoncolliding.hasLabelledNewtonObservationDensity_of_ae_determinant

/-- The normalized physical source density is measurable. -/
theorem measurable_labelledNewtonArrayDensity {N M : ℕ} {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) :
    Measurable (labelledNewtonArrayDensity (M := M) I C p.density τ x) :=
  (measurable_physicalNewtonArrayDensity p τ hτ x hx).div_const _

@[simp]
theorem labelledNewtonArrayDensity_rowPerm {N M : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (σ : Fin (M+1) → Equiv.Perm (Fin N)) (y : Fin (M+1) → Fin N → ℝ) :
    labelledNewtonArrayDensity I C p τ x (finiteRowCoordinatePerm σ y) =
      labelledNewtonArrayDensity I C p τ x y := by
  rw [labelledNewtonArrayDensity, labelledNewtonArrayDensity,
    physicalNewtonArrayDensity_rowPerm]

/-- The actual labelled source density has unit mass and is integrable on the
full product Lebesgue space, not merely on the ordered chamber. -/
theorem ExactSolIPS.IsNoncolliding.integrable_integral_labelledNewtonArrayDensity
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N}
    (hP : IsNoncolliding Q x P) (hx : ExactSolIPS.strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (M : ℕ)
    (hDet : ∀ (k : ℕ) (z : Fin N → ℝ), ExactSolIPS.strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z) :
    Integrable (labelledNewtonArrayDensity (M := M) I C p.density τ x) ∧
      (∫ y, labelledNewtonArrayDensity (M := M) I C p.density τ x y) = 1 := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hLaw := hP.hasLabelledNewtonObservationDensity_of_ae_determinant hx τ hτ hτ₀ M hDet
  have hn := hLaw (fun _ => (1:ℂ)) measurable_const ⟨1,fun _ => by simp⟩ (fun _ _ => rfl)
  have hnC : (∫ y, (labelledNewtonArrayDensity (M := M) I C p.density τ x y : ℂ)) = 1 := by
    simpa using hn.symm
  have hnR : (∫ y, labelledNewtonArrayDensity (M := M) I C p.density τ x y) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, hnC, Complex.ofReal_one]
  refine ⟨?_,hnR⟩
  by_contra hNot
  rw [integral_undef hNot] at hnR
  exact zero_ne_one hnR

#print axioms ExactSolIPS.IsNoncolliding.integrable_integral_labelledNewtonArrayDensity
