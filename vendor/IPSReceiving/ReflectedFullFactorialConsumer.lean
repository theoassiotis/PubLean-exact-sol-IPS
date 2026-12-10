import GrowingMarkedPairingConsumer
import GrowingArraySymmetryConsumer
import ExactSolIPS.ReflectedFactorialCutoff
import ExactSolIPS.ReflectedArraySorting
import ExactSolIPS.ReflectedGapAssembly

open ExactSolIPS Filter MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The full-domain signed factorial density follows from the checked marked
fibre calculation and the two unordered-to-ordered array assertions. -/
theorem hasReflectedFactorialSlices_of_orderedSymmetrization
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val+1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val+1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (hFull : Integrable (windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)))
    (hSym : ∀ (k : ℕ) (level : Fin k → Fin N) (g : (Fin k → ℝ) → ℝ),
      Measurable g → (∀ z, ‖g z‖ ≤ 1) →
      (reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) *
        (∫ A, (∑ e : GrowingCompatibleSlots level, g (A ∘ e.val)) *
          windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev) A) =
        ∫ A, reflectedArrayDensity p x t A *
          (∑ e : GrowingCompatibleSlots level, g (A ∘ e.val)) ∂reflectedArrayReference I N) :
    HasReflectedFactorialSlices I (reflectedArrayReference I N) (reflectedArrayDensity p x t)
      (reflectedBiorthogonalKernel p x t) := by
  classical
  intro k level g hg hB
  let S : Set (Fin k → ℝ) := Set.univ.pi fun _ => I.carrier
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => volume.restrict I.carrier
  let f (i : Fin N) := reflectedTerminalByDegree p x t i.rev
  let R := windowArrayDensity I f
  let Z := reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)
  let F := growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level R
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => I.measurableSet_carrier)
  have hν : ν = volume.restrict S := by
    change Measure.pi (fun _ : Fin k => volume.restrict I.carrier) = volume.restrict S
    rw [volume_pi, Measure.restrict_pi_pi]
  have hAe : ∀ᵐ z ∂ν, Z * F z = fredholmMinor (reflectedBiorthogonalKernel p x t) k
      (fun i => (level i,z i)) := by
    rw [hν]
    filter_upwards [ae_restrict_mem (μ := volume) hS,
      ae_restrict_of_ae (ae_growingFibreIntegrableAt R hFull)] with z hz hF
    have hzI := Set.mem_univ_pi.mp hz
    change Z * F z = (Matrix.of fun a b =>
      reflectedBiorthogonalKernel p x t (level a,z a) (level b,z b)).det
    cases hUpper : I.upper using EReal.rec with
    | bot =>
      have hb := (hx ⟨0,hN⟩).2
      rw [hUpper] at hb
      exact (not_lt_bot hb).elim
    | top => exact reflected_growingFibre_eq_minor_top hUpper p hDensity hExchange x hx t ht level z hzI hF
    | coe B => exact reflected_growingFibre_eq_minor_at_upper hUpper p hDensity hExchange x hx t ht level z hzI hF
  have hI := (integrable_growingMarkedFibreSum_mul (fun a : ReflectedArraySite N => a.1)
    level R hFull g hg 1 hB).const_mul Z
  have hEq : (fun z => Z * (g z • F z)) =ᵐ[ν] fun z =>
      g z * fredholmMinor (reflectedBiorthogonalKernel p x t) k (fun i => (level i,z i)) := by
    filter_upwards [hAe] with z hz
    rw [← hz, smul_eq_mul]
    ring
  refine ⟨(hν ▸ hI.restrict).congr hEq, ?_⟩
  change (∫ z, (fun z => g z * fredholmMinor (reflectedBiorthogonalKernel p x t) k
    (fun i => (level i,z i))) z ∂ν) = _
  rw [← integral_congr_ae hEq, hν, integral_const_mul]
  have hFoff : ∀ z ∉ S, g z • F z = 0 := fun z hz => by
    change g z • growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level R z = 0
    rw [growingWindowFibre_eq_zero_of_notMem I f level z hz, smul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hFoff]
  have hReadout := integral_growingMarkedFibreSum_mul (fun a : ReflectedArraySite N => a.1)
    level R hFull g hg 1 hB
  rw [hReadout]
  have hSlots (A : ReflectedArray N) :
      (∑ e : Fin k ↪ ReflectedArraySite N, if growingMarkCompatible
          (fun a : ReflectedArraySite N => a.1) level e then g (A ∘ e) else 0) =
        ∑ e : GrowingCompatibleSlots level, g (A ∘ e.val) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  simp_rw [smul_eq_mul, hSlots]
  convert hSym k level g hg hB using 2
  funext A
  apply congrArg (reflectedArrayDensity p x t A * ·)
  apply Finset.sum_congr
  · ext e
    simp
  · intro e _
    rfl

#print axioms hasReflectedFactorialSlices_of_orderedSymmetrization

private theorem compatibleSlotTest_permute {N k : ℕ} (level : Fin k → Fin N)
    (g : (Fin k → ℝ) → ℝ) (σ : ReflectedRowPermutations N) (A : ReflectedArray N) :
    (∑ e : GrowingCompatibleSlots level, g (reflectedArrayPermute σ A ∘ e.val)) =
      ∑ e : GrowingCompatibleSlots level, g (A ∘ e.val) := by
  classical
  let π : Equiv.Perm (ReflectedArraySite N) := Equiv.sigmaCongrRight σ
  let E : GrowingCompatibleSlots level ≃ GrowingCompatibleSlots level :=
    { toFun := fun e => ⟨e.val.trans π.toEmbedding, fun i => e.property i⟩
      invFun := fun e => ⟨e.val.trans π.symm.toEmbedding, fun i => e.property i⟩
      left_inv := by
        intro e
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        exact π.symm_apply_apply _
      right_inv := by
        intro e
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        exact π.apply_symm_apply _ }
  apply Fintype.sum_equiv E
  intro e
  rfl

private theorem rowFactorials_eq_prod_range {N : ℕ} :
    (∏ i : Fin N, ((i.val+1).factorial : ℝ)) =
      ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ) := by
  rw [Finset.prod_range_succ', Nat.factorial_zero, Nat.cast_one, mul_one]
  exact Fin.prod_univ_eq_prod_range (fun i => ((i+1).factorial : ℝ)) N

/-- The sorting and physical-slot transports reduce Proposition 4.9 to
the pointwise chamber identity and symmetry of the growing density. -/
theorem hasReflectedFactorialSlices_of_chamberEquality
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val+1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val+1)) (p i))
    (hBounds : ReflectedStartDerivativeBounds p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (hPerm : ∀ σ A, windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)
      (reflectedArrayPermute σ A) =
        windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev) A)
    (hOrd : ∀ A ∈ reflectedArrayStrictRows N,
      windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev) A =
        reflectedArrayDeterminantDensity I (reflectedArrayTerminalFunctions p x t) A) :
    HasReflectedFactorialSlices I (reflectedArrayReference I N) (reflectedArrayDensity p x t)
      (reflectedBiorthogonalKernel p x t) := by
  classical
  let R := windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)
  let D := reflectedArrayDeterminantDensity I (reflectedArrayTerminalFunctions p x t)
  let ρ := reflectedArrayDensity p x t
  let S := reflectedArrayStrictRows N
  let T : Set (ReflectedArray N) := Set.univ.pi fun _ => I.carrier
  let μ := reflectedArrayReference I N
  have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => I.measurableSet_carrier)
  have hμ : μ = volume.restrict T := by
    change Measure.pi (fun _ : ReflectedArraySite N => volume.restrict I.carrier) = volume.restrict T
    rw [volume_pi, Measure.restrict_pi_pi]
  have hRzero : ∀ A ∉ T, R A = 0 := fun A hA => Set.indicator_of_notMem hA _
  have hD : Integrable D μ := by
    apply integrable_reflectedArrayDeterminantDensity_of_moments I
    intro i
    have hNpos : 1 ≤ N := by have := i.isLt; omega
    have heq : reflectedArrayTerminalFunctions p x t i =
        levelStartDerivative p N (N - (i.val + 1)) t (x i) := by
      funext y
      exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
    rw [heq]
    exact (hBounds N (N - (i.val+1)) hNpos le_rfl t ht (x i) (hx i)).1
  have hDR : D =ᵐ[μ.restrict S] R := by
    filter_upwards [ae_restrict_mem (measurable_reflectedArrayStrictRows N)] with A hA
    exact (hOrd A hA).symm
  have hRI := (integrable_integral_reflectedArray_symmetric_of_ordered I R hPerm (hD.restrict.congr hDR)).1
  have hRfull : Integrable R := by
    change Integrable R μ at hRI
    rw [hμ] at hRI
    have hInd : T.indicator R = R := by
      funext A
      by_cases hA : A ∈ T
      · exact Set.indicator_of_mem hA _
      · rw [Set.indicator_of_notMem hA,hRzero A hA]
    rw [← hInd]
    exact (integrable_indicator_iff hT).mpr hRI
  apply hasReflectedFactorialSlices_of_orderedSymmetrization hN p hDensity hExchange x hx t ht hRfull
  intro k level g hg hB
  let Q (A : ReflectedArray N) := ∑ e : GrowingCompatibleSlots level, g (A ∘ e.val)
  have hTest : Integrable (fun A => Q A * D A) μ := by
    unfold Q
    simp_rw [Finset.sum_mul, mul_comm (g _)]
    apply integrable_finsetSum
    intro e _
    exact hD.mul_bdd (hg.comp (Measurable.of_eval fun i =>
      measurable_pi_apply (e.val i))).aestronglyMeasurable (ae_of_all _ fun A => hB _)
  have hTestOrd : IntegrableOn (fun A => Q A * R A) S μ := by
    apply hTest.restrict.congr
    filter_upwards [hDR] with A hA
    rw [hA]
  have hInt := (integrable_integral_reflectedArray_symmetric_of_ordered I (fun A => Q A * R A)
    (fun σ A => by
      have he : R (reflectedArrayPermute σ A) = R A := hPerm σ A
      rw [he]
      exact congrArg (· * R A) (compatibleSlotTest_permute level g σ A))
    hTestOrd).2
  have hOrdInt : (∫ A in S, Q A * R A ∂μ) = ∫ A, Q A * D A ∂μ := by
    have hAS : ∀ᵐ A ∂μ, D A ≠ 0 → A ∈ S := by
      filter_upwards [reflectedArray_ae_injective I N, reflectedArrayDensity_supported p x t]
        with A hA hs hd
      have hρne : ρ A ≠ 0 := mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)) hd
      intro r
      apply (hs hρne r).strictMono_of_injective
      intro i j he
      simpa only [Sigma.mk.injEq, true_and, heq_eq_eq] using (hA he)
    rw [integral_congr_ae (hDR.mono fun A hA => congrArg (Q A * ·) hA.symm), ← integral_indicator
      (measurable_reflectedArrayStrictRows N)]
    apply integral_congr_ae
    filter_upwards [hAS] with A hA
    by_cases hD0 : D A = 0
    · simp [Set.indicator_apply,hD0]
    · rw [Set.indicator_of_mem (hA hD0)]
  have hRT : (∫ A, Q A * R A) = ∫ A, Q A * R A ∂μ := by
    rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun A hA => by rw [hRzero A hA,mul_zero]
  rw [hRT, hInt, hOrdInt, rowFactorials_eq_prod_range]
  have hn : (∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hn, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun A => by
    change reflectedArrayPrefactor C N t * (Q A * D A) =
      (reflectedArrayPrefactor C N t * D A) * Q A
    ring

#print axioms hasReflectedFactorialSlices_of_chamberEquality

/-- Proposition 4.9 for the actual full-domain signed reflected array.
The checked weighted scalar identities determine the Gram and the kernel. -/
theorem reflectedArray_hasFactorialSlices
    {I : Interval} {C : Coefficients} {N : ℕ} (hN : 0 < N) (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val+1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val+1)) (p i))
    (hBounds : ReflectedStartDerivativeBounds p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) :
    HasReflectedFactorialSlices I (reflectedArrayReference I N) (reflectedArrayDensity p x t)
      (reflectedBiorthogonalKernel p x t) := by
  apply hasReflectedFactorialSlices_of_chamberEquality hN p hDensity hExchange hBounds x hx t ht
  · exact windowArrayDensity_reflectedArrayPermute I _
  · intro A hA
    have heq : (fun i => reflectedTerminalByDegree p x t i.rev) =
        reflectedArrayTerminalFunctions p x t := by
      funext i
      have hi : N - i.rev.val = i.val+1 := by rw [Fin.val_rev]; have := i.isLt; omega
      change reflectedPsi58 p x t N (N-i.rev.val) = reflectedPsi58 p x t N (i.val+1)
      rw [hi]
    rw [heq, windowArrayDensity_eq_reflectedArrayDeterminantDensity_of_ordered I _ A
      (fun r => (hA r).monotone)]

/-- Exact Fredholm-series cutoffs on either actual physical edge. -/
theorem reflectedArray_hasCutoffFactorialIdentities
    {I : Interval} {C : Coefficients} {N M : ℕ} (hN : 0 < N) (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val+1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val+1)) (p i))
    (hBounds : ReflectedStartDerivativeBounds p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (d : Direction) (n : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    HasReflectedCutoffFactorialIdentities I d n z (reflectedArrayReference I N)
      (reflectedArrayDensity p x t) (reflectedBiorthogonalKernel p x t) :=
  (reflectedArray_hasFactorialSlices hN p hDensity hExchange hBounds x hx t ht).cutoffFactorialIdentities
    (integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx t ht) d n z

#print axioms reflectedArray_hasFactorialSlices
#print axioms reflectedArray_hasCutoffFactorialIdentities

/-- The full upward and downward Fredholm formulas, from the same signed
array. Every remaining premise concerns the actual reflected transition
law or the scalar density, rather than the array or its correlations. -/
theorem reflectedFredholm_of_transition_and_scalarInputs
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    (hN : 0 < N) (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val+1)) (p i))
    (hExchange : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C.atLevel N (i.val+1)) (p i))
    (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ReflectedLeftIntegralLocalDomination p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (P : Process Ω N) (t : NNReal) (ht : 0 < t)
    (d : Direction) (hLaw : HasReflectedDeterminantLaw d p x P t)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    HasFredholmValue I (cutoffKernel d n z (reflectedKernel p x t)) (eventProbability d P t n z) := by
  have hf := reflectedArray_hasCutoffFactorialIdentities hN p hDensity (fun i _ => hExchange i)
    hBounds x hx t (by exact_mod_cast ht) d n z
  cases d with
  | up =>
      exact hasFredholmValue_reflectedUp_of_cutoffCorrelations
        p hAdjacent hBounds hLocal x hx P t ht hLaw n z hf
  | down =>
      exact hasFredholmValue_reflectedDown_of_cutoffCorrelations
        p hAdjacent hBounds hLocal hExchange x hx P t ht hLaw n z hf

#print axioms reflectedFredholm_of_transition_and_scalarInputs
