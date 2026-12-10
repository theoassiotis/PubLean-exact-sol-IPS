module

public import ExactSolIPS.NewtonConfluenceReal
public import ExactSolIPS.ConfluentNewton
public import ExactSolIPS.DoobTilt
public import ExactSolIPS.EntranceFeller
public import ExactSolIPS.ScalarDerivativeDomination
public import ExactSolIPS.ScalarDerivativeWeights
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ContDiff ENNReal Topology

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Spatial smoothness makes the strict-chamber Karlin–McGregor sign pointwise. -/
theorem scalarKM_nonnegative_of_ae {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : strictChamber I x)
    (hKM : 0 ≤ᵐ[chamberLebesgue I n] scalarTransitionDeterminant p.density t x)
    {y : Fin n → ℝ} (hy : strictChamber I y) :
    0 ≤ scalarTransitionDeterminant p.density t x y := by
  let U := {v : Fin n → ℝ | strictChamber I v}
  let D := scalarTransitionDeterminant p.density t x
  have hc (i j : Fin n) : ContinuousOn (fun v : Fin n → ℝ => p.density t (x i) (v j)) U := by
    have hm : MapsTo (fun v : Fin n → ℝ => (x i,v j)) U (I.carrier ×ˢ I.carrier) :=
      fun v hv => ⟨hx.1 i,hv.1 j⟩
    exact (p.smooth t ht).continuousOn.comp (continuous_const.prodMk (continuous_apply j)).continuousOn
      hm
  have hD : ContinuousOn D U :=
    (continuous_id.matrix_det).comp_continuousOn (continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hc i))
  have hae : (fun v => max 0 (D v)) =ᵐ[(volume : Measure (Fin n → ℝ)).restrict U] D := by
    filter_upwards [hKM] with v hv using max_eq_right hv
  exact (le_max_left 0 (D y)).trans (le_of_eq (Measure.eqOn_open_of_ae_eq hae
    (isOpen_strictChamber I n) (continuousOn_const.sup hD) hD hy))

/-- For arbitrary physical target coordinates, the terminal Vandermonde supplies
exactly the sign acquired by sorting the transition determinant's columns. -/
theorem scalarKM_vandermonde_mul_nonnegative {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : strictChamber I x)
    (hKM : 0 ≤ᵐ[chamberLebesgue I n] scalarTransitionDeterminant p.density t x)
    (y : Fin n → ℝ) (hy : ∀ j, y j ∈ I.carrier) :
    0 ≤ vandermonde y * scalarTransitionDeterminant p.density t x y := by
  let f := fun i : Fin n => fun u : ℝ => u^i.val
  let g := fun i : Fin n => p.density t (x i)
  have hV (v : Fin n → ℝ) : (Matrix.of (fun i j => f i (v j))).det = vandermonde v := by
    change (Matrix.vandermonde v).transpose.det = _
    rw [Matrix.det_transpose,Matrix.det_vandermonde]
    unfold vandermonde
    congr 1
    ext i
    congr 1
    ext j
    simp
  have he (v : Fin n → ℝ) : andreiefIntegrand f g v =
      vandermonde v * scalarTransitionDeterminant p.density t x v := by
    rw [andreiefIntegrand,hV]
    rfl
  rw [← he]
  by_cases h : Function.Injective y
  · let σ := Tuple.sort y
    let v := fun j => y (σ j)
    have hstrict : StrictMono v := (Tuple.monotone_sort y).strictMono_of_injective (h.comp σ.injective)
    rw [← andreiefIntegrand_permute f g σ y,he]
    exact mul_nonneg (vandermonde_pos_of_strictMono hstrict).le
      (scalarKM_nonnegative_of_ae p ht hx hKM ⟨fun j => hy (σ j),hstrict⟩)
  · rw [andreiefIntegrand_eq_zero_of_not_injective f g y h]

                                                                        
                                      
theorem vandermonde_lastCases {n : ℕ} (w : Fin n → ℝ) (y : ℝ) :
    vandermonde (Fin.lastCases y w) = vandermonde w * ∏ i, (y - w i) := by
  unfold vandermonde
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  have hl (j : Fin (n+1)) : ¬Fin.last n < j := not_lt_of_ge j.le_last
  simp only [hl, ↓reduceIte,Finset.prod_const_one,mul_one]
  simp_rw [Fin.prod_univ_castSucc (fun j : Fin (n+1) => if (Fin.castSucc _ < j) then _ else (1 : ℝ))]
  simp [Fin.castSucc_lt_last,Finset.prod_mul_distrib]

/-- The sign input of the confluent Fatou estimate for a nonnegative multiplier
times the monic reference polynomial; the free coordinate can cross any anchor. -/
theorem scalarKM_referencePolynomial_sign {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (n+1) → ℝ} (hx : strictChamber I x)
    (hKM : 0 ≤ᵐ[chamberLebesgue I (n+1)] scalarTransitionDeterminant p.density t x)
    (w : Fin n → ℝ) (hw : strictChamber I w) (y : ℝ) (hy : y ∈ I.carrier)
    {e : ℝ} (he : 0 ≤ e) :
    0 ≤ (e * ∏ i, (y - w i)) *
      (Matrix.of (fun i (j : Fin (n+1)) => p.density t (x i) (Fin.lastCases y w j))).det := by
  let D := scalarTransitionDeterminant p.density t x (Fin.lastCases y w)
  have h := scalarKM_vandermonde_mul_nonnegative p ht hx hKM (Fin.lastCases y w) (fun j => Fin.lastCases (by simpa only [Fin.lastCases_last] using hy) (fun k => by simpa only [Fin.lastCases_castSucc] using hw.1 k) j)
  rw [vandermonde_lastCases,mul_assoc] at h
  change 0 ≤ (e * ∏ i, (y - w i)) * D
  rw [mul_assoc]
  exact mul_nonneg he (nonneg_of_mul_nonneg_right h (vandermonde_pos_of_strictMono hw.2))


/-- The ordinary evaluation determinant divided by the initial Vandermonde
converges to the determinant of the derivatives divided by their factorials. -/
theorem tendsto_normalized_eval_det_of_coincident
    {A : Type*} {n : ℕ}
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) S)
    (l : Filter A) (z : A → Fin n → ℝ) (c : ℝ) (hc : c ∈ S)
    (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 c))
    (hStrict : ∀ᶠ a in l, StrictMono (z a))
    (hNodes : ∀ᶠ a in l, ∀ i, z a i ∈ S) :
    Tendsto (fun a => (Matrix.of (fun i j => f j (z a i))).det / vandermonde (z a)) l
      (𝓝 (Matrix.of (fun i j : Fin n => iteratedDeriv i.val (f j) c / i.val.factorial)).det) := by
  let M (a : A) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f j (z a i)
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    iteratedDeriv i.val (f j) c / i.val.factorial
  have hEntry (i j : Fin n) : Tendsto (fun a => newtonDividedDifferenceRows (z a) (M a) i j)
      l (𝓝 (L i j)) := by
    simp only [newtonDividedDifferenceRows_apply, M, Matrix.of_apply, L]
    change Tendsto (fun a => newtonPrefixEvaluation (z a) i (f j)) l _
    simp only [newtonPrefixEvaluation_eq_finiteNodeDividedDifference]
    exact tendsto_finiteNodeDividedDifference_of_coincident hOpen hConvex (f j) (hf j)
      (Finset.Iic i) (Fin.card_Iic i) l z c hc (fun k _ => hz k) hStrict
      (hNodes.mono (fun _ ha k _ => ha k))
  have hT : Tendsto (fun a => newtonDividedDifferenceRows (z a) (M a)) l (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hEntry i)
  have hD := (continuous_id.matrix_det.tendsto L).comp hT
  simpa only [Function.comp_def, id_eq, det_newtonDividedDifferenceRows, M, L] using hD

/-- Fatou's estimate for a pointwise limit of integrable nonnegative rows whose
signed integrals have a known finite limit. It also keeps the integral bound. -/
theorem integrable_and_integral_le_of_nonneg_ae_of_tendsto
    {μ : Measure ℝ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hInt : ∀ m, Integrable (g m) μ)
    (hPos : ∀ᶠ m in atTop, 0 ≤ᵐ[μ] g m)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hMoment : Tendsto (fun m => ∫ x, g m x ∂μ) atTop (𝓝 M)) :
    Integrable f μ ∧ ∫ x, ‖f x‖ ∂μ ≤ M := by
  have hReal : 0 ≤ M := ge_of_tendsto hMoment (hPos.mono fun m hm => integral_nonneg_of_ae hm)
  have hEq : (fun m => ∫⁻ x, ‖g m x‖ₑ ∂μ) =ᶠ[atTop] (fun m => ENNReal.ofReal (∫ x, g m x ∂μ)) := by
    filter_upwards [hPos] with m hm
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hInt m)]
    congr 1
    exact integral_congr_ae (hm.mono fun x hx => Real.norm_of_nonneg hx)
  have hLimits : liminf (fun m => ∫⁻ x, ‖g m x‖ₑ ∂μ) atTop = ENNReal.ofReal M := by
    rw [Filter.liminf_congr hEq]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMoment).liminf_eq
  have hf : Integrable f μ := integrable_of_tendsto hLim
    (fun m => (hInt m).aestronglyMeasurable) (by simp [hLimits])
  refine ⟨hf, ?_⟩
  have hb := lintegral_enorm_le_liminf_of_tendsto hLim (fun m => (hInt m).aemeasurable.enorm)
  rw [hLimits, ← ofReal_integral_norm_eq_lintegral_enorm hf] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hReal).mp hb

private theorem integral_det_updateCol {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (v : α → Fin n → ℝ) (hv : ∀ i, Integrable (fun z => v z i) μ) :
    Integrable (fun z => (A.updateCol j (v z)).det) μ ∧
      (∫ z, (A.updateCol j (v z)).det ∂μ) = (A.updateCol j (fun i => ∫ z, v z i ∂μ)).det := by
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    (IsLinearMap.mk' _ (Matrix.cramerMap_is_linear A j)).toContinuousLinearMap
  have hv' : Integrable v μ := Integrable.of_eval hv
  have hV : (∫ z, v z ∂μ) = fun i => ∫ z, v z i ∂μ := funext (eval_integral hv)
  exact ⟨ℓ.integrable_comp hv', (ℓ.integral_comp_comm hv').trans (congrArg ℓ hV)⟩

private theorem contDiffOn_lastCases {S : Set ℝ} {n : ℕ} (M : ℝ → ℝ) (u : Fin n → ℝ → ℝ)
    (hM : ContDiffOn ℝ ∞ M S) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) S) (j : Fin (n+1)) :
    ContDiffOn ℝ ∞ (Fin.lastCases (motive := fun _ => ℝ → ℝ) M u j) S := by
  rcases eq_or_ne j (Fin.last n) with rfl | hj
  · simpa only [Fin.lastCases_last] using hM
  · obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    simpa only [Fin.lastCases_castSucc] using hu k

set_option maxHeartbeats 800000 in
/-- Fatou bounds the weighted last-column confluent minor by the determinant
with the last column replaced by the derivatives of its scalar moment.
The sign premise is the one supplied by Karlin–McGregor after terminal sorting. -/
theorem integrable_weighted_confluent_minor_of_sign
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, w j ∈ I.carrier)
    (q M : ℝ → ℝ) (hSmooth : ContDiffOn ℝ ∞ M I.carrier)
    (hMoment : ∀ u ∈ I.carrier,
      IntegrableOn (fun y => q y * p.density t u y) I.carrier volume ∧
        ∫ y in I.carrier, q y * p.density t u y = M u)
    (v : ℕ → Fin (n+1) → ℝ) {x : ℝ} (hx : x ∈ I.carrier)
    (hv : ∀ j, Tendsto (fun m => v m j) atTop (𝓝 x))
    (hStrict : ∀ m, StrictMono (v m)) (hNodes : ∀ m j, v m j ∈ I.carrier)
    (hSign : ∀ m, ∀ y ∈ I.carrier, 0 ≤ q y * (Matrix.of fun i (j : Fin (n+1)) =>
      p.density t (v m i) (Fin.lastCases y w j)).det) :
    let D (y : ℝ) := (Matrix.of fun (i j : Fin (n+1)) =>
      iteratedDeriv i.val (fun u => p.density t u (Fin.lastCases y w j)) x / i.val.factorial).det
    let B := (Matrix.of fun (i j : Fin (n+1)) =>
      iteratedDeriv i.val (Fin.lastCases (motive := fun _ => ℝ → ℝ)
        M (fun k u => p.density t u (w k)) j) x / i.val.factorial).det
    IntegrableOn (fun y => q y * D y) I.carrier volume ∧
      ∫ y in I.carrier, ‖q y * D y‖ ≤ B := by
  dsimp only
  let μ := (volume : Measure ℝ).restrict I.carrier
  let A (m : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    p.density t (v m i) (Fin.lastCases 0 w j)
  let U (m : ℕ) (y : ℝ) : Fin (n+1) → ℝ := fun i => q y * p.density t (v m i) y
  let G (m : ℕ) (y : ℝ) := q y *
    (Matrix.of fun i (j : Fin (n+1)) => p.density t (v m i) (Fin.lastCases y w j)).det /
      vandermonde (v m)
  have hF (m : ℕ) (i j : Fin (n+1)) (u : ℝ) :
      (A m).updateCol (Fin.last n) (fun i => p.density t (v m i) u) i j =
        p.density t (v m i) (Fin.lastCases u w j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [A]
    · simp [A, Fin.castSucc_ne_last]
  have hGI (m : ℕ) : Integrable (G m) μ ∧ (∫ y, G m y ∂μ) =
      (Matrix.of fun i (j : Fin (n+1)) =>
        Fin.lastCases M (fun k u => p.density t u (w k)) j (v m i)).det / vandermonde (v m) := by
    have hEq (y : ℝ) : G m y =
        ((A m).updateCol (Fin.last n) (U m y)).det / vandermonde (v m) := by
      have hMatrix : (A m).updateCol (Fin.last n) (fun i => p.density t (v m i) y) =
          Matrix.of (fun i (j : Fin (n+1)) => p.density t (v m i) (Fin.lastCases y w j)) := by
        ext i j
        exact hF m i j y
      unfold G
      rw [← hMatrix, ← Matrix.det_updateCol_smul]
      rfl
    have hMass : (A m).updateCol (Fin.last n) (fun i => ∫ y, U m y i ∂μ) =
        (Matrix.of fun i (j : Fin (n+1)) =>
          Fin.lastCases M (fun k u => p.density t u (w k)) j (v m i)) := by
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [A,U,μ] using (hMoment (v m i) (hNodes m i)).2
      · simp [A, Fin.castSucc_ne_last]
    have hPair := integral_det_updateCol (A m) (Fin.last n) (U m)
      (fun i => (hMoment (v m i) (hNodes m i)).1)
    rw [show G m = fun y => ((A m).updateCol (Fin.last n) (U m y)).det /
      vandermonde (v m) from funext hEq]
    refine ⟨hPair.1.div_const _, ?_⟩
    rw [integral_div, hPair.2, hMass]
  have hSlice (y : ℝ) (hy : y ∈ I.carrier) : ContDiffOn ℝ ∞ (fun u => p.density t u y) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hu => ⟨hu,hy⟩)
  apply integrable_and_integral_le_of_nonneg_ae_of_tendsto (g := G) (fun m => (hGI m).1)
  · apply Eventually.of_forall
    intro m
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    exact div_nonneg (hSign m y hy) (vandermonde_pos_of_strictMono (hStrict m)).le
  · filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    have hInterior : ∀ j : Fin (n+1), Fin.lastCases y w j ∈ I.carrier := by
      intro j
      refine Fin.lastCases (motive := fun j => Fin.lastCases y w j ∈ I.carrier) ?_ (fun k => ?_) j
      · simpa using hy
      · simpa using hw k
    have H := tendsto_normalized_eval_det_of_coincident I.isOpen_carrier I.convex_carrier
      (fun j u => p.density t u (Fin.lastCases y w j))
      (fun j => hSlice _ (hInterior j)) atTop v x hx hv
      (Eventually.of_forall hStrict) (Eventually.of_forall hNodes)
    simpa only [G, mul_div_assoc] using (tendsto_const_nhds (x := q y)).mul H
  · simp_rw [(fun m => (hGI m).2)]
    let columns : Fin (n+1) → ℝ → ℝ :=
      Fin.lastCases (motive := fun _ => ℝ → ℝ) M (fun k u => p.density t u (w k))
    have hSmoothColumn (j : Fin (n+1)) : ContDiffOn ℝ ∞ (columns j) I.carrier :=
      contDiffOn_lastCases M (fun (k : Fin n) (u : ℝ) => p.density t u (w k))
        hSmooth (fun k => hSlice (w k) (hw k)) j
    change Tendsto (fun m => (Matrix.of (fun i j => columns j (v m i))).det /
      vandermonde (v m)) atTop
      (𝓝 (Matrix.of (fun i j => iteratedDeriv i.val (columns j) x / i.val.factorial)).det)
    exact tendsto_normalized_eval_det_of_coincident I.isOpen_carrier I.convex_carrier
      columns hSmoothColumn atTop v x hx hv (Eventually.of_forall hStrict) (Eventually.of_forall hNodes)

/-- The cofactors of the last column are independent of its entries. -/
def lastColumnCofactor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) : ℝ :=
  (-1) ^ (i.val + n) * (A.submatrix i.succAbove Fin.castSucc).det

theorem det_update_lastColumn {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (v : Fin (n+1) → ℝ) :
    (A.updateCol (Fin.last n) v).det =
      ∑ i : Fin (n+1), lastColumnCofactor A i * v i := by
  classical
  rw [Matrix.det_succ_column _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro i _
  have hSub : (A.updateCol (Fin.last n) v).submatrix i.succAbove (Fin.last n).succAbove =
      A.submatrix i.succAbove Fin.castSucc := by
    ext j k
    simp [Fin.castSucc_ne_last, Matrix.submatrix_apply]
  simp only [Matrix.updateCol_self, Fin.val_last, hSub, lastColumnCofactor]
  ring

theorem lastColumnCofactor_last {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    lastColumnCofactor A (Fin.last n) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  simp only [lastColumnCofactor, Fin.val_last, Fin.succAbove_last, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- A nonzero last cofactor lets one solve for the last row's weighted jet
with the already integrable lower orders and the weighted determinant. -/
theorem integrable_lastColumn_entry_of_cofactor {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (g : α → Fin (n+1) → ℝ)
    (hPivot : lastColumnCofactor A (Fin.last n) ≠ 0)
    (hLower : ∀ i : Fin n, Integrable (fun y => g y i.castSucc) μ)
    (hDet : Integrable (fun y => (A.updateCol (Fin.last n) (g y)).det) μ) :
    Integrable (fun y => g y (Fin.last n)) μ ∧
      ∫ y, ‖g y (Fin.last n)‖ ∂μ ≤
        ((∫ y, ‖(A.updateCol (Fin.last n) (g y)).det‖ ∂μ) +
          ∑ i : Fin n, ‖lastColumnCofactor A i.castSucc‖ * ∫ y, ‖g y i.castSucc‖ ∂μ) /
          ‖lastColumnCofactor A (Fin.last n)‖ := by
  classical
  let c := lastColumnCofactor A (Fin.last n)
  let F (y : α) := (A.updateCol (Fin.last n) (g y)).det
  let L (y : α) := ∑ i : Fin n, lastColumnCofactor A i.castSucc * g y i.castSucc
  let H (i : Fin n) (y : α) := ‖lastColumnCofactor A i.castSucc‖ * ‖g y i.castSucc‖
  have hRep (y : α) : c * g y (Fin.last n) = F y - L y := by
    simp only [F, L, c, det_update_lastColumn, Fin.sum_univ_castSucc, add_sub_cancel_left]
  have hL : Integrable L μ := integrable_finsetSum _ fun i _ =>
    (hLower i).const_mul _
  have hLast : Integrable (fun y => g y (Fin.last n)) μ := by
    have he : (fun y => (F y - L y) / c) = fun y => g y (Fin.last n) := by
      funext y
      rw [← hRep, mul_div_cancel_left₀ _ hPivot]
    rw [← he]
    exact (hDet.sub hL).div_const c
  refine ⟨hLast,(le_div_iff₀ (norm_pos_iff.mpr hPivot)).mpr ?_⟩
  have hH (i : Fin n) : Integrable (H i) μ := (hLower i).norm.const_mul _
  have hSum : Integrable (fun y => ∑ i : Fin n, H i y) μ :=
    integrable_finsetSum _ fun i _ => hH i
  calc
    (∫ y, ‖g y (Fin.last n)‖ ∂μ) * ‖c‖ = ∫ y, ‖c * g y (Fin.last n)‖ ∂μ := by
      simp_rw [norm_mul, integral_const_mul, mul_comm ‖c‖]
    _ ≤ ∫ y, ‖F y‖ + ∑ i : Fin n, H i y ∂μ := by
      apply integral_mono ((hLast.const_mul c).norm) (hDet.norm.add hSum)
      intro y
      change ‖c * g y (Fin.last n)‖ ≤ ‖F y‖ + ∑ i : Fin n, H i y
      rw [hRep]
      apply (norm_sub_le _ _).trans
      apply add_le_add_right
      exact (norm_sum_le _ _).trans_eq (by simp only [H, norm_mul])
    _ = _ := by
      rw [integral_add hDet.norm hSum, integral_finsetSum _ (fun i _ => hH i)]
      simp only [H, integral_const_mul]

private theorem exists_ordered_coalescing_sequence {I : Interval} {x : ℝ} (hx : x ∈ I.carrier)
    (n : ℕ) : ∃ v : ℕ → Fin (n+1) → ℝ,
      (∀ j, Tendsto (fun m => v m j) atTop (𝓝 x)) ∧
      (∀ m, StrictMono (v m)) ∧ (∀ m j, v m j ∈ I.carrier) := by
  obtain ⟨a,ha⟩ := Filter.exists_seq_tendsto (𝓝[>] (0 : ℝ))
  let u := splitNewtonNodes (fun _ : Fin (n+1) => x) ∘ a
  have huv : Tendsto u atTop (𝓝 (fun _ => x)) := (tendsto_splitNewtonNodes _).comp ha
  have hStrict : ∀ᶠ m in atTop, StrictMono (u m) := by
    filter_upwards [ha self_mem_nhdsWithin] with m hm
    exact strictMono_splitNewtonNodes _ monotone_const _ hm
  have hInterior : ∀ᶠ m in atTop, ∀ j, u m j ∈ I.carrier := by
    have hOpen : IsOpen {z : Fin (n+1) → ℝ | ∀ j, z j ∈ I.carrier} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => I.isOpen_carrier.preimage (continuous_apply j)
    exact huv (hOpen.mem_nhds (fun _ => hx))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hStrict.and hInterior)
  refine ⟨fun m => u (m + k), fun j => ((continuous_apply j).tendsto _ |>.comp huv).comp
    (tendsto_add_atTop_nat k), fun m => (hk _ (Nat.le_add_left k m)).1,
    fun m => (hk _ (Nat.le_add_left k m)).2⟩

/-- Positive-time polynomial agreement makes the moving column a real
polynomial in the start. This is equation (33) applied to a real test. -/
theorem ScalarTransitions.realPolynomialDensityMoment {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (h : PolynomialDensityAgreement I C p)
    (q : Polynomial ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (realPolynomialFlow C t q) ∧
      ∀ u ∈ I.carrier, IntegrableOn (fun y => q.eval y * p.density t u y) I.carrier volume ∧
        ∫ y in I.carrier, q.eval y * p.density t u y = realPolynomialFlow C t q u := by
  let f := q.map (algebraMap ℝ ℂ)
  refine ⟨?_,fun u hu => ?_⟩
  · unfold realPolynomialFlow
    let g := polynomialFlow C (t : ℂ) f
    change ContDiff ℝ ∞ (fun x : ℝ => (g.eval (x : ℂ)).re)
    have he (x : ℝ) : (g.eval (x : ℂ)).re =
        ∑ j ∈ Finset.range (g.natDegree + 1), (g.coeff j).re * x ^ j := by
      rw [Polynomial.eval_eq_sum_range, Complex.re_sum]
      simp [← Complex.ofReal_pow, Complex.mul_re]
    simp_rw [he]
    fun_prop
  have hm := h f t ht u hu
  have he (y : ℝ) : f.eval (y : ℂ) = ((q.eval y : ℝ) : ℂ) := by
    change (q.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) y) = (algebraMap ℝ ℂ) (q.eval y)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hI := hm.1.re
  change IntegrableOn
    (fun y : ℝ => ((p.density t u y : ℂ) * f.eval (y : ℂ)).re) I.carrier volume at hI
  have hEq (y : ℝ) : ((p.density t u y : ℂ) * f.eval (y : ℂ)).re = q.eval y * p.density t u y := by
    rw [he, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  simp_rw [hEq] at hI
  refine ⟨hI, ?_⟩
  change _ = ((polynomialFlow C (t : ℂ) f).eval (u : ℂ)).re
  rw [hm.2]
  exact (integral_congr_ae (Eventually.of_forall fun y => (hEq y).symm)).trans (integral_re hm.1)

/-- The actual polynomial moment and Karlin–McGregor sign supply the two
inputs to the Fatou bound at any interior start. -/
theorem integrable_weighted_confluent_minor_of_km
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (h : PolynomialDensityAgreement I C p) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hKM : ∀ u : Fin (n+1) → ℝ, strictChamber I u →
      0 ≤ᵐ[chamberLebesgue I (n+1)] scalarTransitionDeterminant p.density t u)
    (w : Fin n → ℝ) (hw : strictChamber I w) (r : Polynomial ℝ)
    (hr : ∀ z ∈ I.carrier, 0 ≤ r.eval z) {x : ℝ} (hx : x ∈ I.carrier) :
    let q := r * ∏ j, (X - Polynomial.C (w j))
    let D (y : ℝ) := (Matrix.of fun (i j : Fin (n+1)) =>
      iteratedDeriv i.val (fun u => p.density t u (Fin.lastCases y w j)) x / i.val.factorial).det
    let B := (Matrix.of fun (i j : Fin (n+1)) =>
      iteratedDeriv i.val (Fin.lastCases (realPolynomialFlow C t q)
        (fun k u => p.density t u (w k)) j) x / i.val.factorial).det
    IntegrableOn (fun y => q.eval y * D y) I.carrier volume ∧
      ∫ y in I.carrier, ‖q.eval y * D y‖ ≤ B := by
  dsimp only
  let q := r * ∏ j, (X - Polynomial.C (w j))
  have hMom := p.realPolynomialDensityMoment h q ht
  obtain ⟨v,hv,hStrict,hNodes⟩ := exists_ordered_coalescing_sequence hx n
  apply integrable_weighted_confluent_minor_of_sign p ht w hw.1 q.eval
    (realPolynomialFlow C t q) hMom.1.contDiffOn hMom.2 v hx hv hStrict hNodes
  intro m y hy
  have hx' : strictChamber I (v m) := ⟨hNodes m,hStrict m⟩
  simpa [q, Polynomial.eval_prod] using
    scalarKM_referencePolynomial_sign p ht hx' (hKM (v m) hx') w hw y hy (hr y hy)

/-- The `i`th Newton jet at a common starting point. -/
def scalarStartJet (p : ScalarDensity) (t : ℝ) (i : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv i (fun u => p t u y) x / i.factorial

/-- The cofactor in the weighted derivative estimate, with its `i!` factors. -/
def scalarReferenceJetDeterminant {n : ℕ} (p : ScalarDensity) (t x : ℝ) (w : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin n => scalarStartJet p t i.val x (w j))).det

theorem continuousOn_scalarReferenceJetDeterminant
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, w j ∈ I.carrier) :
    ContinuousOn (fun x => scalarReferenceJetDeterminant p.density t x w) I.carrier := by
  apply continuous_id.matrix_det.comp_continuousOn
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have h := (continuousOn_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) i.val).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hw j⟩)
  exact h.div_const _

set_option maxHeartbeats 1100000 in
/-- The induction step for start-derivative integrability on a compact chart
whose reference cofactor is nonzero. The test includes the monic reference
polynomial. The remaining polynomial factor can be any nonnegative test. -/
theorem compact_startJet_bound_with_referenceWeight
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (h : PolynomialDensityAgreement I C p) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hKM : ∀ u : Fin (n+1) → ℝ, strictChamber I u →
      0 ≤ᵐ[chamberLebesgue I (n+1)] scalarTransitionDeterminant p.density t u)
    (w : Fin n → ℝ) (hw : strictChamber I w) (r : Polynomial ℝ)
    (hr : ∀ z ∈ I.carrier, 0 ≤ r.eval z) {J : Set ℝ} (hJ : IsCompact J)
    (hSub : J ⊆ I.carrier) (hPivot : ∀ x ∈ J, scalarReferenceJetDeterminant p.density t x w ≠ 0)
    (hLower : let q := r * ∏ j, (X - Polynomial.C (w j))
      ∀ i : Fin n, ∃ B : ℝ, ∀ x ∈ J,
        IntegrableOn (fun y => q.eval y * scalarStartJet p.density t i.val x y) I.carrier volume ∧
          ∫ y in I.carrier, ‖q.eval y * scalarStartJet p.density t i.val x y‖ ≤ B) :
    let q := r * ∏ j, (X - Polynomial.C (w j))
    ∃ B : ℝ, ∀ x ∈ J,
      IntegrableOn (fun y => q.eval y * scalarStartJet p.density t n x y) I.carrier volume ∧
        ∫ y in I.carrier, ‖q.eval y * scalarStartJet p.density t n x y‖ ≤ B := by
  classical
  let q := r * ∏ j, (X - Polynomial.C (w j))
  let A (x : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    Fin.lastCases 0 (fun k => scalarStartJet p.density t i.val x (w k)) j
  let V (x y : ℝ) : Fin (n+1) → ℝ := fun i => q.eval y * scalarStartJet p.density t i.val x y
  let F (j : Fin (n+1)) : ℝ → ℝ :=
    Fin.lastCases (realPolynomialFlow C t q) (fun k u => p.density t u (w k)) j
  let M (x : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    iteratedDeriv i.val (F j) x / i.val.factorial
  change ∃ B : ℝ, ∀ x ∈ J, IntegrableOn (fun y => V x y (Fin.last n)) I.carrier volume ∧
    ∫ y in I.carrier, ‖V x y (Fin.last n)‖ ≤ B
  dsimp only at hLower
  choose lower hLow using hLower
  have hJet (i : ℕ) (j : Fin n) :
      ContinuousOn (fun x => scalarStartJet p.density t i x (w j)) I.carrier :=
    ((continuousOn_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) i).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hw.1 j⟩)).div_const _
  have hM : ContinuousOn (fun x => (M x).det) I.carrier := by
    apply continuous_id.matrix_det.comp_continuousOn
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    change ContinuousOn (fun x => iteratedDeriv i.val (F j) x / i.val.factorial) I.carrier
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [F, Fin.lastCases_last]
      exact
        (((p.realPolynomialDensityMoment h q ht).1.continuous_iteratedDeriv i.val (by simp)).div_const
          (i.val.factorial : ℝ)).continuousOn
    · obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simpa only [F, Fin.lastCases_castSucc, scalarStartJet] using hJet i.val k
  have hCof (i : Fin (n+1)) : ContinuousOn (fun x => lastColumnCofactor (A x) i) I.carrier := by
    refine continuousOn_const.mul (continuous_id.matrix_det.comp_continuousOn ?_)
    refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => ?_
    simpa only [A, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc]
      using hJet (i.succAbove j).val k
  have hPivot' (x : ℝ) (hx : x ∈ J) : lastColumnCofactor (A x) (Fin.last n) ≠ 0 := by
    rw [lastColumnCofactor_last]
    have he : (A x).submatrix Fin.castSucc Fin.castSucc =
        Matrix.of (fun i j : Fin n => scalarStartJet p.density t i.val x (w j)) := by
      ext i j
      simp [A]
    rw [he]
    exact hPivot x hx
  let K (x : ℝ) := ((M x).det + ∑ i : Fin n,
    ‖lastColumnCofactor (A x) i.castSucc‖ * lower i) / ‖lastColumnCofactor (A x) (Fin.last n)‖
  have hK : ContinuousOn K J := by
    refine ((hM.mono hSub).add (continuousOn_finsetSum _ fun i _ =>
      ((hCof i.castSucc).norm.mono hSub).mul continuousOn_const)).div
      ((hCof (Fin.last n)).norm.mono hSub) (fun x hx => norm_ne_zero_iff.mpr (hPivot' x hx))
  obtain ⟨bound,hBound⟩ := (hJ.image_of_continuousOn hK).bddAbove
  refine ⟨bound, fun x hx => ?_⟩
  have hDet (y : ℝ) : ((A x).updateCol (Fin.last n) (V x y)).det = q.eval y *
      (Matrix.of (fun i j : Fin (n+1) => scalarStartJet p.density t i.val x (Fin.lastCases y w j))).det := by
    have he : (A x).updateCol (Fin.last n) (fun i => scalarStartJet p.density t i.val x y) =
        Matrix.of (fun i j : Fin (n+1) => scalarStartJet p.density t i.val x (Fin.lastCases y w j)) := by
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · simp [A,Fin.castSucc_ne_last]
    rw [← he, ← Matrix.det_updateCol_smul]
    rfl
  have hAnch := integrable_weighted_confluent_minor_of_km p h ht hKM w hw r hr (hSub hx)
  have hI : IntegrableOn (fun y => ((A x).updateCol (Fin.last n) (V x y)).det) I.carrier volume := by
    simp_rw [hDet]
    exact hAnch.1
  obtain ⟨hFinal,hLe⟩ := integrable_lastColumn_entry_of_cofactor (A x) (V x) (hPivot' x hx)
    (fun i => (hLow i x hx).1) hI
  refine ⟨hFinal,hLe.trans (le_trans ?_ (hBound (mem_image_of_mem K hx)))⟩
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hLow i x hx).2 (norm_nonneg _))
  simpa only [hDet, scalarStartJet, M, F, q] using hAnch.2

private theorem continuousAt_scalarReferenceJetDeterminant_terminal
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ I.carrier) {n : ℕ}
    (w : Fin n → ℝ) (hw : strictChamber I w) :
    ContinuousAt (scalarReferenceJetDeterminant p.density t x) w := by
  let S := {z : Fin n → ℝ | strictChamber I z}
  have hc : ContinuousOn (scalarReferenceJetDeterminant p.density t x) S := by
    apply continuous_id.matrix_det.comp_continuousOn
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hMaps : MapsTo (fun z : Fin n → ℝ => (x,z j)) S (I.carrier ×ˢ I.carrier) :=
      fun z hz => ⟨hx,hz.1 j⟩
    have h := (continuousOn_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) i.val).comp
      (continuous_const.prodMk (continuous_apply j)).continuousOn hMaps
    exact h.div_const _
  exact hc.continuousAt ((isOpen_strictChamber I n).mem_nhds hw)

set_option maxHeartbeats 1600000 in
/-- Karlin–McGregor and existence of a positive common-start cofactor at each
rank give all compact-uniform polynomial moments of the starting derivatives.
The induction uses two disjoint reference tuples and the scalar polynomial flow. -/
theorem scalarStartDerivativeLocalL1_of_km_of_reference
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (h : PolynomialDensityAgreement I C p)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ {n : ℕ} (z : Fin n → ℝ), strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I n] scalarTransitionDeterminant p.density t z)
    (hRefs : ∀ (t : ℝ), 0 < t → ∀ x ∈ I.carrier, ∀ n : ℕ, 0 < n →
      ∃ w : Fin n → ℝ, strictChamber I w ∧ 0 < scalarReferenceJetDeterminant p.density t x w) :
    ScalarStartDerivativeLocalL1 p := by
  classical
  intro f t ht n a b hab hSub
  let G (m : ℕ) (f : Polynomial ℂ) (x y : ℝ) :=
    (scalarStartJet p.density t m x y : ℂ) * f.eval (y : ℂ)
  have hAll (m : ℕ) : ∀ (f : Polynomial ℂ) {J : Set ℝ}, IsCompact J → J ⊆ I.carrier →
      ∃ B : ℝ, ∀ x ∈ J, IntegrableOn (G m f x) I.carrier volume ∧
        ∫ y in I.carrier, ‖G m f x y‖ ≤ B := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro f J hJ hSub
      have hLocal (x : J) : ∃ (U : Set ℝ) (B : ℝ), IsOpen U ∧ x.val ∈ U ∧
          ∀ z ∈ U, IntegrableOn (G m f z) I.carrier volume ∧
            ∫ y in I.carrier, ‖G m f z y‖ ≤ B := by
        have hx := hSub x.property
        have hW : ∃ w : Fin m → ℝ, strictChamber I w ∧
            0 < scalarReferenceJetDeterminant p.density t x.val w := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · refine ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,?_⟩
            simp [scalarReferenceJetDeterminant]
          · exact hRefs t ht x.val hx m hm
        obtain ⟨w,hw,hwp⟩ := hW
        obtain ⟨v,hv,hvp,hDisj⟩ := exists_disjoint_positive_reference hw
          (continuousAt_scalarReferenceJetDeterminant_terminal p ht hx w hw) hwp
        let S := {u ∈ I.carrier | 0 < scalarReferenceJetDeterminant p.density t u w ∧
          0 < scalarReferenceJetDeterminant p.density t u v}
        have hOpen : IsOpen S := by
          rw [isOpen_iff_mem_nhds]
          intro z hz
          have hzI := I.isOpen_carrier.mem_nhds hz.1
          have hCW := (continuousOn_scalarReferenceJetDeterminant p ht w hw.1).continuousAt hzI
          have hCV := (continuousOn_scalarReferenceJetDeterminant p ht v hv.1).continuousAt hzI
          filter_upwards [hzI,hCW.tendsto (lt_mem_nhds hz.2.1),
            hCV.tendsto (lt_mem_nhds hz.2.2)] with u hu huw huv
          exact ⟨hu,huw,huv⟩
        obtain ⟨K,hK,hxK,hKS⟩ := exists_compact_subset hOpen (show x.val ∈ S from ⟨hx,hwp,hvp⟩)
        have hKSub : K ⊆ I.carrier := fun _ hz => (hKS hz).1
        have hOne (s : Fin m → ℝ) (hs : strictChamber I s)
            (hsPivot : ∀ z ∈ K, scalarReferenceJetDeterminant p.density t z s ≠ 0)
            (d : ℕ) : ∃ B : ℝ, ∀ z ∈ K,
              IntegrableOn (fun y => ((1+y^2)^d * ∏ i, (y-s i)) *
                scalarStartJet p.density t m z y) I.carrier volume ∧
              ∫ y in I.carrier, ‖((1+y^2)^d * ∏ i, (y-s i)) *
                scalarStartJet p.density t m z y‖ ≤ B := by
          let r : Polynomial ℝ := (1 + X ^ 2) ^ d
          let q := r * ∏ j, (X - Polynomial.C (s j))
          have hNonneg (y : ℝ) (_hy : y ∈ I.carrier) : 0 ≤ r.eval y := by
            simpa [r] using pow_nonneg (show 0 ≤ 1 + y ^ 2 by positivity) d
          have hLower (i : Fin m) : ∃ B : ℝ, ∀ z ∈ K,
              IntegrableOn (fun y => q.eval y * scalarStartJet p.density t i.val z y) I.carrier volume ∧
              ∫ y in I.carrier, ‖q.eval y * scalarStartJet p.density t i.val z y‖ ≤ B := by
            obtain ⟨B,hB⟩ := ih i.val i.isLt (q.map (algebraMap ℝ ℂ)) hK hKSub
            refine ⟨B,fun z hz => ?_⟩
            have he (y : ℝ) : G i.val (q.map (algebraMap ℝ ℂ)) z y =
                ((q.eval y * scalarStartJet p.density t i.val z y : ℝ) : ℂ) := by
              change (scalarStartJet p.density t i.val z y : ℂ) *
                (q.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) y) = _
              rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
                Complex.ofReal_mul, mul_comm]
              rfl
            obtain ⟨hI,hNorm⟩ := hB z hz
            change IntegrableOn (fun y => G i.val (q.map (algebraMap ℝ ℂ)) z y) I.carrier volume at hI
            simp_rw [he] at hI
            simp_rw [he, Complex.norm_real] at hNorm
            have hre := hI.re
            change IntegrableOn (fun y => ((q.eval y * scalarStartJet p.density t i.val z y : ℝ) : ℂ).re)
              I.carrier volume at hre
            exact ⟨by simpa only [Complex.ofReal_re] using hre,hNorm⟩
          have hr := compact_startJet_bound_with_referenceWeight p h ht (hKM t ht)
            s hs r hNonneg hK hKSub hsPivot hLower
          simpa [r, Polynomial.eval_prod] using hr
        obtain ⟨B,hB⟩ := compact_row_bounds_of_disjoint_even_anchors
          (g := scalarStartJet p.density t m) w v hDisj
          (hOne w hw (fun z hz => (hKS hz).2.1.ne'))
          (hOne v hv (fun z hz => (hKS hz).2.2.ne')) f
        exact ⟨interior K,B,isOpen_interior,hxK,fun z hz => hB z (interior_subset hz)⟩
      choose U B hOpen hIn hBound using hLocal
      obtain ⟨s,hs⟩ := hJ.elim_finite_subcover U hOpen (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hIn ⟨x,hx⟩⟩)
      refine ⟨∑ j ∈ s, |B j|, fun x hx => ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hjs,hxj⟩ := mem_iUnion.mp hj
      exact ⟨(hBound j x hxj).1,(hBound j x hxj).2.trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun k _ => abs_nonneg (B k)) hjs))⟩
  obtain ⟨B,hB⟩ := hAll n f isCompact_Icc hSub
  refine ⟨(n.factorial : ℝ) * B, fun x hx => ?_⟩
  have hEq : polynomialWeightedDensityDerivative p f t n x =
      (fun y => (n.factorial : ℂ) * G n f x y) := by
    funext y
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp only [scalarStartJet, G, polynomialWeightedDensityDerivative, Complex.ofReal_div,
      Complex.ofReal_natCast, ← mul_assoc]
    have hn' : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [mul_div_cancel₀ _ hn']
  rw [hEq]
  refine ⟨(hB x hx).1.const_mul _,?_⟩
  simp_rw [norm_mul, Complex.norm_natCast, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx).2 (Nat.cast_nonneg _)

end
end ExactSolIPS
