module

public import InterlacingDiffusions.Analysis.BlockAbsoluteEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeTerminalTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeBackwardDeterminantActual

/-! An elapsed-time-uniform polynomial bound on the signed action of both
actual edge determinants against smooth local product tests. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB ℱ hBa hind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "G" => (fun side (i : Fin (n+1)) => edgeScalarEntryBySide side I (p i))

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1300000 in
/-- A single explicit-degree envelope controls the determinant action
uniformly for elapsed times in `(0,T]` and arbitrary interior starts.
The terminal coordinate tests are supported in the interiors of their
compact boxes. -/
theorem exists_actualEdgeDeterminant_productTest_bound
    (side : Bool) (T : ℝ≥0) (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j)) :
    ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t.toNNReal ≤ T → ∀ x : Fin (n+1) → ℝ, (∀ i, x i ∈ I) →
      ‖∫ y in univ.pi (fun j => Icc (l j) (u j)),
          (∏ j, f j (y j)) * edgeDeterminant (G side) t x y‖ ≤
        C * ∏ i, edgeEvenMomentTest n (x i) := by
  classical
  let m (i j : Fin (n+1)) : ℤ := (i.val : ℤ) - j.val
  choose H hH hCol using fun i j : Fin (n+1) => exists_actualEdgeScalar_column_bound
    (families i) (regular i) hNull hanchor hscale a₂ a₁ a₀ (b₁ i) (b₀ i) ha (hb i)
    side (m i j) T (hlu j) (hbox j) (hf j) (hsupp j)
  let R₀ := ∑ i : Fin (n+1), ∑ j : Fin (n+1), 2 * H i j
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) (hH i j)
  have hR (i j : Fin (n+1)) : 2*H i j ≤ R₀ := by
    apply (Finset.single_le_sum (fun j _ => mul_nonneg (by norm_num) (hH i j)) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun c _ => mul_nonneg (by norm_num) (hH k c))
      (Finset.mem_univ i)
  refine ⟨determinantEnvelope (n+1) R₀,determinantEnvelope_nonneg hR₀,?_⟩
  intro t ht hT x hx
  let K (i j : Fin (n+1)) (z : ℝ) := G side i (m i j) t (x i) z
  let Bx (i j : Fin (n+1)) := ∫ z in Icc (l j) (u j), f j z * K i j z
  let w (i : Fin (n+1)) := edgeEvenMomentTest n (x i)
  have hw (i : Fin (n+1)) : 1 ≤ w i := by
    unfold w edgeEvenMomentTest
    linarith only [(even_two_mul (n+1)).pow_nonneg (x i)]
  have hwp (i : Fin (n+1)) : 0 < w i := zero_lt_one.trans_le (hw i)
  obtain ⟨J,_⟩ := exists_actualEdgeRank_backward_parametricJets d families dual regular hNull
    hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side
  have hInt (i j : Fin (n+1)) : IntegrableOn (fun z => f j z * K i j z)
      (Icc (l j) (u j)) volume := by
    let e (z : Icc (l j) (u j)) : (ℝ × ℝ) × I :=
      ((t,x i),⟨z.val,hbox j z.prop⟩)
    have he : Continuous e :=
      continuous_const.prodMk (continuous_subtype_val.subtype_mk (fun z => hbox j z.prop))
    have hmap : MapsTo e univ ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I)) :=
      fun z _ => ⟨⟨ht,hx i⟩,mem_univ _⟩
    have hKont : ContinuousOn (K i j) (Icc (l j) (u j)) :=
      continuousOn_iff_continuous_restrict.mpr
        (continuousOn_univ.mp ((J i j).continuous_value.comp he.continuousOn hmap))
    exact (((hf j).continuous.continuousOn).mul hKont).integrableOn_compact isCompact_Icc
  rw [volume_pi,Measure.restrict_pi_pi]
  change ‖∫ y, (∏ j, f j (y j)) * (Matrix.of fun i j => K i j (y j)).det
    ∂Measure.pi (fun j => volume.restrict (Icc (l j) (u j)))‖ ≤ _
  rw [integral_productTest_det_columns_pi _ f K hInt]
  let N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => Bx i j / w i
  have he (i j : Fin (n+1)) : ‖Bx i j‖ ≤ R₀ * w i := by
    apply (hCol i j t (x i) ht hT (hx i)).trans
    have hm : (m i j - 1).toNat ≤ n := by
      have hi := i.isLt
      have hj := j.isLt
      dsimp only [m]
      omega
    have hpow := abs_pow_le_edgeEvenMomentTest n (2*((m i j-1).toNat+1)) (by omega) (x i)
    rw [← abs_pow,abs_of_nonneg ((even_two_mul ((m i j-1).toNat+1)).pow_nonneg (x i))] at hpow
    have hLyap : edgeEvenMomentTest (m i j-1).toNat (x i) ≤ 2*w i := by
      dsimp only [edgeEvenMomentTest,w] at hw hpow ⊢
      linarith only [hpow,hw i]
    calc
      _ ≤ H i j * (2*w i) := mul_le_mul_of_nonneg_left hLyap (hH i j)
      _ = (2*H i j)*w i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR i j) (hwp i).le
  have hM (i j : Fin (n+1)) : |N i j| ≤ R₀ := by
    change |Bx i j / w i| ≤ R₀
    rw [abs_div,abs_of_pos (hwp i),div_le_iff₀ (hwp i)]
    exact he i j
  have hDet := abs_det_le_determinantEnvelope N hR₀ hM
  have hRepr : (Matrix.of Bx).det = (∏ i, w i) * N.det := by
    rw [← Matrix.det_mul_column w N]
    congr 1
    ext i j
    change Bx i j = w i * (Bx i j / w i)
    field_simp [(hwp i).ne']
  change ‖(Matrix.of Bx).det‖ ≤ _
  rw [hRepr,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (Finset.prod_nonneg fun i _ => (hwp i).le),mul_comm (determinantEnvelope (n+1) R₀)]
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using hDet)
    (Finset.prod_nonneg fun i _ => (hwp i).le)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
