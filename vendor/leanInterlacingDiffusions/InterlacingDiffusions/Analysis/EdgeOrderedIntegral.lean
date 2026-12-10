module

public import InterlacingDiffusions.Analysis.BrownianBlockBoundary
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral
public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Ordered terminal integrations for the edge determinants in §4 of
arXiv:1607.07182v3. When integrating from the last coordinate to the first,
each intermediate lower endpoint gives two equal adjacent columns. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Interval Topology

namespace InterlacingDiffusions

private def orderedBox (m : ℕ) (a z : ℝ) : Set (Fin m → ℝ) :=
  {y | Monotone y ∧ y ∈ Set.pi univ (fun _ => Icc a z)}

private theorem measurableSet_orderedBox (m : ℕ) (a z : ℝ) :
    MeasurableSet (orderedBox m a z) := by
  have hm : MeasurableSet {y : Fin m → ℝ | Monotone y} := by
    simp only [Monotone, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact hm.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

private def orderedLower {m : ℕ} (a : ℝ) (y : Fin m → ℝ) : ℝ :=
  if h : 0 < m then y ⟨m - 1, by omega⟩ else a

private theorem orderedLower_mem {m : ℕ} {a z : ℝ} (haz : a ≤ z)
    {y : Fin m → ℝ} (hy : y ∈ orderedBox m a z) : orderedLower a y ∈ Icc a z := by
  unfold orderedLower
  split
  · exact hy.2 _ (mem_univ _)
  · exact ⟨le_rfl, haz⟩

private theorem snoc_mem_orderedBox {m : ℕ} {a z u : ℝ} {y : Fin m → ℝ} :
    Fin.snoc y u ∈ orderedBox (m + 1) a z ↔
      y ∈ orderedBox m a z ∧ u ∈ Icc (orderedLower a y) z := by
  have hmono : Monotone (Fin.snoc y u : Fin (m + 1) → ℝ) ↔
      Monotone y ∧ ∀ j : Fin m, y j ≤ u := by
    constructor
    · intro h
      refine ⟨fun i j hij => ?_, fun j => ?_⟩
      · simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_le_castSucc_iff.mpr hij)
      · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h (Fin.le_last j.castSucc)
    · rintro ⟨hmon, hu⟩ i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact le_rfl
        | cast j => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hu j
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
        | cast i =>
          simpa only [Fin.snoc_castSucc] using hmon (Fin.castSucc_le_castSucc_iff.mp hij)
  have hbox : (Fin.snoc y u : Fin (m + 1) → ℝ) ∈ Set.pi univ (fun _ => Icc a z) ↔
      y ∈ Set.pi univ (fun _ => Icc a z) ∧ u ∈ Icc a z := by
    simp only [mem_univ_pi]
    constructor
    · intro h
      exact ⟨fun j => by simpa only [Fin.snoc_castSucc] using h j.castSucc,
        by simpa only [Fin.snoc_last] using h (Fin.last m)⟩
    · rintro ⟨hy, hu⟩ i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hu
      | cast i => simpa only [Fin.snoc_castSucc] using hy i
  change (Monotone (Fin.snoc y u) ∧ _) ↔ _
  rw [hmono, hbox]
  constructor
  · rintro ⟨⟨hm, hu⟩, hy, hau, huz⟩
    exact ⟨⟨hm, hy⟩, by unfold orderedLower; split; exact hu _; exact hau, huz⟩
  · rintro ⟨⟨hm, hy⟩, hlu, huz⟩
    have hau : a ≤ u := by
      unfold orderedLower at hlu
      split at hlu
      · exact ((mem_univ_pi.mp hy) _).1.trans hlu
      · exact hlu
    refine ⟨⟨hm, ?_⟩, hy, hau, huz⟩
    intro j
    have hpos : 0 < m := j.pos
    simp only [orderedLower, dite_eq_left hpos] at hlu
    exact (hm (show j ≤ ⟨m - 1, by omega⟩ from by simpa only [Fin.le_def] using
      (show j.val ≤ m - 1 by omega))).trans hlu

private theorem integral_orderedBox_snoc {m : ℕ} (a z : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℝ) (hf : IntegrableOn f (orderedBox (m + 1) a z)) :
    (∫ y in orderedBox (m + 1) a z, f y) =
      ∫ y in orderedBox m a z, ∫ u in Icc (orderedLower a y) z, f (Fin.snoc y u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hs (y : Fin m → ℝ) (u : ℝ) : e.symm (u, y) = Fin.snoc y u := by
    funext j
    change (Fin.last m).insertNth (α := fun _ => ℝ) u y j = @Fin.snoc m (fun _ => ℝ) y u j
    induction j using Fin.lastCases with
    | last => rw [Fin.insertNth_apply_same, Fin.snoc_last]
    | cast i =>
      rw [Fin.snoc_castSucc, ← Fin.succAbove_last_apply i, Fin.insertNth_apply_succAbove]
  let g := (orderedBox (m + 1) a z).indicator f
  have hg : Integrable g := hf.integrable_indicator (measurableSet_orderedBox _ _ _)
  rw [← integral_indicator (measurableSet_orderedBox _ _ _)]
  change (∫ y, g y) = _
  have he' : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) volume := by
    simpa only [Measure.volume_eq_prod] using he.symm e
  rw [← he'.integral_comp' g]
  change (∫ x, (g ∘ e.symm) x ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm _ ((he'.integrable_comp_emb e.symm.measurableEmbedding).2 hg)]
  rw [← integral_indicator (measurableSet_orderedBox _ _ _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ orderedBox m a z
    · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by
        change (orderedBox (m + 1) a z).indicator f (e.symm (u, y)) = _
        by_cases hu : u ∈ Icc (orderedLower a y) z
        · rw [hs, indicator_of_mem hu,
            indicator_of_mem (snoc_mem_orderedBox.mpr ⟨hy, hu⟩)]
        · rw [hs, indicator_of_notMem hu,
            indicator_of_notMem (fun hin => hu (snoc_mem_orderedBox.mp hin).2)]
    · rw [indicator_of_notMem hy]
      refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero ℝ ℝ)
      change (orderedBox (m + 1) a z).indicator f (e.symm (u, y)) = 0
      rw [hs,
        indicator_of_notMem (fun hin => hy (snoc_mem_orderedBox.mp hin).1)]

private def edgePartialMatrix {n m : ℕ} (F : Fin n → ℤ → ℝ → ℝ)
    (z : ℝ) (y : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : j.val < m then F i ((i.val : ℤ) - j.val) (y ⟨j.val, h⟩)
    else F i ((i.val : ℤ) - j.val + 1) z

private def edgeShiftedColumn {n : ℕ} (F : Fin n → ℤ → ℝ → ℝ) (j : Fin n) (u : ℝ) :
    Fin n → ℝ :=
  fun i => F i ((i.val : ℤ) - j.val + 1) u

private theorem edgePartialMatrix_snoc {n m : ℕ} (hm : m < n)
    (F : Fin n → ℤ → ℝ → ℝ) (z u : ℝ) (y : Fin m → ℝ) :
    edgePartialMatrix F z (Fin.snoc y u) = (edgePartialMatrix F z y).updateCol ⟨m,hm⟩
      (fun i => F i ((i.val : ℤ) - m) u) := by
  ext i j
  by_cases h : j.val < m
  · have hj : j ≠ ⟨m, hm⟩ := fun e => (ne_of_lt h) (congrArg Fin.val e)
    simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_left h,
      dite_eq_left (h.trans (Nat.lt_succ_self m)), Matrix.updateCol_ne hj]
    congr 1
    exact @Fin.snoc_castSucc m (fun _ => ℝ) u y ⟨j.val, h⟩
  · by_cases hj : j.val = m
    · have he : j = ⟨m, hm⟩ := Fin.ext hj
      subst j
      have hh : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_left (Nat.lt_succ_self m),
        Matrix.updateCol_self, hh, Fin.snoc_last]
    · have hgt : ¬ j.val < m + 1 := by omega
      have hj' : j ≠ (⟨m,hm⟩ : Fin n) :=
        fun e => hj (congrArg (fun q : Fin n => q.val) e)
      simp only [edgePartialMatrix, Matrix.of_apply, Matrix.updateCol_ne hj',
        dite_eq_right h, dite_eq_right hgt]

private theorem edgePartialMatrix_updateCol_at_threshold {n m : ℕ} (hm : m < n)
    (F : Fin n → ℤ → ℝ → ℝ) (z : ℝ) (y : Fin m → ℝ) :
    (edgePartialMatrix F z y).updateCol ⟨m,hm⟩ (edgeShiftedColumn F ⟨m,hm⟩ z) =
      edgePartialMatrix F z y := by
  ext i j
  by_cases h : j = ⟨m,hm⟩
  · subst j
    simp [edgePartialMatrix, edgeShiftedColumn]
  · simp [Matrix.updateCol_ne h]

private theorem edgePartialMatrix_updateCol_at_lower {n m : ℕ} (hpos : 0 < m) (hm : m < n)
    (F : Fin n → ℤ → ℝ → ℝ) (a z : ℝ) (y : Fin m → ℝ) :
    ((edgePartialMatrix F z y).updateCol ⟨m,hm⟩
      (edgeShiftedColumn F ⟨m,hm⟩ (orderedLower a y))).det = 0 := by
  let j : Fin n := ⟨m,hm⟩
  let k : Fin n := ⟨m - 1, by omega⟩
  have hkj : k ≠ j := fun e => by have := congrArg Fin.val e; dsimp [j,k] at this; omega
  apply Matrix.det_zero_of_column_eq hkj
  intro i
  simp only [Matrix.updateCol_ne hkj, Matrix.updateCol_self, j]
  have hk : k.val < m := by dsimp [k]; omega
  simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_left hk, edgeShiftedColumn,
    orderedLower, dite_eq_left hpos]
  have hind : (i.val : ℤ) - (k.val : ℤ) = (i.val : ℤ) - (m : ℤ) + 1 := by
    dsimp [k]
    omega
  rw [hind]

/-- The shifted determinant on a common threshold. The first column can
be evaluated at a distinct endpoint for the finite-interval FTC. -/
def edgeIntegratedMatrix {n : ℕ} (F : Fin n → ℤ → ℝ → ℝ) (w z : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => F i ((i.val : ℤ) - j.val + 1) (if j.val = 0 then w else z)

private theorem edgePartialMatrix_orderedBox_integrable {n m : ℕ} (F : Fin n → ℤ → ℝ → ℝ)
    (a z : ℝ) (hc : ∀ i k, ContinuousOn (F i k) (Icc a z)) :
    IntegrableOn (fun y : Fin m → ℝ => (edgePartialMatrix F z y).det) (orderedBox m a z) := by
  let K : Set (Fin m → ℝ) := Set.pi univ (fun _ => Icc a z)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hM : ContinuousOn (fun y : Fin m → ℝ => edgePartialMatrix F z y) K := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    by_cases h : j.val < m
    · simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_left h]
      exact (hc i _).comp (continuous_apply (⟨j.val,h⟩ : Fin m)).continuousOn
        (fun _ hy => hy _ (mem_univ _))
    · simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_right h]
      exact continuousOn_const
  exact ((continuous_id.matrix_det.comp_continuousOn hM).integrableOn_compact hK).mono_set
    (fun _ hy => hy.2)

private theorem integral_edgePartialMatrix_column {n m : ℕ} (hm : m < n)
    (F : Fin n → ℤ → ℝ → ℝ) {a z : ℝ} (haz : a ≤ z)
    (hc : ∀ i k, ContinuousOn (F i k) (Icc a z))
    (hd : ∀ i k u, u ∈ Icc a z → HasDerivAt (F i (k+1)) (F i k u) u)
    (y : Fin m → ℝ) (hy : y ∈ orderedBox m a z) :
    (∫ u in Icc (orderedLower a y) z, (edgePartialMatrix F z (Fin.snoc y u)).det) =
      (edgePartialMatrix F z y).det -
        ((edgePartialMatrix F z y).updateCol ⟨m,hm⟩
          (edgeShiftedColumn F ⟨m,hm⟩ (orderedLower a y))).det := by
  let M := edgePartialMatrix F z y
  let j : Fin n := ⟨m,hm⟩
  let G (u : ℝ) := (M.updateCol j (edgeShiftedColumn F j u)).det
  have hlow : orderedLower a y ∈ Icc a z := orderedLower_mem haz hy
  have hderiv (u : ℝ) (hu : u ∈ uIcc (orderedLower a y) z) :
      HasDerivAt G (edgePartialMatrix F z (Fin.snoc y u)).det u := by
    rw [uIcc_of_le hlow.2] at hu
    have hu' : u ∈ Icc a z := ⟨hlow.1.trans hu.1,hu.2⟩
    have h := hasDerivAt_det_updateRow M.transpose j (edgeShiftedColumn F j)
      (fun i => F i ((i.val : ℤ) - m) u) u (fun i => hd i _ u hu')
    rw [edgePartialMatrix_snoc hm]
    simpa only [G,M,j,Matrix.updateRow_transpose,Matrix.det_transpose] using h
  have hint : IntervalIntegrable (fun u => (edgePartialMatrix F z (Fin.snoc y u)).det)
      volume (orderedLower a y) z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlow.2]
    simp_rw [edgePartialMatrix_snoc hm]
    apply continuous_id.matrix_det.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro q
    change ContinuousOn (fun u => (M.updateCol j (fun i => F i ((i.val : ℤ)-m) u)) i q) _
    by_cases hq : q = j
    · subst q
      simp only [Matrix.updateCol_self]
      exact (hc i _).mono (Icc_subset_Icc_left hlow.1)
    · simp only [Matrix.updateCol_ne hq]
      exact continuousOn_const
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlow.2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G,M,j,edgePartialMatrix_updateCol_at_threshold]

private theorem integral_edgePartialMatrix_succ {n m : ℕ} (hm : m < n) (hpos : 0 < m)
    (F : Fin n → ℤ → ℝ → ℝ) {a z : ℝ} (haz : a ≤ z)
    (hc : ∀ i k, ContinuousOn (F i k) (Icc a z))
    (hd : ∀ i k u, u ∈ Icc a z → HasDerivAt (F i (k+1)) (F i k u) u) :
    (∫ y in orderedBox (m + 1) a z, (edgePartialMatrix F z y).det) =
      ∫ y in orderedBox m a z, (edgePartialMatrix F z y).det := by
  rw [integral_orderedBox_snoc a z _ (edgePartialMatrix_orderedBox_integrable F a z hc)]
  apply setIntegral_congr_fun (measurableSet_orderedBox _ _ _)
  intro y hy
  dsimp only
  rw [integral_edgePartialMatrix_column hm F haz hc hd y hy,
    edgePartialMatrix_updateCol_at_lower hpos hm, sub_zero]

private theorem integral_edgePartialMatrix_base {n : ℕ} (hn : 0 < n)
    (F : Fin n → ℤ → ℝ → ℝ) {a z : ℝ} (haz : a ≤ z)
    (hc : ∀ i k, ContinuousOn (F i k) (Icc a z))
    (hd : ∀ i k u, u ∈ Icc a z → HasDerivAt (F i (k+1)) (F i k u) u) :
    (∫ y in orderedBox 1 a z, (edgePartialMatrix F z y).det) =
      (edgeIntegratedMatrix F z z).det - (edgeIntegratedMatrix F a z).det := by
  rw [integral_orderedBox_snoc a z _ (edgePartialMatrix_orderedBox_integrable F a z hc)]
  have hbox : orderedBox 0 a z = univ := by
    ext y
    simp [orderedBox, Monotone]
  have hM (y : Fin 0 → ℝ) (u : ℝ) :
      (edgePartialMatrix F z y).updateCol ⟨0,hn⟩ (edgeShiftedColumn F ⟨0,hn⟩ u) =
        edgeIntegratedMatrix F u z := by
    ext i j
    by_cases hj : j = ⟨0,hn⟩
    · subst j
      simp [edgeIntegratedMatrix, edgeShiftedColumn]
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [Matrix.updateCol_ne hj, edgePartialMatrix, edgeIntegratedMatrix, hj']
  have hb (y : Fin 0 → ℝ) : y ∈ orderedBox 0 a z := by rw [hbox]; exact mem_univ _
  have hfun (y : Fin 0 → ℝ) :
      (∫ u in Icc (orderedLower a y) z, (edgePartialMatrix F z (Fin.snoc y u)).det) =
        (edgeIntegratedMatrix F z z).det - (edgeIntegratedMatrix F a z).det := by
    have hZ := congrArg Matrix.det ((edgePartialMatrix_updateCol_at_threshold hn F z y).symm.trans
      (hM y z))
    rw [integral_edgePartialMatrix_column hn F haz hc hd y (hb y), hZ, hM]
    simp [orderedLower]
  simp_rw [hfun, hbox, setIntegral_univ]
  have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  rw [integral_const, measureReal_def, hvol]
  simp

/-- Compact ordered integration shifts every column by one. The only
boundary term left is the first integrated column at the cutoff. -/
theorem integral_edgeDeterminant_compact_ordered {n : ℕ} (hn : 0 < n)
    (F : Fin n → ℤ → ℝ → ℝ) {a z : ℝ} (haz : a ≤ z)
    (hc : ∀ i k, ContinuousOn (F i k) (Icc a z))
    (hd : ∀ i k u, u ∈ Icc a z → HasDerivAt (F i (k+1)) (F i k u) u) :
    (∫ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc a z},
      (Matrix.of fun i j : Fin n => F i ((i.val : ℤ) - j.val) (y j)).det) =
      (edgeIntegratedMatrix F z z).det - (edgeIntegratedMatrix F a z).det := by
  have hAE : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc a z} =ᵐ[volume]
      orderedBox n a z := by
    have hInj : ∀ᵐ y : Fin n → ℝ ∂volume, Function.Injective y := by
      rw [volume_pi]
      exact ae_injective_tuple volume n
    filter_upwards [hInj] with y hI
    exact propext ⟨fun h => ⟨h.1.monotone, mem_univ_pi.mpr h.2⟩,
      fun h => ⟨h.1.strictMono_of_injective hI, mem_univ_pi.mp h.2⟩⟩
  rw [setIntegral_congr_set hAE]
  have hEq : ∀ y : Fin n → ℝ, edgePartialMatrix F z y =
      Matrix.of (fun i j : Fin n => F i ((i.val : ℤ) - j.val) (y j)) := by
    intro y
    ext i j
    simp only [edgePartialMatrix, Matrix.of_apply, dite_eq_left j.isLt]
  simp_rw [← hEq]
  have hIter (m : ℕ) (hm : m + 1 ≤ n) :
      (∫ y in orderedBox (m + 1) a z, (edgePartialMatrix F z y).det) =
        (edgeIntegratedMatrix F z z).det - (edgeIntegratedMatrix F a z).det := by
    induction m with
    | zero => exact integral_edgePartialMatrix_base hn F haz hc hd
    | succ m ih =>
      rw [integral_edgePartialMatrix_succ (by omega) (by omega) F haz hc hd]
      exact ih (by omega)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  exact hIter m le_rfl

/-- Strictly ordered interior terminal configurations with all coordinates
below the same threshold. -/
def edgeLowerTerminalRegion {n : ℕ} (I : Set ℝ) (z : ℝ) : Set (Fin n → ℝ) :=
  {y | StrictMono y ∧ ∀ j, y j ∈ I ∩ Iic z}

/-- Exhaust the ordered lower-tail region. Only the left endpoint limit
of the positive first-column primitives is needed. -/
theorem integral_edgeDeterminant_ordered {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : OrdConnected I) {z : ℝ} (hz : z ∈ I)
    (E : ScalarInteriorExhaustion I z) (F : Fin n → ℤ → ℝ → ℝ)
    (hc : ∀ i k, ContinuousOn (F i k) I)
    (hd : ∀ i k u, u ∈ I → HasDerivAt (F i (k+1)) (F i k u) u)
    (hInt : IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of fun i j : Fin n => F i ((i.val : ℤ) - j.val) (y j)).det)
      (edgeLowerTerminalRegion I z))
    (hTail : ∀ i, Tendsto (fun m => F i ((i.val : ℤ) + 1) (E.lower m)) atTop (𝓝 0)) :
    (∫ y in edgeLowerTerminalRegion I z,
      (Matrix.of fun i j : Fin n => F i ((i.val : ℤ) - j.val) (y j)).det) =
      (edgeIntegratedMatrix F z z).det := by
  let S (m : ℕ) : Set (Fin n → ℝ) :=
    {y | StrictMono y ∧ ∀ j, y j ∈ Icc (E.lower m) z}
  have hL (m : ℕ) : E.lower m ∈ I :=
    E.inside m ⟨le_rfl, ((E.lower_initial m).trans (E.upper_initial m)).le⟩
  have hSM (m : ℕ) : MeasurableSet (S m) := by
    have hEq : S m = strictChamber n ∩ Set.pi univ (fun _ => Icc (E.lower m) z) := by
      ext y
      change (StrictMono y ∧ ∀ j, y j ∈ Icc (E.lower m) z) ↔
        (StrictMono y ∧ y ∈ Set.pi univ (fun _ => Icc (E.lower m) z))
      rw [mem_univ_pi]
    rw [hEq]
    exact (measurableSet_strictChamber _).inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hMM : Monotone S := fun m k hmk _ hy =>
    ⟨hy.1, fun j => ⟨(E.lower_antitone hmk).trans (hy.2 j).1,(hy.2 j).2⟩⟩
  have hU : (⋃ m, S m) = edgeLowerTerminalRegion I z := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,hm⟩ := mem_iUnion.mp hy
      exact ⟨hm.1,fun j => ⟨hI.out (hL m) hz (hm.2 j),(hm.2 j).2⟩⟩
    · intro hy
      choose m hm using fun j : Fin n => E.covers (y j) (hy.2 j).1
      let k := Finset.univ.sup m
      refine mem_iUnion.mpr ⟨k, ?_⟩
      change StrictMono y ∧ ∀ j, y j ∈ Icc (E.lower k) z
      refine ⟨hy.1, fun j => ⟨?_, (hy.2 j).2⟩⟩
      have hj : m j ≤ k := Finset.le_sup (f := m) (Finset.mem_univ j)
      exact (E.lower_antitone hj).trans (hm j).1.le
  let D := fun y : Fin n → ℝ =>
    (Matrix.of fun i j : Fin n => F i ((i.val : ℤ) - j.val) (y j)).det
  have hI' : IntegrableOn D (⋃ m, S m) := by rw [hU]; exact hInt
  have hLim := tendsto_setIntegral_of_monotone hSM hMM hI'
  rw [hU] at hLim
  have hEq (m : ℕ) : (∫ y in S m, D y) =
      (edgeIntegratedMatrix F z z).det - (edgeIntegratedMatrix F (E.lower m) z).det := by
    have hs : Icc (E.lower m) z ⊆ I := hI.out (hL m) hz
    exact integral_edgeDeterminant_compact_ordered hn F (E.lower_initial m).le
      (fun i k => (hc i k).mono hs) (fun i k u hu => hd i k u (hs hu))
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if j.val = 0 then 0 else F i ((i.val : ℤ) - j.val + 1) z
  have hMat : Tendsto (fun m => edgeIntegratedMatrix F (E.lower m) z) atTop (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j.val = 0
    · simp only [edgeIntegratedMatrix,M,Matrix.of_apply,ite_eq_left hj]
      rw [hj,Nat.cast_zero,sub_zero]
      exact hTail i
    · simpa only [edgeIntegratedMatrix,M,Matrix.of_apply,ite_eq_right hj] using tendsto_const_nhds
  have h0 : M.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (⟨0,hn⟩ : Fin n)
    intro i
    simp [M]
  have hMat0 : Tendsto (fun m => (edgeIntegratedMatrix F (E.lower m) z).det) atTop (𝓝 0) := by
    simpa only [id_eq,h0,Function.comp_def] using continuous_id.matrix_det.continuousAt.tendsto.comp hMat
  have hFin := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (edgeIntegratedMatrix F z z).det)
    atTop (𝓝 (edgeIntegratedMatrix F z z).det)).sub hMat0
  rw [sub_zero] at hFin
  exact tendsto_nhds_unique hLim (hFin.congr (fun m => (hEq m).symm))


end InterlacingDiffusions
