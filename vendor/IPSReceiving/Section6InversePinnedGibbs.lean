import ExactSolIPS.Section6InverseLemma66
import ActualEdgeLawConsumer
import Section6GibbsEdge
import Section6GibbsDensity
import Section6DonorGibbs
import Section6DonorDual
import ExactSolIPS.ReflectedArrayMirror
import Section6ArrayCoordinates
import ExactSolIPS.ReflectedArrayMarginal
import Section6DonorUniform

/-! Identify the deterministic Gibbs link in (96) with the pinned product
in (103), on the exact coordinate model used in Lemma 6.6. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal
namespace ExactSolIPS.Reuse
set_option backward.isDefEq.respectTransparency false

def section6PinnedTopSiteEquiv (n : ℕ) :
    Fin (n+1) ⊕ ReflectedArraySite n ≃ ReflectedArraySite (n+1) where
  toFun := Sum.elim (fun i => ⟨Fin.last n,i⟩) (fun a => ⟨a.1.castSucc,a.2⟩)
  invFun := fun a =>
    (Fin.lastCases (motive := fun r : Fin (n+1) => Fin (r.val+1) → _)
      Sum.inl (fun r c => Sum.inr ⟨r,c⟩) a.1) a.2
  left_inv := by
    intro a
    rcases a with i | ⟨i,j⟩ <;> simp
  right_inv := by
    rintro ⟨r,c⟩
    revert c
    refine Fin.lastCases (fun c => ?_) (fun r c => ?_) r
    · simp
    · simp

def section6PinnedTopSplit (n : ℕ) :
    ReflectedArray (n+1) ≃ᵐ (GTPhysicalRow n × ReflectedArray n) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (section6PinnedTopSiteEquiv n).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem section6PinnedTopSplit_apply_top {n : ℕ} (A : ReflectedArray (n+1)) (i : Fin (n+1)) :
    (section6PinnedTopSplit n A).1 i = A ⟨Fin.last n,i⟩ := by
  let j : ReflectedArraySite (n+1) := ⟨Fin.last n,i⟩
  let e := section6PinnedTopSiteEquiv n
  have he : e.symm j = Sum.inl i := e.symm_apply_apply (Sum.inl i)
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm A) (Sum.inl i) = A j
  rw [← he, MeasurableEquiv.piCongrLeft_apply_apply]

theorem section6PinnedTopSplit_apply_tail {n : ℕ} (A : ReflectedArray (n+1)) (a : ReflectedArraySite n) :
    (section6PinnedTopSplit n A).2 a = A ⟨a.1.castSucc,a.2⟩ := by
  let j : ReflectedArraySite (n+1) := ⟨a.1.castSucc,a.2⟩
  let e := section6PinnedTopSiteEquiv n
  have he : e.symm j = Sum.inr a := e.symm_apply_apply (Sum.inr a)
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm A) (Sum.inr a) = A j
  rw [← he, MeasurableEquiv.piCongrLeft_apply_apply]

theorem measurePreserving_section6PinnedTopSplit (n : ℕ) (μ : ReflectedArraySite (n+1) → Measure ℝ)
    [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (section6PinnedTopSplit n) (Measure.pi μ)
      ((Measure.pi fun i => μ ⟨Fin.last n,i⟩).prod
        (Measure.pi fun a : ReflectedArraySite n => μ ⟨a.1.castSucc,a.2⟩)) := by
  let ν := fun a => μ (section6PinnedTopSiteEquiv n a)
  have h := (measurePreserving_piCongrLeft ν (section6PinnedTopSiteEquiv n).symm)
  have he : (fun a => ν ((section6PinnedTopSiteEquiv n).symm a)) = μ := by
    funext a
    change μ ((section6PinnedTopSiteEquiv n) ((section6PinnedTopSiteEquiv n).symm a)) = μ a
    rw [Equiv.apply_symm_apply]
  rw [he] at h
  exact (measurePreserving_sumPiEquivProdPi ν).comp h

private def section6LowerRowsFlatEquiv :
    ∀ n, LowerRows GTPhysicalRow n ≃ᵐ ReflectedArray n
  | 0 => {
      toFun := fun _ a => Fin.elim0 a.1
      invFun := fun _ => PUnit.unit
      left_inv := by intro a; cases a; rfl
      right_inv := by intro A; funext a; exact Fin.elim0 a.1
      measurable_toFun := measurable_const
      measurable_invFun := measurable_const }
  | n+1 => section6RowsArrayEquiv n

private theorem measurePreserving_section6LowerRowsFlatEquiv :
    ∀ n, MeasurePreserving (section6LowerRowsFlatEquiv n) (section6LowerRowsVolume n)
      (Measure.pi fun _ : ReflectedArraySite n => volume)
  | 0 => by
    constructor
    · exact (section6LowerRowsFlatEquiv 0).measurable
    · rw [section6LowerRowsVolume,
        Measure.map_dirac' (section6LowerRowsFlatEquiv 0).measurable, Measure.pi_of_empty]
      congr 1
  | n+1 => by
    rw [← volume_pi]
    exact section6RowsArrayEquiv_measurePreserving n

theorem section6PinnedTopSplit_reflectedRow_top {n : ℕ} (A : ReflectedArray (n+1)) :
    (section6PinnedTopSplit n A).1 = reflectedArrayRow A (n+1) := by
  funext i
  rw [section6PinnedTopSplit_apply_top]
  exact (reflectedArrayRow_site A ⟨Fin.last n,i⟩).symm

theorem section6PinnedTopSplit_reflectedRow_tail {n : ℕ} (A : ReflectedArray (n+1)) {m : ℕ}
    (hm : m ≤ n) :
    reflectedArrayRow (section6PinnedTopSplit n A).2 m = reflectedArrayRow A m := by
  funext i
  have hi := i.isLt
  let r : Fin n := ⟨m-1, by omega⟩
  let c : Fin (r.val+1) := ⟨i.val, by change i.val < m-1+1; omega⟩
  let j : ReflectedArraySite n := ⟨r,c⟩
  change reflectedArrayEntry (section6PinnedTopSplit n A).2 (m-1) i.val =
    reflectedArrayEntry A (m-1) i.val
  exact (reflectedArrayEntry_site (section6PinnedTopSplit n A).2 j).trans
    ((section6PinnedTopSplit_apply_tail A j).trans (reflectedArrayEntry_site A ⟨j.1.castSucc,j.2⟩).symm)

private theorem section6PinnedTopSplit_rowsArray (n : ℕ)
    (z : GTPhysicalRow n × LowerRows GTPhysicalRow n) :
    section6PinnedTopSplit n (section6RowsArrayEquiv n z) = (z.1, section6LowerRowsFlatEquiv n z.2) := by
  apply Prod.ext
  · rw [section6PinnedTopSplit_reflectedRow_top]
    exact section6RowsArrayEquiv_top n z
  · funext a
    cases n with
    | zero => exact Fin.elim0 a.1
    | succ n =>
      let A := section6RowsArrayEquiv (n+1) z
      let B := (section6PinnedTopSplit (n+1) A).2
      let D := section6RowsArrayEquiv n z.2
      change B a = D a
      have hm : a.1.val + 1 ≤ n+1 := a.1.isLt
      calc
        B a = reflectedArrayRow B (a.1.val + 1) a.2 := (reflectedArrayRow_site B a).symm
        _ = reflectedArrayRow D (a.1.val + 1) a.2 := congrFun
          ((section6PinnedTopSplit_reflectedRow_tail A hm).trans (section6RowsArrayEquiv_lower n z _ hm)) a.2
        _ = D a := reflectedArrayRow_site D a

theorem measurePreserving_section6PinnedTop (n : ℕ) (x : GTPhysicalRow n) :
    MeasurePreserving (section6PinnedTopSplit n) (Measure.pi (section6TopPinnedFactor x))
      ((Measure.dirac x).prod (Measure.pi fun _ : ReflectedArraySite n => (volume : Measure ℝ))) := by
  have hSplit := measurePreserving_section6PinnedTopSplit n (section6TopPinnedFactor x)
  have hUp : (fun i : Fin (n+1) => section6TopPinnedFactor x ⟨Fin.last n,i⟩) =
      fun i => Measure.dirac (x i) := by
    funext i
    unfold section6TopPinnedFactor
    simp
  have hDown : (fun i : ReflectedArraySite n => section6TopPinnedFactor x ⟨i.1.castSucc,i.2⟩) =
      fun _ => volume := by
    funext i
    unfold section6TopPinnedFactor
    have ih : ¬i.1.val+1 = n+1 := by have := i.1.isLt; omega
    exact dite_eq_right ih
  change MeasurePreserving (section6PinnedTopSplit n) (Measure.pi (section6TopPinnedFactor x))
    ((Measure.pi (fun i : Fin (n+1) => section6TopPinnedFactor x ⟨Fin.last n,i⟩)).prod
      (Measure.pi fun i : ReflectedArraySite n => section6TopPinnedFactor x ⟨i.1.castSucc,i.2⟩)) at hSplit
  rw [hUp,hDown,measure_pi_dirac_real] at hSplit
  exact hSplit

theorem measurePreserving_section6PinnedRowsArray (n : ℕ) (x : GTPhysicalRow n) :
    MeasurePreserving
      (fun a : LowerRows GTPhysicalRow n => section6RowsArrayEquiv n (x,a))
      (section6LowerRowsVolume n) (Measure.pi (section6TopPinnedFactor x)) := by
  have hSplit := measurePreserving_section6PinnedTop n x
  let k := section6LowerRowsFlatEquiv n
  have hk : MeasurePreserving k (section6LowerRowsVolume n)
      (Measure.pi fun _ : ReflectedArraySite n => (volume : Measure ℝ)) :=
    measurePreserving_section6LowerRowsFlatEquiv n
  have hMk : MeasurePreserving (Prod.mk x) (Measure.pi fun _ : ReflectedArraySite n => (volume : Measure ℝ))
      ((Measure.dirac x).prod (Measure.pi fun _ : ReflectedArraySite n => (volume : Measure ℝ))) :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod x).symm⟩
  have he : (section6PinnedTopSplit n).symm ∘ Prod.mk x ∘ k =
      fun a : LowerRows GTPhysicalRow n => section6RowsArrayEquiv n (x,a) := by
    funext a
    change (section6PinnedTopSplit n).symm (x,k a) = _
    have h := congrArg (section6PinnedTopSplit n).symm (section6PinnedTopSplit_rowsArray n (x,a))
    rw [MeasurableEquiv.symm_apply_apply] at h
    exact h.symm
  rw [← he]
  exact hSplit.symm.comp (hMk.comp hk)


theorem section6PinnedFlatVolume_ae_injective (N : ℕ) :
    ∀ᵐ A ∂Measure.pi (fun _ : ReflectedArraySite N => (volume : Measure ℝ)),
      Function.Injective A := by
  let e := Fintype.equivFin (ReflectedArraySite N)
  have hp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card (ReflectedArraySite N)) =>
    (volume : Measure ℝ)) e
  have h := hp.quasiMeasurePreserving.ae (ae_injective_pi_fin_real (volume : Measure ℝ) _)
  filter_upwards [h] with A hA a b hab
  apply e.injective
  exact hA (by simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using hab)

theorem section6PinnedTop_ae_injective (n : ℕ) (x : GTPhysicalRow n) (hx : StrictMono x) :
    ∀ᵐ A ∂Measure.pi (section6TopPinnedFactor x), Function.Injective A := by
  let μ := Measure.pi (fun _ : ReflectedArraySite n => (volume : Measure ℝ))
  have hMk : MeasurePreserving (Prod.mk x) μ ((Measure.dirac x).prod μ) :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod x).symm⟩
  let e := section6PinnedTopSplit n
  have hp := (measurePreserving_section6PinnedTop n x).symm.comp hMk
  have hMeas : MeasurableSet {A : ReflectedArray (n+1) | Function.Injective A} := by
    simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable hMeas).mpr
  have hNe : ∀ᵐ z ∂μ, ∀ i : ReflectedArraySite n, ∀ j : Fin (n+1), z i ≠ x j := by
    exact (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Measure.ae_eval_ne (fun _ : ReflectedArraySite n => (volume : Measure ℝ)) i (x j))
  filter_upwards [section6PinnedFlatVolume_ae_injective n,hNe] with z hz hn
  change Function.Injective (e.symm (x,z))
  let E := section6PinnedTopSiteEquiv n
  have hEval : e.symm (x,z) ∘ E = Sum.elim x z := by
    funext i
    cases i with
    | inl i =>
      have h := section6PinnedTopSplit_apply_top (e.symm (x,z)) i
      change (e (e.symm (x,z))).1 i = _ at h
      rw [e.apply_symm_apply] at h
      exact h.symm
    | inr i =>
      have h := section6PinnedTopSplit_apply_tail (e.symm (x,z)) i
      change (e (e.symm (x,z))).2 i = _ at h
      rw [e.apply_symm_apply] at h
      exact h.symm
  have hSum : Function.Injective (Sum.elim x z) := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hx.injective hab)
      | inr j => exact (hn j i hab.symm).elim
    | inr i =>
      cases b with
      | inl j => exact (hn i j hab).elim
      | inr j => exact congrArg Sum.inr (hz hab)
  rw [← hEval] at hSum
  exact hSum.of_comp_right E.surjective


theorem measurePreserving_section6PinnedFibre (n : ℕ) (x : GTPhysicalRow n) (hx : StrictMono x) :
    MeasurePreserving (fun a : LowerRows GTPhysicalRow n => section6RowsArrayEquiv n (x,a))
      ((section6LowerRowsVolume n).restrict (section6LowerRowsSet n x))
      ((Measure.pi (section6TopPinnedFactor x)).restrict (section6FibreSet x)) := by
  let F := fun a : LowerRows GTPhysicalRow n => section6RowsArrayEquiv n (x,a)
  let μ := section6LowerRowsVolume n
  have h := measurePreserving_section6PinnedRowsArray n x
  refine ⟨h.measurable,?_⟩
  change (μ.restrict (section6LowerRowsSet n x)).map F = _
  rw [← h.map_eq, Measure.restrict_map h.measurable (measurableSet_section6FibreSet x)]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [h.quasiMeasurePreserving.ae (section6PinnedTop_ae_injective n x hx)] with a ha
  apply propext
  change a ∈ section6LowerRowsSet n x ↔ ReflectedArrayInterlaces (F a) ∧ reflectedArrayTop (F a) = x
  rw [section6RowsArrayEquiv_top, ← section6Array_weak_iff_halfOpen ha]
  simp only [eq_self, and_true]
  exact section6Fibre_iff_weakInterlaces n (x,a)

theorem section6PinnedRowsArray_rightEdge :
    ∀ n (z : GTPhysicalRow n × LowerRows GTPhysicalRow n),
      reflectedArrayEdge .up (section6RowsArrayEquiv n z) = section6EdgeProjection .up n z
  | 0, z => by
    funext i
    have hi : i = Fin.last 0 := Fin.eq_zero i
    subst i
    rw [section6EdgeProjection_last]
    change (section6RowsArrayEquiv 0 z) ⟨Fin.last 0, Fin.last 0⟩ = z.1 (Fin.last 0)
    have h := reflectedArrayRow_site (section6RowsArrayEquiv 0 z) ⟨Fin.last 0, Fin.last 0⟩
    change reflectedArrayTop (section6RowsArrayEquiv 0 z) (Fin.last 0) = _ at h
    rw [section6RowsArrayEquiv_top] at h
    exact h.symm
  | n+1, z => by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [section6EdgeProjection_last]
      change (section6RowsArrayEquiv (n+1) z) ⟨Fin.last (n+1), Fin.last (n+1)⟩ =
        z.1 (Fin.last (n+1))
      have h := reflectedArrayRow_site (section6RowsArrayEquiv (n+1) z)
        ⟨Fin.last (n+1), Fin.last (n+1)⟩
      change reflectedArrayTop (section6RowsArrayEquiv (n+1) z) (Fin.last (n+1)) = _ at h
      rw [section6RowsArrayEquiv_top] at h
      exact h.symm
    · have hj := j.isLt
      simp only [section6EdgeProjection, Fin.lastCases_castSucc]
      change (section6RowsArrayEquiv (n+1) z) ⟨j.castSucc, Fin.last j.val⟩ =
        section6EdgeProjection .up n z.2 j
      have h := congrFun (section6PinnedRowsArray_rightEdge n z.2) j
      rw [← h]
      change (section6RowsArrayEquiv (n+1) z) ⟨j.castSucc, Fin.last j.val⟩ =
        (section6RowsArrayEquiv n z.2) ⟨j,Fin.last j.val⟩
      rw [← reflectedArrayRow_site (section6RowsArrayEquiv (n+1) z) ⟨j.castSucc,Fin.last j.val⟩,
        ← reflectedArrayRow_site (section6RowsArrayEquiv n z.2) ⟨j,Fin.last j.val⟩]
      exact congrFun (section6RowsArrayEquiv_lower n z (j.val+1) (by omega)) _

private theorem section6PinnedFibreNormalizer_eq (n : ℕ) :
    section6FibreNormalizer (n+1) = section6FibreFactorial n := by
  induction n with
  | zero => simp [section6FibreNormalizer, section6FibreFactorial]
  | succ n ih =>
    unfold section6FibreNormalizer at ih ⊢
    rw [Finset.prod_Ico_succ_top (by omega), ih, section6FibreFactorial, mul_comm]

/-- The literal Gibbs expectation is exactly the first expression in (103). -/
theorem section6EdgeLink_integral_eq_uniformRightEdge {I : Set ℝ} (n : ℕ) (x : GTInteriorRow I n)
    (link : ∀ j, ProbabilityTheory.Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, ProbabilityTheory.IsMarkovKernel (link j)]
    (hLink : ∀ j (u : GTInteriorRow I (j+1)),
      Measure.map Subtype.val (link j u) = InterlacingDiffusions.brownianMeasure u.val)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f) :
    (∫ e, f e ∂section6EdgeLink (lowerRowsLink link n) .up x) =
      section6UniformRightEdge f x.val := by
  unfold section6UniformRightEdge
  let F := fun a : LowerRows GTPhysicalRow n => section6RowsArrayEquiv n (x.val,a)
  let μ := (section6LowerRowsVolume n).restrict (section6LowerRowsSet n x.val)
  let e := fun a : LowerRows GTPhysicalRow n => section6EdgeProjection .up n (x.val,a)
  have he : Measurable e := (measurable_section6EdgeProjection .up n).comp
    (measurable_const.prodMk measurable_id)
  rw [section6EdgeLink_eq_uniformLowerRows n .up x link hLink,
    integral_map he.aemeasurable hf.aestronglyMeasurable, section6UniformLowerRows,
    integral_smul_measure]
  have hm := measurePreserving_section6PinnedFibre n x.val x.property.1
  have hff : Measurable (fun A : ReflectedArray (n+1) => f (reflectedArrayEdge .up A)) :=
    hf.comp (continuous_section6ArrayEdge (n+1)).measurable
  have hInt : (∫ a, f (e a) ∂μ) = section6UnnormalizedFibre f x.val := by
    rw [section6UnnormalizedFibre, ← hm.map_eq, integral_map hm.measurable.aemeasurable hff.aestronglyMeasurable]
    congr 1
    funext a
    exact congrArg f (section6PinnedRowsArray_rightEdge n (x.val,a)).symm
  rw [ENNReal.toReal_ofReal (div_nonneg (section6FibreFactorial_pos n).le
    (InterlacingDiffusions.vandermonde_pos x.property.1).le),
    section6Vandermonde_eq, ← section6PinnedFibreNormalizer_eq, hInt, smul_eq_mul]


/-- Lemma 6.6 for the actual Gibbs edge link, with continuous
test functions on the paper's weak chamber and a strict evaluation row. -/
theorem section6_lemma66_actualGibbs (I : Interval) (n : ℕ)
    (link : ∀ j, ProbabilityTheory.Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, ProbabilityTheory.IsMarkovKernel (link j)]
    (hLink : ∀ j (u : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j u) = InterlacingDiffusions.brownianMeasure u.val)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : ContinuousOn f {y | Direction.up.chamber I y})
    (x : GTInteriorRow I.carrier n) :
    section6RightEdgeInverse (fun z => by
      classical
      exact if hz : strictChamber I z then
        ∫ e, f e ∂section6EdgeLink (lowerRowsLink link n) .up ⟨z,hz.2,hz.1⟩
      else 0) x.val = f x.val := by
  classical
  let W := {y : GTPhysicalRow n | Direction.up.chamber I y}
  let g := W.piecewise f (fun _ => 0)
  have hW : MeasurableSet W := measurableSet_reflectedTransitionChamber .up I (n+1)
  have hg : Measurable g := hf.measurable_piecewise continuous_const.continuousOn hW
  have hgf : EqOn g f W := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hgC : ContinuousOn g W := hf.congr hgf
  let U := {z : GTPhysicalRow n | strictChamber I z}
  let L (z : GTPhysicalRow n) : ℝ := if hz : strictChamber I z then
    ∫ e, f e ∂section6EdgeLink (lowerRowsLink link n) .up ⟨z,hz.2,hz.1⟩ else 0
  have hLinkEq : EqOn L (section6UniformRightEdge g) U := by
    intro z hz
    have hz' : strictChamber I z := hz
    change (if hz : strictChamber I z then
      ∫ e, f e ∂section6EdgeLink (lowerRowsLink link n) .up ⟨z,hz.2,hz.1⟩ else 0) = _
    rw [dite_eq_left hz']
    let y : GTInteriorRow I.carrier n := ⟨z,hz'.2,hz'.1⟩
    refine (integral_congr_ae ?_).trans (section6EdgeLink_integral_eq_uniformRightEdge n y link hLink g hg)
    filter_upwards [section6EdgeLink_ae_chamber I n .up y link hLink] with e he
    exact (hgf he).symm
  have hx : strictChamber I x.val := ⟨x.property.2,x.property.1⟩
  have hW_x : x.val ∈ W := ⟨hx.1,hx.2.monotone⟩
  have hEq : section6RightEdgeInverse L x.val =
      section6RightEdgeInverse (section6UniformRightEdge g) x.val := by
    have hMul : EqOn (fun z => L z * vandermonde z)
        (fun z => section6UniformRightEdge g z * vandermonde z) U :=
      fun z hz => congrArg (· * vandermonde z) (hLinkEq hz)
    unfold section6RightEdgeInverse section6NormalizedNegativeDerivatives
    rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders (isOpen_strictChamber I (n+1))
      hMul (n+1) hx]
  change section6RightEdgeInverse L x.val = f x.val
  rw [hEq, section6RightEdgeInverse_uniformRightEdge (Nat.succ_pos _) g hgC x.val hx, hgf hW_x]

/-- At the canonical Vandermonde specialization, the Gibbs-link hypothesis
in Lemma 6.6 is supplied by the checked adjacent link construction. -/
theorem section6_lemma66_actualGibbs_of_standing {I : Interval} {C : Coefficients} {n : ℕ}
    (h : Standing I C (n+1)) (f : GTPhysicalRow n → ℝ)
    (hf : ContinuousOn f {y | Direction.up.chamber I y}) (x : GTInteriorRow I.carrier n) :
    let c := Classical.choose h.2
    let R := scalarRegularOfPositive I C h.1
    let link (j : ℕ) : Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j) :=
      gtLowerLink R c 1 (section6VandermondeWeight C.a C.b c 1)
    section6RightEdgeInverse (fun z => by
      classical
      exact if hz : strictChamber I z then
        ∫ e, f e ∂section6EdgeLink (lowerRowsLink link n) .up ⟨z,hz.2,hz.1⟩
      else 0) x.val = f x.val := by
  intro c R link
  have hc : c ∈ I.carrier := (Classical.choose_spec h.2).1
  have hM (j : ℕ) : IsMarkovKernel (link j) := section6VandermondeLowerLink_isMarkov R hc one_pos
  have hLink (j : ℕ) (y : GTInteriorRow I.carrier (j+1)) :
      Measure.map Subtype.val (link j y) = brownianMeasure y.val :=
    section6VandermondeLowerLink_apply R hc one_pos y
  exact @section6_lemma66_actualGibbs I n link hM hLink f hf x

/-- Equation (104) for the actual Gibbs link and a compactly supported
continuous terminal test. The weak-chamber continuity of the reflected
semigroup action is the hypothesis needed to apply Lemma 6.6. -/
theorem section6_equation104_of_continuousAction (I : Interval) (n : ℕ)
    (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (u : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j u) = InterlacingDiffusions.brownianMeasure u.val)
    (P : MarkovTransitionFamily (GTInteriorRow I.carrier n))
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (t : ℝ≥0)
    (hInter : section6EdgeLink (lowerRowsLink link n) .up ∘ₖ P.kernel 0 t =
      S.kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) .up)
    (f : GTPhysicalRow n → ℝ) (hf : Continuous f) (hCompact : HasCompactSupport f)
    (hS : ContinuousOn (fun z => ∫ y, f y ∂S.kernel 0 t z) {z | Direction.up.chamber I z})
    (x : GTInteriorRow I.carrier n) :
    section6RightEdgeInverse (fun z => by
      classical
      exact if hz : strictChamber I z then
        ∫ y, f y ∂(section6EdgeLink (lowerRowsLink link n) .up ∘ₖ P.kernel 0 t) ⟨z,hz.2,hz.1⟩
      else 0) x.val = ∫ y, f y ∂S.kernel 0 t x.val := by
  classical
  let L := section6EdgeLink (lowerRowsLink link n) .up
  let action (z : GTPhysicalRow n) := ∫ y, f y ∂S.kernel 0 t z
  let g (z : GTPhysicalRow n) := if hz : strictChamber I z then ∫ y, action y ∂L ⟨z,hz.2,hz.1⟩ else 0
  let h (z : GTPhysicalRow n) := if hz : strictChamber I z then
    ∫ y, f y ∂(L ∘ₖ P.kernel 0 t) ⟨z,hz.2,hz.1⟩ else 0
  have heq : EqOn h g {z | strictChamber I z} := by
    intro z hz
    have hz' : strictChamber I z := hz
    dsimp only [h, g]
    rw [dite_eq_left hz', dite_eq_left hz']
    let Z : GTInteriorRow I.carrier n := ⟨z,hz'.2,hz'.1⟩
    change (∫ y, f y ∂(L ∘ₖ P.kernel 0 t) Z) = _
    have hComp : L ∘ₖ P.kernel 0 t = S.kernel 0 t ∘ₖ L := hInter
    rw [hComp]
    exact Kernel.integral_comp (hf.integrable_of_hasCompactSupport hCompact)
  have hMul : EqOn (fun z => h z * vandermonde z) (fun z => g z * vandermonde z)
      {z | strictChamber I z} := fun z hz => congrArg (· * vandermonde z) (heq hz)
  have hInv : section6RightEdgeInverse h x.val = section6RightEdgeInverse g x.val := by
    unfold section6RightEdgeInverse section6NormalizedNegativeDerivatives
    rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders (isOpen_strictChamber I (n+1))
       hMul (n+1) ⟨x.property.2,x.property.1⟩]
  change section6RightEdgeInverse h x.val = action x.val
  rw [hInv]
  exact section6_lemma66_actualGibbs I n link hLink action hS x

end ExactSolIPS.Reuse
