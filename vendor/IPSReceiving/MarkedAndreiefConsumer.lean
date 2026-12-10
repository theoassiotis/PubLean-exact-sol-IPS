import MarkedPairingConsumer
import InfiniteDyson.FiniteMarkedDysonArray
import InfiniteDyson.FiniteRowChainProduct

open MeasureTheory Set
open scoped BigOperators Classical Matrix

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A scalar step from observation a to observation a+1, with that row's
actual marked interval measure. -/
def markedPhysicalStep {ι : Type*} (I : Interval) (S : Finset ι) (level : ι → ℕ)
    (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) (a : ℕ) : InfiniteDyson.AndreiefChainStep where
  measure := markedScalarMeasure I S level z (a+1)
  sigmaFinite := inferInstance
  kernel x y := if x ∈ I.carrier ∧ y ∈ I.carrier then (p a (a+1) x y : ℂ) else 0

/-- Chronological steps after a separately provided first observation. -/
def markedPhysicalTail {ι : Type*} (I : Interval) (S : Finset ι) (level : ι → ℕ)
    (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) :
    ℕ → ℕ → List InfiniteDyson.AndreiefChainStep
  | _, 0 => []
  | a, r+1 => markedPhysicalStep I S level z p a :: markedPhysicalTail I S level z p (a+1) r

theorem markedPhysicalTail_length {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) (a d : ℕ) :
    (markedPhysicalTail I S level z p a d).length = d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp only [markedPhysicalTail, List.length_cons, ih]

/-- scalar contractions agree with the real recursive marked fold. -/
theorem scalarAndreiefChain_markedPhysicalTail {ι : Type*} (I : Interval)
    (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier)
    (m d : ℕ) (hd : d ≤ m) (g : ℝ → ℝ) (x : ℝ) (hx : x ∈ I.carrier) :
    InfiniteDyson.scalarAndreiefChain (markedPhysicalTail I S level z p (m - d) d)
      (fun y => (g y : ℂ)) x =
        (markedBackwardFold I p S level z m g d x : ℂ) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
      rw [markedPhysicalTail, InfiniteDyson.scalarAndreiefChain, markedBackwardFold]
      have hd' : m - (d + 1) + 1 = m - d := by omega
      have hd'' : m - (d + 1) = m - d - 1 := by omega
      rw [← integral_complex_ofReal]
      simp only [markedPhysicalStep, hd']
      apply integral_congr_ae
      filter_upwards [ae_mem_markedScalarMeasure I S level z hz (m-d)] with y hy
      rw [ite_eq_left ⟨hx, hy⟩, ih (by omega) y hy, ← Complex.ofReal_mul, hd'']

                                                                      
                                                            
def markedInitialEvaluation {N : ℕ} (f : Fin N → ℝ → ℝ) (a y : ℝ) : ℝ :=
  ∑ i : Fin N, if (i.val : ℝ) = a then f i y else 0

@[simp] theorem markedInitialEvaluation_at_tag {N : ℕ} (f : Fin N → ℝ → ℝ)
    (i : Fin N) (y : ℝ) : markedInitialEvaluation f i.val y = f i y := by
  unfold markedInitialEvaluation
  have h (j : Fin N) : ((j.val : ℝ) = i.val) ↔ j = i := by
    norm_cast
    exact Fin.val_inj
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def markedInitialStep {N : ℕ} {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (f : Fin N → ℝ → ℝ) : InfiniteDyson.AndreiefChainStep where
  measure := markedScalarMeasure I S level z 0
  sigmaFinite := inferInstance
  kernel a y := if y ∈ I.carrier then (markedInitialEvaluation f a y : ℂ) else 0

/-- The source's first pairing is the first evaluation of the chain. -/
theorem scalarAndreiefChain_markedInitial {N : ℕ} {ι : Type*} (I : Interval)
    (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier)
    (m : ℕ) (f : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (i : Fin N) :
    InfiniteDyson.scalarAndreiefChain
      (markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m)
      (fun y => (g y : ℂ)) (i.val : ℝ) =
      ((∫ y, f i y * markedBackwardFold I p S level z m g m y
        ∂markedScalarMeasure I S level z 0 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, InfiniteDyson.scalarAndreiefChain]
  apply integral_congr_ae
  filter_upwards [ae_mem_markedScalarMeasure I S level z hz 0] with y hy
  have h := scalarAndreiefChain_markedPhysicalTail I S level z p hz m m le_rfl g y hy
  simp only [Nat.sub_self] at h
  simp only [markedInitialStep, ite_eq_left hy, markedInitialEvaluation_at_tag, h, ← Complex.ofReal_mul]

/-- The physical support cut restricts the unmarked Lebesgue part of every
slot and leaves each selected Dirac mark unchanged. -/
theorem measurePreserving_physicalMarkedCurry {ι : Type*} {m n : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ)
      ((InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
        (InfiniteDyson.markedDysonSlotMark level z) S).restrict (univ.pi fun _ => I.carrier))
      (Measure.pi fun l : Fin m => Measure.pi fun _ : Fin n =>
        markedScalarMeasure I S (fun i => (level i).val) z l.val) := by
  let μ (a : Fin m × Fin n) := markedScalarMeasure I S (fun i => (level i).val) z a.1.val
  have hμ (a : Fin m × Fin n) :
      (InfiniteDyson.markedDysonSlotBase a + ∑ i ∈ S,
        InfiniteDyson.markedDysonSlotMark level z a i).restrict I.carrier = μ a := by
    unfold InfiniteDyson.markedDysonSlotBase InfiniteDyson.markedDysonSlotMark μ markedScalarMeasure
    have heq (i : ι) : a.1 = level i ↔ (level i).val = a.1.val :=
      ⟨fun h => (congrArg Fin.val h).symm, fun h => (Fin.ext h).symm⟩
    simp_rw [heq]
    rw [Measure.restrict_add, ← Finset.sum_filter]
    congr 1
    generalize hE : S.filter (fun i => (level i).val = a.1.val) = E
    have hES : E ⊆ S := hE ▸ Finset.filter_subset _ _
    clear hE
    induction E using Finset.induction_on with
    | empty => simp
    | @insert j E hj ih =>
        have hjS := hES (Finset.mem_insert_self j E)
        have hE := ih ((Finset.subset_insert j E).trans hES)
        rw [Finset.sum_insert hj, Measure.restrict_add, restrict_dirac,
          ite_eq_left (hz j hjS), hE]
  let : ∀ a : Fin m × Fin n, SigmaFinite
      (InfiniteDyson.markedDysonSlotBase a + ∑ i ∈ S,
        InfiniteDyson.markedDysonSlotMark level z a i) := by
    intro a
    have hsum : SigmaFinite (∑ i ∈ S, InfiniteDyson.markedDysonSlotMark level z a i) := by
      rw [← Finset.sum_coe_sort S (fun i => InfiniteDyson.markedDysonSlotMark level z a i),
        ← Measure.sum_fintype]
      let : ∀ i : S, SigmaFinite (InfiniteDyson.markedDysonSlotMark level z a i) := fun i =>
        InfiniteDyson.markedDysonSlotMark_sigmaFinite level z a i
      infer_instance
    let := hsum
    infer_instance
  rw [InfiniteDyson.markedProductMeasure, Measure.restrict_pi_pi]
  simp_rw [hμ]
  exact InfiniteDyson.measurePreserving_finite_array_curry μ

/-- The chronological row array represents the actual finite product carrier
of the tail chain. -/
def markedPhysicalTailArrayEquiv {ι : Type*} (I : Interval) (S : Finset ι) (level : ι → ℕ)
    (z : ι → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) (N : ℕ) :
    (a d : ℕ) → (Fin d → Fin N → ℝ) ≃ᵐ
      InfiniteDyson.FiniteRowChain N (markedPhysicalTail I S level z p a d).length
  | _, 0 => by
    change (Fin 0 → Fin N → ℝ) ≃ᵐ PUnit
    exact MeasurableEquiv.ofUniqueOfUnique _ _
  | a, d+1 =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Fin N → ℝ) 0).trans
      ((MeasurableEquiv.refl _).prodCongr (markedPhysicalTailArrayEquiv I S level z p N (a+1) d))

theorem measurePreserving_markedPhysicalTailArrayEquiv {ι : Type*}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (N a d : ℕ) :
    MeasurePreserving (markedPhysicalTailArrayEquiv I S level z p N a d)
      (Measure.pi fun i : Fin d => Measure.pi fun _ : Fin N =>
        markedScalarMeasure I S level z (a + i.val + 1))
      (InfiniteDyson.finiteRowChainMeasure N (markedPhysicalTail I S level z p a d)) := by
  induction d generalizing a with
  | zero =>
    refine ⟨(markedPhysicalTailArrayEquiv I S level z p N a 0).measurable, ?_⟩
    rw [Measure.pi_of_empty _ default, Measure.map_dirac'
      (markedPhysicalTailArrayEquiv I S level z p N a 0).measurable]
    rfl
  | succ d ih =>
    let μ (i : Fin (d+1)) := Measure.pi fun _ : Fin N =>
      markedScalarMeasure I S level z (a + i.val + 1)
    have hsplit := measurePreserving_piFinSuccAbove μ 0
    have hcomp := (MeasurePreserving.id (μ 0)).prod (ih (a+1))
    have htail : (Measure.pi fun i : Fin d => μ ((0 : Fin (d+1)).succAbove i)) =
        (Measure.pi fun i : Fin d => Measure.pi fun _ : Fin N =>
          markedScalarMeasure I S level z (a + 1 + i.val + 1)) := by
      simp only [μ, Fin.succAbove_zero, Fin.val_succ]
      congr 1
      funext i
      congr 1
      funext _
      congr 1
      omega
    rw [htail] at hsplit
    exact hcomp.comp hsplit

/-- Transition determinant in the scalar link direction, from the earlier
row to the later row. -/
def markedLinkDeterminant {N : ℕ} (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (a : ℕ) (x y : Fin N → ℝ) : ℝ :=
  (Matrix.of fun i j => p a (a+1) (x i) (y j)).det

/-- The raw real determinant density (88) on its rectangular grid. -/
def markedChainArrayDensity {N m : ℕ} (f g : Fin N → ℝ → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (y : Fin (m+1) → Fin N → ℝ) : ℝ :=
  (Matrix.of fun i j => f i (y 0 j)).det *
    (∏ a : Fin m, markedLinkDeterminant p a.val (y a.castSucc) (y a.succ)) *
      (Matrix.of fun i j => g i (y (Fin.last m) j)).det

private theorem finiteAndreiefChainIntegrand_markedTailArray {ι : Type*} {N : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (g : Fin N → ℝ → ℝ) (a d : ℕ)
    (x : Fin N → ℝ) (y : Fin d → Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ l i, y l i ∈ I.carrier) :
    InfiniteDyson.finiteAndreiefChainIntegrand (markedPhysicalTail I S level z p a d)
      (fun i u => (g i u : ℂ)) x (markedPhysicalTailArrayEquiv I S level z p N a d y) =
      (((∏ l : Fin d, markedLinkDeterminant (N := N) p (a + l.val)
          ((Fin.cons x y : Fin (d+1) → Fin N → ℝ) l.castSucc)
          ((Fin.cons x y : Fin (d+1) → Fin N → ℝ) l.succ)) *
        (Matrix.of fun i j => g i ((Fin.cons x y : Fin (d+1) → Fin N → ℝ) (Fin.last d) j)).det : ℝ) : ℂ) := by
  induction d generalizing a x with
  | zero =>
    simp only [markedPhysicalTail, InfiniteDyson.finiteAndreiefChainIntegrand,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.last_zero, Fin.cons_zero]
    exact (Complex.ofRealHom.map_det (Matrix.of fun i j => g i (x j))).symm
  | succ d ih =>
    change (Matrix.of fun i j => (markedPhysicalStep I S level z p a).kernel (x i) (y 0 j)).det *
      InfiniteDyson.finiteAndreiefChainIntegrand (markedPhysicalTail I S level z p (a+1) d)
        (fun i u => (g i u : ℂ)) (y 0)
        (markedPhysicalTailArrayEquiv I S level z p N (a+1) d (Fin.tail y)) = _
    simp only [markedPhysicalStep, hx, hy, and_self, ite_true]
    rw [ih (a+1) (y 0) (Fin.tail y) (hy 0) (fun l i => hy l.succ i)]
    have hdet : (Matrix.of fun i j => (p a (a+1) (x i) (y 0 j) : ℂ)).det =
        (markedLinkDeterminant p a x (y 0) : ℂ) :=
      (Complex.ofRealHom.map_det _).symm
    rw [hdet, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [Fin.prod_univ_succ]
    have hcons : Fin.cons (y 0) (Fin.tail y) = y := by
      exact Fin.cons_self_tail y
    simp only [hcons, Fin.cons_succ, Fin.cons_zero, Fin.val_zero, Fin.val_succ,
      Nat.add_zero, Fin.castSucc_zero, Fin.castSucc_succ]
    have ht (l : Fin d) : a + (l.val + 1) = a + 1 + l.val := by omega
    rw [← Fin.succ_last d]
    simp only [ht, Fin.tail, Fin.cons_succ, mul_assoc]

def markedFullArrayEquiv {ι : Type*} {N : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (m : ℕ) (f : Fin N → ℝ → ℝ) :
    (Fin (m+1) → Fin N → ℝ) ≃ᵐ InfiniteDyson.FiniteRowChain N
      (markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m).length :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin N → ℝ) 0).trans
    ((MeasurableEquiv.refl _).prodCongr (markedPhysicalTailArrayEquiv I S level z p N 0 m))

theorem measurePreserving_markedFullArrayEquiv {ι : Type*} {N : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (m : ℕ) (f : Fin N → ℝ → ℝ) :
    MeasurePreserving (markedFullArrayEquiv I S level z p m f)
      (Measure.pi fun l : Fin (m+1) => Measure.pi fun _ : Fin N =>
        markedScalarMeasure I S level z l.val)
      (InfiniteDyson.finiteRowChainMeasure N
        (markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m)) := by
  let μ (l : Fin (m+1)) := Measure.pi fun _ : Fin N => markedScalarMeasure I S level z l.val
  have hsplit := measurePreserving_piFinSuccAbove μ 0
  have hcomp := (MeasurePreserving.id (μ 0)).prod
    (measurePreserving_markedPhysicalTailArrayEquiv I S level z p N 0 m)
  simp only [μ, Fin.succAbove_zero, Fin.val_succ, Nat.zero_add] at hsplit hcomp
  exact hcomp.comp hsplit

theorem finiteAndreiefChainIntegrand_markedFullArray {ι : Type*} {N : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (m : ℕ) (f g : Fin N → ℝ → ℝ)
    (y : Fin (m+1) → Fin N → ℝ) (hy : ∀ l i, y l i ∈ I.carrier) :
    InfiniteDyson.finiteAndreiefChainIntegrand
      (markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m)
      (fun i u => (g i u : ℂ)) (fun i : Fin N => (i.val : ℝ))
      (markedFullArrayEquiv I S level z p m f y) =
        (markedChainArrayDensity f g p y : ℂ) := by
  change (Matrix.of fun i j => (markedInitialStep I S level z f).kernel i.val (y 0 j)).det *
    InfiniteDyson.finiteAndreiefChainIntegrand (markedPhysicalTail I S level z p 0 m)
      (fun i u => (g i u : ℂ)) (y 0)
      (markedPhysicalTailArrayEquiv I S level z p N 0 m (Fin.tail y)) = _
  rw [finiteAndreiefChainIntegrand_markedTailArray I S level z p g 0 m (y 0) (Fin.tail y)
    (hy 0) (fun l i => hy l.succ i)]
  simp only [markedInitialStep, hy, ite_true, markedInitialEvaluation_at_tag, Nat.zero_add,
    Fin.cons_self_tail]
  have hdet : (Matrix.of fun i j => (f i (y 0 j) : ℂ)).det =
      ((Matrix.of fun i j => f i (y 0 j)).det : ℂ) := (Complex.ofRealHom.map_det _).symm
  rw [hdet, ← Complex.ofReal_mul]
  simp only [markedChainArrayDensity, mul_assoc]

                                                                       
                                                                  
                                                                
theorem integral_markedChainArrayDensity_normalized {N m : ℕ} {ι : Type*}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (f g : Fin N → ℝ → ℝ)
    (hInt : InfiniteDyson.AndreiefChainIntegrable (fun i y => (g i y : ℂ))
      (markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m)) :
    let μ := Measure.pi fun l : Fin (m+1) => Measure.pi fun _ : Fin N =>
      markedScalarMeasure I S level z l.val
    Integrable (markedChainArrayDensity f g p (m := m)) μ ∧
      (∫ y, markedChainArrayDensity f g p y / (N.factorial : ℝ)^(m+1) ∂μ) =
        (Matrix.of fun i j => ∫ y, f i y * markedBackwardFold I p S level z m (g j) m y
          ∂markedScalarMeasure I S level z 0).det := by
  let L := markedInitialStep I S level z f :: markedPhysicalTail I S level z p 0 m
  let X : Fin N → ℝ := fun i => i.val
  let e := markedFullArrayEquiv I S level z p m f
  let F := InfiniteDyson.finiteAndreiefChainIntegrand L (fun i y => (g i y : ℂ)) X
  let μ := Measure.pi fun l : Fin (m+1) => Measure.pi fun _ : Fin N =>
    markedScalarMeasure I S level z l.val
  let A := Matrix.of fun i j => ∫ y, f i y * markedBackwardFold I p S level z m (g j) m y
    ∂markedScalarMeasure I S level z 0
  have he := measurePreserving_markedFullArrayEquiv I S level z p m f
  have hsupport : ∀ᵐ y ∂μ, ∀ l i, y l i ∈ I.carrier := by
    rw [ae_all_iff]
    intro l
    let ν := fun l : Fin (m+1) =>
      Measure.pi fun _ : Fin N => markedScalarMeasure I S level z l.val
    have hrow : ∀ᵐ u : Fin N → ℝ ∂ν l, ∀ i, u i ∈ I.carrier := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N =>
        markedScalarMeasure I S level z l.val) i).ae (ae_mem_markedScalarMeasure I S level z hz l.val)
    exact (Measure.quasiMeasurePreserving_eval ν l).ae hrow
  have hF : (fun y => F (e y)) =ᵐ[μ] fun y => (markedChainArrayDensity f g p y : ℂ) := by
    filter_upwards [hsupport] with y hy using
      finiteAndreiefChainIntegrand_markedFullArray I S level z p m f g y hy
  have hi : Integrable (fun y => F (e y)) μ :=
    he.integrable_comp_of_integrable (InfiniteDyson.AndreiefChainIntegrable.integrable_full hInt X)
  have hi' := hi.congr hF
  refine ⟨by simpa using hi'.re, ?_⟩
  have hlen : L.length = m + 1 := by
    simp only [L, List.length_cons, markedPhysicalTail_length]
  have h := InfiniteDyson.integral_finiteAndreiefChain_normalized L (fun i y => (g i y : ℂ)) hInt X
  change (∫ y, F y ∂InfiniteDyson.finiteRowChainMeasure N L) / (N.factorial : ℂ)^L.length =
    (Matrix.of fun i j => InfiniteDyson.scalarAndreiefChain L (fun y => (g i y : ℂ)) (X j)).det at h
  have htransport : (∫ y, F (e y) ∂μ) = ∫ y, F y ∂InfiniteDyson.finiteRowChainMeasure N L :=
    he.integral_comp' F
  rw [← htransport, integral_congr_ae hF, integral_complex_ofReal, hlen] at h
  have hMatrix : (Matrix.of fun i j =>
      InfiniteDyson.scalarAndreiefChain L (fun y => (g i y : ℂ)) (X j)) =
      (Complex.ofRealHom.mapMatrix A).transpose := by
    ext i j
    exact scalarAndreiefChain_markedInitial I S level z p hz m f (g i) j
  rw [hMatrix, Matrix.det_transpose, ← Complex.ofRealHom.map_det] at h
  change (∫ y, markedChainArrayDensity f g p y / (N.factorial : ℝ)^(m+1) ∂μ) = A.det
  apply Complex.ofReal_injective
  rw [integral_div, Complex.ofReal_div, Complex.ofReal_pow]
  simpa only [Complex.ofReal_natCast, Complex.ofRealHom_eq_coe] using h

/-- The literal real density on all labelled rows, divided by one
factorial per row and extended by zero outside the physical interval. -/
def physicalMarkedChainDensity {N m : ℕ} (I : Interval) (f g : Fin N → ℝ → ℝ)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (y : Fin (m+1) → Fin N → ℝ) : ℝ :=
  if ∀ l i, y l i ∈ I.carrier then markedChainArrayDensity f g p y / (N.factorial : ℝ)^(m+1)
  else 0

/-- Continuous Andréief on the actual flat marked measure. In particular the
all-marks integrability consumed by the factorial Fubini step follows from
the same chain L¹ condition used for contraction. -/
theorem integral_physicalMarkedChainDensity {N m k : ℕ}
    (I : Interval) (S : Finset (Fin k)) (level : Fin k → Fin (m+1)) (z : Fin k → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier)
    (p : ℕ → ℕ → ℝ → ℝ → ℝ) (f g : Fin N → ℝ → ℝ)
    (hInt : InfiniteDyson.AndreiefChainIntegrable (fun i y => (g i y : ℂ))
      (markedInitialStep I S (fun i => (level i).val) z f ::
        markedPhysicalTail I S (fun i => (level i).val) z p 0 m)) :
    let μ := InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
      (InfiniteDyson.markedDysonSlotMark level z) S
    let ρ := fun y : (Fin (m+1) × Fin N) → ℝ =>
      physicalMarkedChainDensity I f g p (fun l i => y (l, i))
    Integrable ρ μ ∧ (∫ y, ρ y ∂μ) =
      (Matrix.of fun i j => ∫ y, f i y *
        markedBackwardFold I p S (fun i => (level i).val) z m (g j) m y
        ∂markedScalarMeasure I S (fun i => (level i).val) z 0).det := by
  let μ := InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
    (InfiniteDyson.markedDysonSlotMark (n := N) level z) S
  let A : Set ((Fin (m+1) × Fin N) → ℝ) := univ.pi fun _ => I.carrier
  let e := MeasurableEquiv.curry (Fin (m+1)) (Fin N) ℝ
  let G (y : Fin (m+1) → Fin N → ℝ) :=
    markedChainArrayDensity f g p y / (N.factorial : ℝ)^(m+1)
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _ => I.measurableSet_carrier)
  have he := measurePreserving_physicalMarkedCurry (n := N) I S level z hz
  have h := integral_markedChainArrayDensity_normalized I S (fun i => (level i).val) z hz p f g hInt
  have hρ : (fun y : (Fin (m+1) × Fin N) → ℝ =>
      physicalMarkedChainDensity I f g p (fun l i => y (l, i))) = A.indicator (G ∘ e) := by
    funext y
    have hm : y ∈ A ↔ ∀ l i, y (l, i) ∈ I.carrier := by
      simp only [A, mem_pi, mem_univ, forall_const, Prod.forall]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      simp only [physicalMarkedChainDensity, ite_eq_left (hm.mp hy)]
      rfl
    · rw [indicator_of_notMem hy]
      simp only [physicalMarkedChainDensity, ite_eq_right (mt hm.mpr hy)]
  change Integrable _ μ ∧ _ = _
  rw [hρ]
  refine ⟨?_, ?_⟩
  · apply (integrable_indicator_iff hA).2
    exact he.integrable_comp_of_integrable (h.1.div_const _)
  · rw [integral_indicator hA]
    exact (he.integral_comp' G).trans h.2

#print axioms integral_markedChainArrayDensity_normalized
#print axioms integral_physicalMarkedChainDensity

end
end ExactSolIPS
