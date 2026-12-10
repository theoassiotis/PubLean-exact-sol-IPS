import ExactSolIPS.GrowingAndreief
import ExactSolIPS.ReflectedArrayMarginal
import ExactSolIPS.ReflectedVirtualRow
import MarkedPairingConsumer
import InfiniteDyson.FiniteMarkedAssignmentFubini

open MeasureTheory Set
open scoped BigOperators Classical Matrix Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Pair the virtual source born at b against the marked continuation.
Only marks at or after its birth can enter the update. -/
theorem integral_birth_markedContinuation {ι : Type*} (I : Interval)
    (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) (S : Finset ι)
    (level : ι → ℕ) (z c u : ι → ℝ) (b : ℕ) (f : ℝ → ℝ)
    (hrec : ∀ i ∈ S, c i = markedContinuation P p S level z c (level i) (z i))
    (g : ℝ) (hbase : IntegrableOn (fun y => f y * P b y) I.carrier volume ∧
      (∫ y in I.carrier, f y * P b y) = g)
    (hforward : ∀ i ∈ S, b < level i →
      IntegrableOn (fun y => f y * p b (level i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, f y * p b (level i) y (z i)) = u i)
    (hnow : ∀ i ∈ S, level i = b → f (z i) = u i) :
    let F (y : ℝ) := f y * markedContinuation P p S level z c b y
    Integrable F (markedScalarMeasure I S level z b) ∧
      (∫ y, F y ∂markedScalarMeasure I S level z b) =
        g + ∑ i ∈ S.filter (fun i => b ≤ level i), u i * c i := by
  let T := S.filter (fun i => b ≤ level i)
  let lev := fun i => level i - b
  let P' := fun a => P (b + a)
  let p' := fun a d => p (b + a) (b + d)
  have hfilter (a : ℕ) : T.filter (fun i => a < lev i) = S.filter (fun i => b + a < level i) := by
    ext i
    by_cases hi : i ∈ S <;> simp [T, lev, hi]
    omega
  have hcont (a : ℕ) (y : ℝ) : markedContinuation P' p' T lev z c a y =
      markedContinuation P p S level z c (b + a) y := by
    simp only [markedContinuation, hfilter, P', p']
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [show b + lev i = level i by dsimp [lev]; omega]
  have hμ : markedScalarMeasure I T lev z 0 = markedScalarMeasure I S level z b := by
    have hT : T.filter (fun i => lev i = 0) = S.filter (fun i => level i = b) := by
      ext i
      by_cases hi : i ∈ S <;> simp [T, lev, hi]
      omega
    simp only [markedScalarMeasure, hT]
  have hr (i : ι) (hi : i ∈ T) :
      c i = markedContinuation P' p' T lev z c (lev i) (z i) := by
    have hh := Finset.mem_filter.mp hi
    rw [hcont, show b + lev i = level i by dsimp [lev]; omega]
    exact hrec i hh.1
  have hf (i : ι) (hi : i ∈ T) (hl : 0 < lev i) :
      IntegrableOn (fun y => f y * p' 0 (lev i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, f y * p' 0 (lev i) y (z i)) = u i := by
    have hh := Finset.mem_filter.mp hi
    dsimp only [lev] at hl
    simpa only [p', add_zero, show b + lev i = level i by dsimp [lev]; omega] using hforward i hh.1 (by omega)
  have h0 (i : ι) (hi : i ∈ T) (hl : lev i = 0) : f (z i) = u i := by
    have hh := Finset.mem_filter.mp hi
    dsimp only [lev] at hl
    exact hnow i hh.1 (by omega)
  simpa only [hcont, add_zero, hμ] using integral_initial_markedContinuation I P' p' T lev z c u f
    hr g (by simpa only [P', add_zero] using hbase) hf h0

/-- The scalar pairing of the source born at i+1 can be computed at its birth,
by moving one link at a time across the marked product integral. -/
theorem growingVirtualFunctions_pairing_at_birth (μ : ℕ → Measure ℝ) [∀ n, SigmaFinite (μ n)]
    (K : ℕ → ℝ → ℝ → ℝ) (v H : ℕ → ℝ → ℝ) (N : ℕ)
    (hback : ∀ r < N, ∀ᵐ x ∂μ r, H r x = ∫ y, K r x y * H (r + 1) y ∂μ (r + 1))
    (hswap : ∀ r < N, ∀ i : Fin r, Integrable (fun z : ℝ × ℝ =>
      growingVirtualFunctions μ K v r i z.1 * K r z.1 z.2 * H (r + 1) z.2) ((μ r).prod (μ (r + 1)))) :
    ∀ n ≤ N, ∀ i : Fin n,
      (∫ y, growingVirtualFunctions μ K v n i y * H n y ∂μ n) =
        ∫ y, v i.val y * H (i.val + 1) y ∂μ (i.val + 1) := by
  intro n
  induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ih =>
    intro hn i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [growingVirtualFunctions]
    · let f := growingVirtualFunctions μ K v n j
      have h := integral_integral_swap (μ := μ n) (ν := μ (n + 1))
        (f := fun x y : ℝ => f x * K n x y * H (n + 1) y) (hswap n (by omega) j)
      simp only [growingVirtualFunctions, Fin.lastCases_castSucc, Fin.val_castSucc]
      calc
        _ = ∫ y, ∫ x, f x * K n x y * H (n + 1) y ∂μ n ∂μ (n + 1) := by
          simp only [integral_mul_const]; rfl
        _ = ∫ x, ∫ y, f x * K n x y * H (n + 1) y ∂μ (n + 1) ∂μ n := h.symm
        _ = ∫ x, f x * H n x ∂μ n := by
          apply integral_congr_ae
          filter_upwards [hback n (by omega)] with x hx
          rw [hx]
          simp only [mul_assoc, integral_const_mul]
        _ = _ := ih (by omega) j

                                                                         
                                                                   
theorem det_growing_marked_update {N m k : ℕ} (level : Fin k → Fin m)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsUnit G.det)
    (U : Matrix (Fin N) (Fin k) ℝ) (V : Matrix (Fin k) (Fin N) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hW : ∀ a b, ¬ level a < level b → W a b = 0) :
    let D := Matrix.diagonal d
    (G + (U * D) * ((1 - W * D)⁻¹ * V)).det =
      G.det * (1 + D * (V * (G⁻¹ * U) - W)).det := by
  let D := Matrix.diagonal d
  have hmat : G + (U * D) * ((1 - W * D)⁻¹ * V) =
      G * (1 + ((G⁻¹ * U) * D) * ((1 - W * D)⁻¹ * V)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G,
      Matrix.mul_nonsing_inv_cancel_left _ _ hG]
  change (G + (U * D) * ((1 - W * D)⁻¹ * V)).det = _
  rw [hmat, Matrix.det_mul, markedBackwardResolvent_det_eq level _ _ W d hW,
    InfiniteDyson.det_marked_pairing_eq_extended level _ V W d hW]


/-- The unmarked scalar propagation and integrability used in the growing
marked calculation. The terminal Gram G is arbitrary. The virtual-row evaluations
U are zero before birth, equal to v at birth, and given by forward convolution after it. -/
structure GrowingMarkedScalarData {N k : ℕ} (I : Interval) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (P : ℕ → Fin N → ℝ → ℝ) (S : Finset (Fin k))
    (level : Fin k → Fin (N + 1)) (z : Fin k → ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin k) ℝ) : Prop where
  back : ∀ j a, a < N → ∀ x ∈ I.carrier,
    IntegrableOn (fun y => p a (a+1) x y * P (a+1) j y) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * P (a+1) j y) = P a j x
  link : ∀ a < N, ∀ x ∈ I.carrier, ∀ b ∈ S, a+1 < (level b).val →
    IntegrableOn (fun y => p a (a+1) x y * p (a+1) (level b).val y (z b)) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * p (a+1) (level b).val y (z b)) = p a (level b).val x (z b)
  birthPair : ∀ i j : Fin N, IntegrableOn (fun y => v i.val y * P (i.val+1) j y) I.carrier volume ∧
    (∫ y in I.carrier, v i.val y * P (i.val+1) j y) = G i j
  forward : ∀ i : Fin N, ∀ b ∈ S, i.val+1 < (level b).val →
    IntegrableOn (fun y => v i.val y * p (i.val+1) (level b).val y (z b)) I.carrier volume ∧
      (∫ y in I.carrier, v i.val y * p (i.val+1) (level b).val y (z b)) = U i b
  atBirth : ∀ i : Fin N, ∀ b ∈ S, (level b).val = i.val+1 → v i.val (z b) = U i b
  beforeBirth : ∀ i : Fin N, ∀ b ∈ S, (level b).val < i.val+1 → U i b = 0

/-- Each scalar Fubini swap used to move a terminal pairing down to the virtual birth row. -/
def GrowingMarkedSwap {N k : ℕ} (I : Interval) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (P : ℕ → Fin N → ℝ → ℝ) (S : Finset (Fin k))
    (level : Fin k → Fin (N + 1)) (z : Fin k → ℝ) : Prop :=
  let lev := fun a => (level a).val
  let μ := markedScalarMeasure I S lev z
  let K := fun r => p r (r+1)
  ∀ j r, r < N → ∀ i : Fin r, Integrable (fun xy : ℝ × ℝ =>
    growingVirtualFunctions μ K v r i xy.1 * K r xy.1 xy.2 *
      markedBackwardFold I p S lev z N (P N j) (N-(r+1)) xy.2) ((μ r).prod (μ (r+1)))

/-- The actual endpoint matrix of the growing marked chain, after contracting
from all its birth levels, is the finite resolvent update of G. -/
theorem growingMarkedGram_eq {N k : ℕ} (I : Interval) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (P : ℕ → Fin N → ℝ → ℝ) (S : Finset (Fin k))
    (level : Fin k → Fin (N + 1)) (z : Fin k → ℝ) (hz : ∀ a ∈ S, z a ∈ I.carrier)
    (G : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin k) ℝ)
    (hData : GrowingMarkedScalarData I p v P S level z G U) (hSwap : GrowingMarkedSwap I p v P S level z) :
    let lev := fun a => (level a).val
    let μ := markedScalarMeasure I S lev z
    let K := fun r => p r (r+1)
    let D := Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0)
    let V := Matrix.of fun a j => P (lev a) j (z a)
    let W := markedForwardMatrix p level z
    (Matrix.of fun i j => ∫ y, growingVirtualFunctions μ K v N i y * P N j y ∂μ N) =
      G + (U * D) * ((1 - W * D)⁻¹ * V) := by
  let lev := fun a => (level a).val
  let μ := markedScalarMeasure I S lev z
  let K := fun r => p r (r+1)
  let D := Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0)
  let V := Matrix.of fun a j => P (lev a) j (z a)
  let W := markedForwardMatrix p level z
  let R := (1 - W * D)⁻¹ * V
  change (Matrix.of fun i j => ∫ y, growingVirtualFunctions μ K v N i y * P N j y ∂μ N) = G + (U * D) * R
  ext i j
  let H := fun a => markedBackwardFold I p S lev z N (P N j) (N-a)
  have hHN : H N = P N j := by simp [H, markedBackwardFold]
  have hb (r : ℕ) (hr : r < N) : ∀ᵐ x ∂μ r, H r x = ∫ y, K r x y * H (r + 1) y ∂μ (r + 1) := by
    filter_upwards with x
    dsimp only [H, K, μ]
    rw [show N-r = (N-(r+1))+1 by omega, markedBackwardFold,
      show N - (N - (r + 1)) = r + 1 by omega, Nat.add_sub_cancel]
  have hi := growingVirtualFunctions_pairing_at_birth μ K v H N hb (hSwap j) N le_rfl i
  let b := i.val + 1
  have hbN : b ≤ N := i.isLt
  have hrec := markedContinuation_resolvent P p S level z j
  have hcont : H b =ᵐ[μ b] markedContinuation (fun a => P a j) p S lev z (fun a => R a j) b := by
    filter_upwards [ae_mem_markedScalarMeasure I S lev z hz b] with y hy
    have h := markedBackwardFold_eq_continuation I (fun a => P a j) p S lev z
      (fun a => R a j) N hz (fun a _ => Nat.le_of_lt_succ (level a).isLt)
      hrec (hData.back j) hData.link (N-b) (Nat.sub_le _ _) y hy
    simpa only [Nat.sub_sub_self hbN] using h
  have hbirth := (integral_birth_markedContinuation I (fun a => P a j) p S lev z (fun a => R a j)
    (U i) b (v i.val) hrec (G i j) (hData.birthPair i j) (hData.forward i) (hData.atBirth i)).2
  rw [Matrix.of_apply, ← hHN, hi]
  calc
    _ = ∫ y, v i.val y * markedContinuation (fun a => P a j) p S lev z (fun a => R a j) b y ∂μ b :=
      integral_congr_ae (Filter.EventuallyEq.rfl.mul hcont)
    _ = G i j + ∑ a ∈ S.filter (fun a => b ≤ lev a), U i a * R a j := hbirth
    _ = _ := by
      rw [Matrix.add_apply, Matrix.mul_apply]
      congr 1
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by
        rw [Matrix.mul_diagonal]; simp [ha])]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Matrix.mul_diagonal]
      simp only [ite_eq_left ha, mul_one]
      by_cases he : b ≤ lev a
      · simp [he]
      · simp [he, hData.beforeBirth i a ha (show lev a < b from lt_of_not_ge he)]

/-- The signed growing-array partition with atomic marks is the unmarked Gram
determinant times the extended determinant at the selected sites. The factorials
come from the product of unsorted physical rows. -/
theorem integral_growingMarkedPartition {N k : ℕ} (I : Interval) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (P : ℕ → Fin N → ℝ → ℝ) (S : Finset (Fin k))
    (level : Fin k → Fin (N + 1)) (z : Fin k → ℝ) (hz : ∀ a ∈ S, z a ∈ I.carrier)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsUnit G.det) (U : Matrix (Fin N) (Fin k) ℝ)
    (hData : GrowingMarkedScalarData I p v P S level z G U) (hSwap : GrowingMarkedSwap I p v P S level z) :
    let lev := fun a => (level a).val
    let μ := markedScalarMeasure I S lev z
    let K := fun r => p r (r+1)
    let D := Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0)
    let V := Matrix.of fun a j => P (lev a) j (z a)
    let W := markedForwardMatrix p level z
    (∀ r < N, ∀ i : Fin r, ∀ y, Integrable (fun x => growingVirtualFunctions μ K v r i x * K r x y) (μ r)) →
    (∀ i j, Integrable (fun x => growingVirtualFunctions μ K v N i x * P N j x) (μ N)) →
    HasIntegrableGrowingPrefixes μ K v N →
    Integrable (growingChainDensity K v N (P N))
      ((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N)) →
    (∫ h, growingChainDensity K v N (P N) h
      ∂((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N))) =
      (∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)) *
        (G.det * (1 + D * (V * (G⁻¹ * U) - W)).det) := by
  dsimp only
  intro hpair hend hprefix hjoint
  rw [integral_growingChainDensity_eq_gram _ _ _ _ _ hpair hend hprefix hjoint,
    growingMarkedGram_eq I p v P S level z hz G U hData hSwap]
  rw [det_growing_marked_update level G hG U _ _ _]
  intro a b h
  simp [markedForwardMatrix, h]


/-- An unweighted virtual source integrates an ordinary k+1-fold link to the
actual cutoff virtual function of the same order. -/
theorem integral_link_from_virtual {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    (q : ℕ) (z : ℝ) (hz : z ∈ I.carrier) :
    IntegrableOn (fun y => leftIntegralKernel (q+1) y z) I.carrier volume ∧
      (∫ y in I.carrier, leftIntegralKernel (q+1) y z) = finiteVirtualRow I B (q+1) z := by
  have hzB : z < B := EReal.coe_lt_coe_iff.mp (hUpper ▸ hz.2)
  let f (y : ℝ) := (y-z)^q / (q.factorial : ℝ)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hfun : (fun y => leftIntegralKernel (q+1) y z) = (Ioi z).indicator f := by
    funext y
    by_cases h : z < y <;> simp [leftIntegralKernel, f, h]
  have hset : Ioi z ∩ I.carrier = Ioo z B := by
    ext y
    constructor
    · exact fun h => ⟨h.1, EReal.coe_lt_coe_iff.mp (hUpper ▸ h.2.2)⟩
    · exact fun h => ⟨h.1, hz.1.trans (EReal.coe_lt_coe h.1), hUpper ▸ EReal.coe_lt_coe h.2⟩
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, hset, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hset]
  refine ⟨(hcont.intervalIntegrable (μ := volume) z B).1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [finiteVirtualRow_eq_pow (hUpper ▸ le_rfl) _ hz hzB.le]
  exact integral_Ioo_shifted_power z B hzB q

/-- The unmarked birth pairing is the genuine top Gram pairing. Absolute
Fubini follows from the full-domain polynomial moments of the terminal function. -/
theorem integral_finiteUpper_leftIntegral {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    (f : ℝ → ℝ) (hf : PolynomialWeightIntegrable I f) (q : ℕ) :
    IntegrableOn (leftIntegral I q f) I.carrier volume ∧
      (∫ y in I.carrier, leftIntegral I q f y) =
        ∫ y in I.carrier, finiteVirtualRow I B q y * f y := by
  cases q with
  | zero =>
    refine ⟨?_, by simp [leftIntegral, finiteVirtualRow]⟩
    change IntegrableOn f I.carrier volume
    simpa using hf 0
  | succ q =>
    let μ := volume.restrict I.carrier
    let F := fun zy : ℝ × ℝ => leftIntegralKernel (q+1) zy.2 zy.1 * f zy.1
    have hm : AEStronglyMeasurable f μ := by simpa [μ] using (hf 0).aestronglyMeasurable
    have hM : AEStronglyMeasurable F (μ.prod μ) :=
      ((measurable_leftIntegralKernel _).comp measurable_swap).aestronglyMeasurable.mul hm.comp_fst
    have hv := hf.polynomial_mul (qPolynomial (fun _ => B) 0 (q+1))
    have hJ : Integrable F (μ.prod μ) := by
      apply (integrable_prod_iff hM).mpr
      constructor
      · filter_upwards [ae_restrict_mem I.measurableSet_carrier] with z hz
        exact ((integral_link_from_virtual hUpper q z hz).1).mul_const (f z)
      · apply hv.norm.congr
        filter_upwards [ae_restrict_mem I.measurableSet_carrier] with z hz
        have he (y : ℝ) : ‖F (z,y)‖ = leftIntegralKernel (q+1) y z * ‖f z‖ := by
          simp [F, norm_mul, Real.norm_of_nonneg (leftIntegralKernel_nonnegative _ _ _)]
        simp only [he, integral_mul_const, μ, (integral_link_from_virtual hUpper q z hz).2]
        have hzB : z < B := EReal.coe_lt_coe_iff.mp (hUpper ▸ hz.2)
        rw [finiteVirtualRow_eq_qPolynomial (hUpper ▸ le_rfl) _ hz hzB.le, norm_mul]
        rw [Real.norm_of_nonneg (show 0 ≤ (qPolynomial (fun _ => B) 0 (q+1)).eval z by
          rw [eval_qPolynomial_of_coincident _ _ _ B z (by simp)]
          positivity)]
    have hLeft : (fun y : ℝ => ∫ z, F (z,y) ∂μ) = leftIntegral I (q+1) f := by
      funext y
      simp [F, μ, leftIntegral]
    refine ⟨hLeft ▸ hJ.integral_prod_right, ?_⟩
    change (∫ y, leftIntegral I (q+1) f y ∂μ) = _
    rw [← hLeft, ← integral_integral_swap (f := fun z y => F (z,y)) hJ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with z hz
    simp only [F, μ, integral_mul_const, (integral_link_from_virtual hUpper q z hz).2]

/-- The reflected scalar data for the full finite-upper state interval.
Top Gram rows here follow order of birth, which reverses the degree order. -/
theorem finiteUpper_growingMarkedScalarData {N k : ℕ} {I : Interval} {B : ℝ}
    (hUpper : I.upper = (B : EReal)) (f : Fin N → ℝ → ℝ)
    (hf : ∀ j, PolynomialWeightIntegrable I (f j)) (S : Finset (Fin k))
    (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) (hz : ∀ a ∈ S, z a ∈ I.carrier) :
    let p := fun a b => leftIntegralKernel (b - a)
    let P := fun a j => leftIntegral I (N-a) (f j)
    let G := virtualRowGram (volume.restrict I.carrier) (fun i => finiteVirtualRow I B (N-(i.val+1))) f
    let U := Matrix.of fun i a => if i.val+1 ≤ (level a).val then
      finiteVirtualRow I B ((level a).val-(i.val+1)) (z a) else 0
    GrowingMarkedScalarData I p (fun _ _ => 1) P S level z G U := by
  dsimp only
  constructor
  · intro j a ha x hx
    have hq : (a+1)-a = 1 := by omega
    let q := N-(a+1)
    have hr : N-a = q+1 := by dsimp [q]; omega
    rw [hq, hr]
    change IntegrableOn (fun y => leftIntegralKernel 1 x y * leftIntegral I q (f j) y) I.carrier volume ∧ _
    have he : (fun y => leftIntegralKernel 1 x y * leftIntegral I q (f j) y) =
        (Iio x).indicator (leftIntegral I q (f j)) := by
      funext y; by_cases h : y < x <;> simp [leftIntegralKernel, h]
    constructor
    · rw [he]
      exact (integral_finiteUpper_leftIntegral hUpper _ (hf j) q).1.indicator measurableSet_Iio
    · change leftIntegral I 1 (leftIntegral I q (f j)) x = leftIntegral I (q+1) (f j) x
      cases q with
      | zero => simp [leftIntegral]
      | succ q => exact ((hf j).leftIntegral_succ_comp q x hx).symm
  · intro a ha x hx i hi hl
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (level i).val - (a+1) = q+1 := ⟨(level i).val - (a+1) - 1, by omega⟩
    rw [show (a+1)-a = 1 by omega, hq, show (level i).val - a = q+2 by omega]
    have he : (fun y => leftIntegralKernel 1 x y * leftIntegralKernel (q+1) y (z i)) =
        leftPrimitiveTriangle (q+1) x (z i) := by
      funext y; by_cases h : y < x <;> simp [leftPrimitiveTriangle, leftIntegralKernel, h]
    rw [he]
    exact ⟨integrableOn_leftPrimitiveTriangle I q x (z i) hx (hz i hi),
      integral_leftPrimitiveTriangle I q x (z i) hx (hz i hi)⟩
  · intro i j
    simpa [virtualRowGram] using integral_finiteUpper_leftIntegral hUpper (f j) (hf j) (N-(i.val+1))
  · intro i a ha hb
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (level a).val - (i.val+1) = q+1 :=
      ⟨(level a).val - (i.val+1)-1, by omega⟩
    simpa only [one_mul, Matrix.of_apply, ite_eq_left hb.le, hq] using
      integral_link_from_virtual hUpper q (z a) (hz a ha)
  · intro i a _ h; simp [h, finiteVirtualRow]
  · intro i a _ h
    rw [Matrix.of_apply, ite_eq_right (not_le.mpr h)]


/-- Degree-ordered top Gram and the two sets of propagated evaluations on a finite window. -/
def reflectedCutoffGram {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (x : Fin N → ℝ) (t B : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val)
    (reflectedTerminalByDegree p x t)

def reflectedCutoffVirtualMarks {N k : ℕ} (I : Interval) (B : ℝ) (level : Fin k → Fin N) (z : Fin k → ℝ) :
    Matrix (Fin N) (Fin k) ℝ :=
  Matrix.of fun i a => embeddedFiniteVirtualRow I B N (N - ((level a).val+1)) (z a) i

def reflectedCutoffTerminalMarks {I : Interval} {C : Coefficients} {N k : ℕ}
    (p : LevelTransitions I C N) (x : Fin N → ℝ) (t B : ℝ) (level : Fin k → Fin N) (z : Fin k → ℝ) :
    Matrix (Fin k) (Fin N) ℝ := Matrix.of fun a i =>
  leftIntegral (I.clipAbove B) (N-((level a).val+1)) (reflectedTerminalByDegree p x t i) (z a)

private theorem finiteVirtualRow_clipAbove (I : Interval) (B : ℝ) (d : ℕ) :
    finiteVirtualRow (I.clipAbove B) B d = finiteVirtualRow I B d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext y
    simp only [finiteVirtualRow, Interval.clipAbove_carrier, inter_assoc, inter_self, ih]

/-- The concrete reflected data in the growing-chain birth order. Reversing both
top indices preserves the Gram determinant. The physical observation rank is 1+level. -/
theorem reflectedCutoff_growingMarkedScalarData {I : Interval} {C : Coefficients} {N k : ℕ}
    {B : ℝ} (hB : (B : EReal) ≤ I.upper) (p : LevelTransitions I C N) (x : Fin N → ℝ) (t : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (S : Finset (Fin k)) (level : Fin k → Fin N) (z : Fin k → ℝ)
    (hz : ∀ a ∈ S, z a ∈ I.carrier ∩ Iio B) :
    let J := I.clipAbove B
    let K := fun a b => leftIntegralKernel (b-a)
    let P := fun a (i : Fin N) => leftIntegral J (N-a) (reflectedTerminalByDegree p x t i.rev)
    let G := (reflectedCutoffGram p x t B).submatrix Fin.revPerm Fin.revPerm
    let U := (reflectedCutoffVirtualMarks I B level z).submatrix Fin.revPerm id
    GrowingMarkedScalarData J K (fun _ _ => 1) P S (fun a => (level a).succ) z G U := by
  let J := I.clipAbove B
  let f := fun i : Fin N => reflectedTerminalByDegree p x t i.rev
  have hu : J.upper = (B : EReal) := min_eq_right hB
  have hm (i : Fin N) : PolynomialWeightIntegrable J (f i) := by
    intro d
    rw [show J.carrier = I.carrier ∩ Iio B from I.clipAbove_carrier B]
    exact (hMom i.rev d).mono_set inter_subset_left
  have h := finiteUpper_growingMarkedScalarData hu f hm S (fun a => (level a).succ) z
    (fun a ha => (I.clipAbove_carrier B) ▸ hz a ha)
  dsimp only at h ⊢
  have hG : virtualRowGram (volume.restrict J.carrier) (fun i : Fin N => finiteVirtualRow J B (N-(i.val+1))) f =
      (reflectedCutoffGram p x t B).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    dsimp only [virtualRowGram, Matrix.of_apply, Matrix.submatrix, reflectedCutoffGram, f, Fin.revPerm_apply]
    rw [show J.carrier = I.carrier ∩ Iio B from I.clipAbove_carrier B, finiteVirtualRow_clipAbove I B]
    rfl
  have hU : (Matrix.of fun (i : Fin N) a => if i.val+1 ≤ ((level a).succ).val then
      finiteVirtualRow J B (((level a).succ).val-(i.val+1)) (z a) else 0) =
      (reflectedCutoffVirtualMarks I B level z).submatrix Fin.revPerm id := by
    ext i a
    simp only [Matrix.of_apply, Matrix.submatrix, reflectedCutoffVirtualMarks, embeddedFiniteVirtualRow,
      id_eq, Fin.val_succ, Fin.revPerm_apply, Fin.val_rev, J, finiteVirtualRow_clipAbove I B]
    have hi := i.isLt
    have ha := (level a).isLt
    have he : (i.val + 1 ≤ (level a).val + 1) ↔ N - ((level a).val+1) ≤ N - (i.val+1) := by omega
    simp only [← he, show N - (i.val+1) - (N - ((level a).val+1)) = (level a).val + 1 - (i.val+1) by omega]
  rwa [hG, hU] at h

/-- The marked extended matrix is exactly the finite-window kernel in the
source order of its physical arguments; there is no transpose on the free term. -/
theorem reflectedCutoff_markedExtended_eq {I : Interval} {C : Coefficients} {N k : ℕ}
    (p : LevelTransitions I C N) (x : Fin N → ℝ) (t B : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier ∩ Iio B) :
    let G := (reflectedCutoffGram p x t B).submatrix Fin.revPerm Fin.revPerm
    let U := (reflectedCutoffVirtualMarks I B level z).submatrix Fin.revPerm id
    let V := (reflectedCutoffTerminalMarks p x t B level z).submatrix id Fin.revPerm
    let W := markedForwardMatrix (fun a b => leftIntegralKernel (b-a)) (fun a => (level a).succ) z
    V * (G⁻¹ * U) - W = Matrix.of fun a b => finiteReflectedGramKernel p x t B (level a, z a) (level b, z b) := by
  dsimp only
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  ext a b
  rw [Matrix.sub_apply, Matrix.of_apply, finiteReflectedGramKernel_eq_physical p x t B hMom _ _ (hz a) (hz b)]
  have hV (i : Fin N) : reflectedCutoffTerminalMarks p x t B level z a i =
      reflectedPsi58 p x t ((level a).val + 1) (N-i.val) (z a) := by
    unfold reflectedCutoffTerminalMarks
    rw [Matrix.of_apply, leftIntegral_clipAbove I B _ _ (hz a).2.le]
    simp [reflectedTerminalByDegree, reflectedPsi58, leftIntegral]
  have hW : markedForwardMatrix (fun a b => leftIntegralKernel (b-a)) (fun a => (level a).succ) z a b =
      -freeKernel (level a) (level b) (z a) (z b) := by
    by_cases h : level a < level b <;> simp [markedForwardMatrix, freeKernel, h]
  rw [hW, sub_neg_eq_add, add_comm, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hV]
  rfl


/-- The literal integral of the marked finite-cutoff growing array equals its
general-Gram partition formula with the concrete reflected kernel at the marks. -/
theorem integral_reflectedCutoffMarkedPartition {I : Interval} {C : Coefficients} {N k : ℕ}
    {B : ℝ} (hB : (B : EReal) ≤ I.upper) (p : LevelTransitions I C N) (x : Fin N → ℝ) (t : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (S : Finset (Fin k)) (level : Fin k → Fin N) (z : Fin k → ℝ)
    (hz : ∀ a, z a ∈ I.carrier ∩ Iio B) (hG : IsUnit (reflectedCutoffGram p x t B).det) :
    let J := I.clipAbove B
    let lev := fun a => (level a).succ
    let μ := markedScalarMeasure J S (fun a => (lev a).val) z
    let K := fun (_ : ℕ) => leftIntegralKernel 1
    let v := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)
    let P := fun a (i : Fin N) => leftIntegral J (N-a) (reflectedTerminalByDegree p x t i.rev)
    let D := Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0)
    GrowingMarkedSwap J (fun a b => leftIntegralKernel (b-a)) v P S lev z →
    (∀ r < N, ∀ i : Fin r, ∀ y, Integrable (fun u => growingVirtualFunctions μ K v r i u * K r u y) (μ r)) →
    (∀ i j, Integrable (fun u => growingVirtualFunctions μ K v N i u * P N j u) (μ N)) →
    HasIntegrableGrowingPrefixes μ K v N →
    Integrable (growingChainDensity K v N (P N))
      ((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N)) →
    (∫ h, growingChainDensity K v N (P N) h
      ∂((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N))) =
      (∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)) *
        ((reflectedCutoffGram p x t B).det * (1 + D *
          Matrix.of (fun a b => finiteReflectedGramKernel p x t B (level a, z a) (level b, z b))).det) := by
  dsimp only
  intro hSwap hPair hEnd hPrefix hJoint
  let J := I.clipAbove B
  let lev := fun a => (level a).succ
  let K := fun a b => leftIntegralKernel (b-a)
  let v := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)
  let P := fun a (i : Fin N) => leftIntegral J (N-a) (reflectedTerminalByDegree p x t i.rev)
  let G := (reflectedCutoffGram p x t B).submatrix Fin.revPerm Fin.revPerm
  let U := (reflectedCutoffVirtualMarks I B level z).submatrix Fin.revPerm id
  have hK : (fun a : ℕ => K a (a+1)) = fun _ => leftIntegralKernel 1 := by
    funext a; rw [show K a (a+1) = leftIntegralKernel ((a+1)-a) by rfl]; simp
  have hd : G.det = (reflectedCutoffGram p x t B).det := Matrix.det_submatrix_equiv_self _ _
  have hData := reflectedCutoff_growingMarkedScalarData hB p x t hMom S level z (fun a _ => hz a)
  have h := integral_growingMarkedPartition J K v P S lev z
    (fun a _ => (I.clipAbove_carrier B) ▸ hz a) G (hd ▸ hG) U hData hSwap
  dsimp only at h
  rw [hK] at h
  have hval := h (by simpa only [K, Nat.add_sub_cancel_left] using hPair) hEnd hPrefix hJoint
  rw [hd] at hval
  exact hval.trans (by rw [← reflectedCutoff_markedExtended_eq p x t B hMom level z hz]; rfl)


private theorem norm_unit_link_le (x y : ℝ) : ‖leftIntegralKernel 1 x y‖ ≤ 1 := by
  by_cases h : y < x <;> simp [leftIntegralKernel, h]

/-- On a finite reference window the marked propagated virtual rows are measurable and bounded. -/
private theorem growingVirtualFunctions_bounded (μ : ℕ → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)]
    (n : ℕ) (i : Fin n) :
    let F := growingVirtualFunctions μ (fun _ => leftIntegralKernel 1) (fun _ _ => 1) n i
    Measurable F ∧ ∃ c : ℝ, ∀ y, ‖F y‖ ≤ c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [growingVirtualFunctions, measurable_const]
      exact ⟨1, le_rfl⟩
    · let F := growingVirtualFunctions μ (fun _ => leftIntegralKernel 1) (fun _ _ => 1) n j
      obtain ⟨hm, c, hc⟩ := ih j
      have hF : Measurable (fun w : ℝ × ℝ => F w.1 * leftIntegralKernel 1 w.1 w.2) :=
        (hm.comp measurable_fst).mul (measurable_leftIntegralKernel _)
      simp only [growingVirtualFunctions, Fin.lastCases_castSucc]
      refine ⟨hF.stronglyMeasurable.integral_prod_left'.measurable, c * (μ n).real univ, fun y => ?_⟩
      apply norm_integral_le_of_norm_le_const
      filter_upwards with z
      exact (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (norm_unit_link_le _ _)).trans (hc z))

private theorem finite_markedBackwardFold_integrable {N k : ℕ} (J : Interval)
    (S : Finset (Fin k)) (lev : Fin k → ℕ) (z : Fin k → ℝ)
    [∀ r, IsFiniteMeasure (markedScalarMeasure J S lev z r)] (f : ℝ → ℝ)
    (hf : Integrable f (markedScalarMeasure J S lev z N)) (d : ℕ) (hd : d ≤ N) :
    Integrable (markedBackwardFold J (fun a b => leftIntegralKernel (b-a)) S lev z N f d)
      (markedScalarMeasure J S lev z (N-d)) := by
  induction d with
  | zero => simpa [markedBackwardFold] using hf
  | succ d ih =>
    let μ := markedScalarMeasure J S lev z
    let r := N-d-1
    let F := markedBackwardFold J (fun a b => leftIntegralKernel (b-a)) S lev z N f d
    have hF : Integrable F (μ (N-d)) := ih (by omega)
    have hprod : Integrable (fun w : ℝ × ℝ => leftIntegralKernel 1 w.1 w.2 * F w.2)
        ((μ r).prod (μ (N-d))) :=
      (hF.comp_snd (μ r)).bdd_mul (measurable_leftIntegralKernel 1).aestronglyMeasurable
        (ae_of_all _ fun w => norm_unit_link_le w.1 w.2)
    simpa only [markedBackwardFold, show N-d-(N-d-1) = 1 by omega,
      show N-(d+1) = r by dsimp [r]; omega] using! hprod.integral_prod_left

private theorem integrable_growingMarkedSwap_of_finite {N k : ℕ} (J : Interval)
    (P : ℕ → Fin N → ℝ → ℝ) (S : Finset (Fin k)) (level : Fin k → Fin (N+1))
    (z : Fin k → ℝ) [∀ r, IsFiniteMeasure (markedScalarMeasure J S (fun a => (level a).val) z r)]
    (hf : ∀ j, Integrable (P N j) (markedScalarMeasure J S (fun a => (level a).val) z N)) :
    GrowingMarkedSwap J (fun a b => leftIntegralKernel (b-a)) (fun _ _ => 1) P S level z := by
  let μ := markedScalarMeasure J S (fun a => (level a).val) z
  intro j r hr i
  let K := fun (_ : ℕ) => leftIntegralKernel 1
  let F := growingVirtualFunctions μ K (fun _ _ => 1) r i
  have hK : (fun a : ℕ => leftIntegralKernel (a+1-a)) = K := by ext a; simp [K]
  have hF := growingVirtualFunctions_bounded μ r i
  obtain ⟨c, hc⟩ := hF.2
  have hnext := finite_markedBackwardFold_integrable J S (fun a => (level a).val) z _ (hf j)
    (N-(r+1)) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self (show r+1 ≤ N by omega)] at hnext
  dsimp only
  rw [hK, show r+1-r = 1 by omega]
  apply (hnext.comp_snd (μ r)).bdd_mul ((hF.1.comp measurable_fst).mul
    (measurable_leftIntegralKernel 1)).aestronglyMeasurable
  filter_upwards with w
  exact (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (norm_unit_link_le _ _)).trans (hc w.1))

private theorem measurable_bounded_growingLink (n : ℕ) :
    let L (xy : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :=
      growingLinkDeterminant (fun j u => leftIntegralKernel 1 u (xy.2 j)) (fun _ => 1) xy.1
    Measurable L ∧ ∀ xy, ‖L xy‖ ≤ (n+1).factorial := by
  let A (xy : (Fin n → ℝ) × (Fin (n+1) → ℝ)) := Matrix.of fun i j : Fin (n+1) =>
    Fin.lastCases (motive := fun _ => ℝ) (1:ℝ) (fun k => leftIntegralKernel 1 (xy.1 k) (xy.2 j)) i
  have hm (i j : Fin (n+1)) : Measurable (fun xy => A xy i j) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [A]
    · simp only [A, Matrix.of_apply, Fin.lastCases_castSucc]
      have hp : Measurable (fun w : (Fin n → ℝ) × (Fin (n+1) → ℝ) => (w.1 k, w.2 j)) :=
        ((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact (measurable_leftIntegralKernel 1).comp hp
  have hb (xy) (i j : Fin (n+1)) : ‖A xy i j‖ ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [A]
    · simpa [A] using norm_unit_link_le (xy.1 k) (xy.2 j)
  change Measurable (fun xy => (A xy).det) ∧ ∀ xy, ‖(A xy).det‖ ≤ _
  constructor
  · simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ (fun σ _ => measurable_const.mul (Finset.measurable_prod _ (fun j _ => hm (σ j) j)))
  · intro xy
    apply (norm_det_le_sum_permutation_products _).trans
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin (n+1)), (1:ℝ) := Finset.sum_le_sum fun σ _ =>
        Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hb xy (σ j) j)
      _ = _ := by simp [Fintype.card_perm]

private theorem measurable_bounded_growingHistory (n : ℕ) :
    let F (hy : GrowingHistory n × (Fin n → ℝ)) :=
      growingHistoryDensity (fun _ => leftIntegralKernel 1) (fun _ _ => 1) n hy.1 hy.2
    Measurable F ∧ ∃ c : ℝ, ∀ hy, ‖F hy‖ ≤ c := by
  induction n with
  | zero => exact ⟨measurable_const, 1, fun _ => (norm_one (α := ℝ)).le⟩
  | succ n ih =>
    obtain ⟨hm, c, hc⟩ := ih
    let T := (Fin (n+1) → ℝ)
    have hx : Measurable (fun z : GrowingHistory (n+1) × T =>
        (show GrowingHistory n × (Fin n → ℝ) from z.1)) := measurable_fst
    have hxy : Measurable (fun z : GrowingHistory (n+1) × T => (z.1.2, z.2)) :=
      (measurable_snd.comp hx).prodMk measurable_snd
    obtain ⟨hL, hB⟩ := measurable_bounded_growingLink n
    refine ⟨(hm.comp hx).mul (hL.comp hxy), c * (n+1).factorial, fun w => ?_⟩
    exact (norm_mul _ _).trans_le (mul_le_mul (hc w.1) (hB (w.1.2, w.2)) (norm_nonneg _)
      ((norm_nonneg _).trans (hc w.1)))

private theorem finite_growingHistoryMeasure (μ : ℕ → Measure ℝ) [∀ r, IsFiniteMeasure (μ r)]
    (n : ℕ) : IsFiniteMeasure (growingHistoryMeasure μ n) := by
  induction n with
  | zero => change IsFiniteMeasure (Measure.dirac () : Measure Unit); infer_instance
  | succ n ih =>
    let := ih
    change IsFiniteMeasure ((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n))
    infer_instance

private theorem growingBounds_of_finite (μ : ℕ → Measure ℝ) [∀ r, IsFiniteMeasure (μ r)]
    (N : ℕ) (g : Fin N → ℝ → ℝ) (hg : ∀ j, Integrable (g j) (μ N)) :
    let K := fun (_ : ℕ) => leftIntegralKernel 1
    let v := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)
    (∀ r < N, ∀ i : Fin r, ∀ y, Integrable (fun u => growingVirtualFunctions μ K v r i u * K r u y) (μ r)) ∧
    (∀ i j, Integrable (fun u => growingVirtualFunctions μ K v N i u * g j u) (μ N)) ∧
    HasIntegrableGrowingPrefixes μ K v N ∧
    Integrable (growingChainDensity K v N g)
      ((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N)) := by
  let (r : ℕ) := finite_growingHistoryMeasure μ r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r _ i y
    obtain ⟨hm, c, hc⟩ := growingVirtualFunctions_bounded μ r i
    have hk : Measurable (fun u => leftIntegralKernel 1 u y) :=
      (measurable_leftIntegralKernel _).comp (measurable_id.prodMk measurable_const)
    exact ((integrable_const (μ := μ r) c).mono' (hm.mul hk).aestronglyMeasurable
      (ae_of_all _ fun u => (norm_mul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_unit_link_le _ _)).trans (hc u))))
  · intro i j
    obtain ⟨hm, c, hc⟩ := growingVirtualFunctions_bounded μ N i
    exact (hg j).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hc)
  · intro r _ y
    obtain ⟨hm, c, hc⟩ := measurable_bounded_growingHistory r
    exact (integrable_const c).mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun h => hc (h,y))
  · obtain ⟨hm, c, hc⟩ := measurable_bounded_growingHistory N
    have hgDet : Integrable (fun y : Fin N → ℝ => (Matrix.of (fun i j => g i (y j))).det)
        (Measure.pi fun _ : Fin N => μ N) := by
      simpa only [← Matrix.det_transpose (Matrix.of (fun i j => g i ((_ : Fin N → ℝ) j)))] using!
        integrable_coordinate_rows_det (fun _ : Fin N => μ N) (fun _ j => g j) (fun _ j => hg j)
    exact (hgDet.comp_snd (growingHistoryMeasure μ N)).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hc)


private theorem finite_markedScalarMeasure {ι : Type*} (J : Interval)
    [IsFiniteMeasure (volume.restrict J.carrier)] (S : Finset ι) (lev : ι → ℕ) (z : ι → ℝ)
    (a : ℕ) : IsFiniteMeasure (markedScalarMeasure J S lev z a) := by
  unfold markedScalarMeasure
  infer_instance

/-- Virtual-to-terminal Gram in birth order. A terminal family can be restricted
from the original state interval without assigning a new diffusion to the window. -/
def windowBirthGram {N : ℕ} (J : Interval) (B : ℝ) (f : Fin N → ℝ → ℝ) :=
  virtualRowGram (volume.restrict J.carrier) (fun i : Fin N => finiteVirtualRow J B (N - (i.val+1))) f

def windowBirthMarks {N k : ℕ} (J : Interval) (B : ℝ) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) :
    Matrix (Fin N) (Fin k) ℝ :=
  Matrix.of fun i a => if i.val+1 ≤ (level a).val then finiteVirtualRow J B ((level a).val-(i.val+1)) (z a) else 0

def windowPhysicalMarks {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ) (level : Fin k → Fin (N+1))
    (z : Fin k → ℝ) : Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of fun a i => leftIntegral J (N-(level a).val) (f i) (z a)

def windowExtendedMatrix {N k : ℕ} (J : Interval) (B : ℝ) (f : Fin N → ℝ → ℝ)
    (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  windowPhysicalMarks J f level z * ((windowBirthGram J B f)⁻¹ * windowBirthMarks J B level z) -
    markedForwardMatrix (fun a b => leftIntegralKernel (b-a)) level z

/-- On every finite-volume window with real upper endpoint the full marked
growing-array partition identity follows from scalar terminal moments alone. All
prefix, terminal, joint, and mixed-measure Fubini estimates are conclusions. -/
theorem integral_finiteWindowMarkedPartition {N k : ℕ} (J : Interval) {B : ℝ}
    (hUpper : J.upper = (B : EReal)) [IsFiniteMeasure (volume.restrict J.carrier)]
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, PolynomialWeightIntegrable J (f i))
    (hG : IsUnit (windowBirthGram J B f).det) (S : Finset (Fin k))
    (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) (hz : ∀ a ∈ S, z a ∈ J.carrier) :
    let μ := markedScalarMeasure J S (fun a => (level a).val) z
    let K := fun (_ : ℕ) => leftIntegralKernel 1
    let v := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)
    let D := Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0)
    Integrable (growingChainDensity K v N f)
        ((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N)) ∧
      (∫ h, growingChainDensity K v N f h
        ∂((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N))) =
        (∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)) *
          ((windowBirthGram J B f).det * (1 + D * windowExtendedMatrix J B f level z).det) := by
  let μ := markedScalarMeasure J S (fun a => (level a).val) z
  let (r : ℕ) : IsFiniteMeasure (μ r) := finite_markedScalarMeasure J S _ z r
  let K := fun a b => leftIntegralKernel (b-a)
  let v := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)
  let P := fun a j => leftIntegral J (N-a) (f j)
  have hEnd : P N = f := by funext j y; simp [P, leftIntegral]
  have hInt (j : Fin N) : Integrable (f j) (μ N) :=
    (integral_markedScalarMeasure J S _ z N (f j) (by simpa using hf j 0)).1
  have hswap := integrable_growingMarkedSwap_of_finite J P S level z (by rwa [hEnd])
  obtain ⟨hP, hE, hPrefix, hJoint⟩ := growingBounds_of_finite μ N f hInt
  have hData := finiteUpper_growingMarkedScalarData hUpper f hf S level z hz
  have h := integral_growingMarkedPartition J K v P S level z hz (windowBirthGram J B f) hG
    (windowBirthMarks J B level z) hData hswap
  dsimp only at h ⊢
  rw [show (fun a : ℕ => K a (a+1)) = fun _ => leftIntegralKernel 1 by ext a; simp [K],
    hEnd] at h
  exact ⟨hJoint, h (by simpa only [K, Nat.add_sub_cancel_left] using hP) hE hPrefix hJoint⟩


/-- A second, lower cutoff for applying the finite-volume marked theorem. -/
def growingLowerWindow (J : Interval) (A : ℝ) : Interval :=
  ⟨max J.lower (A : EReal), J.upper⟩

theorem growingLowerWindow_carrier (J : Interval) (A : ℝ) :
    (growingLowerWindow J A).carrier = J.carrier ∩ Ioi A := by
  ext y
  simp [growingLowerWindow, Interval.carrier, and_assoc, and_comm]

theorem finite_growingLowerWindow (J : Interval) (A B : ℝ) (hB : J.upper = (B : EReal)) :
    IsFiniteMeasure (volume.restrict (growingLowerWindow J A).carrier) := by
  have h : (growingLowerWindow J A).carrier ⊆ Ioo A B := by
    rw [growingLowerWindow_carrier]
    exact fun y hy => ⟨hy.2, EReal.coe_lt_coe_iff.mp (hB ▸ hy.1.2)⟩
  exact isFiniteMeasure_of_le (volume.restrict (Ioo A B)) (Measure.restrict_mono h le_rfl)

private theorem tendsto_integral_growingLowerWindow (J : Interval) {f : ℝ → ℝ}
    (hf : IntegrableOn f J.carrier volume) :
    Filter.Tendsto (fun A : ℝ => ∫ y in (growingLowerWindow J A).carrier, f y) Filter.atBot
      (𝓝 (∫ y in J.carrier, f y)) := by
  have h := (aecover_Ioi (μ := volume.restrict J.carrier) (a := id) (l := Filter.atBot)
    Filter.tendsto_id).integral_tendsto_of_countably_generated hf
  simpa only [id_eq, growingLowerWindow_carrier, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm (Ioi _)] using h

private theorem window_virtual_lower_eq {J : Interval} {B : ℝ} (hB : J.upper = (B : EReal))
    (A : ℝ) (d : ℕ) (y : ℝ) (hy : y ∈ (growingLowerWindow J A).carrier) :
    finiteVirtualRow (growingLowerWindow J A) B d y = finiteVirtualRow J B d y := by
  have hj : y ∈ J.carrier := by rw [growingLowerWindow_carrier] at hy; exact hy.1
  have hl : y ≤ B := (EReal.coe_lt_coe_iff.mp (hB ▸ hj.2)).le
  have hUp : (B : EReal) ≤ (growingLowerWindow J A).upper := hB.ge
  rw [finiteVirtualRow_eq_pow hUp _ hy hl, finiteVirtualRow_eq_pow hB.ge _ hj hl]

/-- At a fixed finite upper endpoint, the birth-order top Gram on compact
windows converges to the one-sided-cutoff Gram. -/
theorem windowBirthGram_lower_tendsto {N : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = (B : EReal))
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, PolynomialWeightIntegrable J (f i)) :
    Filter.Tendsto (fun A : ℝ => windowBirthGram (growingLowerWindow J A) B f) Filter.atBot
      (𝓝 (windowBirthGram J B f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let q := N-(i.val+1)
  have hI : IntegrableOn (fun y => finiteVirtualRow J B q y * f j y) J.carrier volume := by
    apply ((hf j).polynomial_mul (qPolynomial (fun _ => B) 0 q)).congr
    filter_upwards [ae_restrict_mem J.measurableSet_carrier] with y hy
    rw [finiteVirtualRow_eq_qPolynomial hB.ge q hy (EReal.coe_lt_coe_iff.mp (hB ▸ hy.2)).le]
  apply (tendsto_integral_growingLowerWindow J hI).congr'
  filter_upwards with A
  apply setIntegral_congr_fun (growingLowerWindow J A).measurableSet_carrier
  intro y hy
  dsimp only [windowBirthGram, virtualRowGram, Matrix.of_apply]
  rw [window_virtual_lower_eq hB A _ y hy]

/-- Every physical terminal evaluation converges as the lower cutoff is removed. -/
theorem windowPhysicalMarks_lower_tendsto {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, PolynomialWeightIntegrable J (f i)) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) :
    Filter.Tendsto (fun A : ℝ => windowPhysicalMarks (growingLowerWindow J A) f level z) Filter.atBot
      (𝓝 (windowPhysicalMarks J f level z)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases h : N-(level a).val = 0
  · simpa only [windowPhysicalMarks, Matrix.of_apply, leftIntegral, h, ite_true] using
      (tendsto_const_nhds (x := f i (z a)) (f := Filter.atBot))
  · simpa only [windowPhysicalMarks, Matrix.of_apply, leftIntegral, h, ite_false] using
      tendsto_integral_growingLowerWindow J ((hf i).leftIntegral_integrand (N-(level a).val) (z a))

private theorem tendsto_rectMatrix_mul {ι α β γ : Type*} [Fintype β] {l : Filter ι}
    {A : ι → Matrix α β ℝ} {B : ι → Matrix β γ ℝ} {a : Matrix α β ℝ} {b : Matrix β γ ℝ}
    (hA : Filter.Tendsto A l (𝓝 a)) (hB : Filter.Tendsto B l (𝓝 b)) :
    Filter.Tendsto (fun s => A s * B s) l (𝓝 (a * b)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_finsetSum Finset.univ fun k _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) k).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB k) j))

/-- Removing the lower cutoff converges in the general growing-row extended
matrix, before taking the separate large-upper-cutoff limit. -/
theorem windowExtendedMatrix_lower_tendsto {N k : ℕ} (J : Interval) {B : ℝ}
    (hB : J.upper = (B : EReal)) (f : Fin N → ℝ → ℝ) (hf : ∀ i, PolynomialWeightIntegrable J (f i))
    (hG : IsUnit (windowBirthGram J B f).det) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ)
    (hz : ∀ a, z a ∈ J.carrier) :
    Filter.Tendsto (fun A : ℝ => windowExtendedMatrix (growingLowerWindow J A) B f level z) Filter.atBot
      (𝓝 (windowExtendedMatrix J B f level z)) := by
  have hGr := windowBirthGram_lower_tendsto J hB f hf
  have hInv : ContinuousAt Inv.inv (windowBirthGram J B f) := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG.ne_zero)
  have hU : Filter.Tendsto (fun A : ℝ => windowBirthMarks (N := N) (growingLowerWindow J A) B level z) Filter.atBot
      (𝓝 (windowBirthMarks J B level z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_lt_atBot (z a)] with A hA
    have hmem : z a ∈ (growingLowerWindow J A).carrier := (growingLowerWindow_carrier J A) ▸ ⟨hz a, hA⟩
    simp only [windowBirthMarks, Matrix.of_apply, window_virtual_lower_eq hB A _ (z a) hmem]
  exact (tendsto_rectMatrix_mul (windowPhysicalMarks_lower_tendsto J f hf level z) (tendsto_rectMatrix_mul (hInv.tendsto.comp hGr) hU)).sub
    (tendsto_const_nhds (x := markedForwardMatrix (fun a b => leftIntegralKernel (b-a)) level z))


/-- The literal signed marked partition integral before its row factorial or Gram normalization. -/
def growingWindowPartition {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (S : Finset (Fin k)) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ) : ℝ :=
  let μ := markedScalarMeasure J S (fun a => (level a).val) z
  ∫ h, growingChainDensity (fun _ => leftIntegralKernel 1) (fun _ _ => 1) N f h
    ∂((growingHistoryMeasure μ N).prod (Measure.pi fun _ : Fin N => μ N))

/-- Alternating over the selected physical marks extracts their single principal
minor, at every finite-volume window. The empty set of marks gives the normalizer. -/
theorem alternating_finiteWindowMarkedPartition {N k : ℕ} (J : Interval) {B : ℝ}
    (hB : J.upper = (B : EReal)) [IsFiniteMeasure (volume.restrict J.carrier)]
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, PolynomialWeightIntegrable J (f i))
    (hG : IsUnit (windowBirthGram J B f).det) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ)
    (hz : ∀ a, z a ∈ J.carrier) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ (k - S.card) * growingWindowPartition J f S level z) =
      ((∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)) * (windowBirthGram J B f).det) *
        (windowExtendedMatrix J B f level z).det := by
  let K := windowExtendedMatrix J B f level z
  let Z := (∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)) * (windowBirthGram J B f).det
  have he (S : Finset (Fin k)) : (-1 : ℝ) ^ (k-S.card) * growingWindowPartition J f S level z =
      Z * ((-1 : ℝ) ^ (k-S.card) * (1 + Matrix.diagonal (fun a => if a ∈ S then (1 : ℝ) else 0) * K).det) := by
    unfold growingWindowPartition
    rw [(integral_finiteWindowMarkedPartition J hB f hf hG S level z (fun a _ => hz a)).2]
    dsimp only [Z, K]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact congrArg (Z * ·) (by simpa only [Fintype.card_fin] using InfiniteDyson.sum_alternating_det_marked_indicator K)

/-- The factorial-coefficient integrals of bounded windows converge, when their
lower endpoint is removed, to the extended minor on the one-sided cutoff.
This handles a negative-infinite lower state endpoint using compact windows. -/
theorem alternating_lowerWindowMarkedPartition_tendsto {N k : ℕ} (J : Interval) {B : ℝ}
    (hB : J.upper = (B : EReal)) (f : Fin N → ℝ → ℝ) (hf : ∀ i, PolynomialWeightIntegrable J (f i))
    (hG : IsUnit (windowBirthGram J B f).det) (level : Fin k → Fin (N+1)) (z : Fin k → ℝ)
    (hz : ∀ a, z a ∈ J.carrier) :
    Filter.Tendsto (fun A : ℝ => ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ (k - S.card) * growingWindowPartition (growingLowerWindow J A) f S level z)
      Filter.atBot (𝓝 (((∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) * (windowBirthGram J B f).det) *
        (windowExtendedMatrix J B f level z).det)) := by
  have hGr := windowBirthGram_lower_tendsto J hB f hf
  have hdGr := continuous_id.matrix_det.continuousAt.tendsto.comp hGr
  have hK := windowExtendedMatrix_lower_tendsto J hB f hf hG level z hz
  have hdK := continuous_id.matrix_det.continuousAt.tendsto.comp hK
  have hL := ((tendsto_const_nhds (x := ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ))).mul hdGr).mul hdK
  apply hL.congr'
  have hAll : ∀ᶠ A : ℝ in Filter.atBot, ∀ a, A < z a :=
    Filter.eventually_all.mpr fun a => Filter.eventually_lt_atBot (z a)
  filter_upwards [hdGr.eventually_ne hG.ne_zero, hAll] with A hA hAz
  let := finite_growingLowerWindow J A B hB
  have hm (i : Fin N) : PolynomialWeightIntegrable (growingLowerWindow J A) (f i) := by
    intro d
    rw [growingLowerWindow_carrier]
    exact (hf i d).mono_set inter_subset_left
  exact (alternating_finiteWindowMarkedPartition (growingLowerWindow J A) hB f hm
    (isUnit_iff_ne_zero.mpr hA) level z (fun a => (growingLowerWindow_carrier J A) ▸ ⟨hz a, hAz a⟩)).symm


private theorem windowBirthGram_reflected {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (x : Fin N → ℝ) (t B : ℝ) :
    windowBirthGram (I.clipAbove B) B (fun i => reflectedTerminalByDegree p x t i.rev) =
      (reflectedCutoffGram p x t B).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [windowBirthGram, virtualRowGram, Matrix.of_apply, Interval.clipAbove_carrier,
    finiteVirtualRow_clipAbove, Matrix.submatrix, reflectedCutoffGram]
  rfl

private theorem windowBirthMarks_reflected {N k : ℕ} (I : Interval) (B : ℝ)
    (level : Fin k → Fin N) (z : Fin k → ℝ) :
    windowBirthMarks (I.clipAbove B) B (fun a => (level a).succ) z =
      (reflectedCutoffVirtualMarks I B level z).submatrix Fin.revPerm id := by
  ext i a
  simp only [windowBirthMarks, Matrix.of_apply, Matrix.submatrix, reflectedCutoffVirtualMarks, embeddedFiniteVirtualRow,
    id_eq, Fin.val_succ, Fin.revPerm_apply, Fin.val_rev, finiteVirtualRow_clipAbove I B]
  have hi := i.isLt
  have ha := (level a).isLt
  have he : (i.val + 1 ≤ (level a).val + 1) ↔ N - ((level a).val+1) ≤ N - (i.val+1) := by omega
  simp only [← he, show N - (i.val+1) - (N - ((level a).val+1)) = (level a).val + 1 - (i.val+1) by omega]

theorem windowExtendedMatrix_reflected {I : Interval} {C : Coefficients} {N k : ℕ}
    (p : LevelTransitions I C N) (x : Fin N → ℝ) (t B : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier ∩ Iio B) :
    windowExtendedMatrix (I.clipAbove B) B (fun i => reflectedTerminalByDegree p x t i.rev)
      (fun a => (level a).succ) z =
        Matrix.of fun a b => finiteReflectedGramKernel p x t B (level a, z a) (level b, z b) := by
  rw [windowExtendedMatrix, windowBirthGram_reflected, windowBirthMarks_reflected]
  exact reflectedCutoff_markedExtended_eq p x t B hMom level z hz

/-- Removing the lower cutoff in the actual reflected partition with all marks
selected by inclusion-exclusion, at a fixed admissible upper cutoff. -/
theorem reflectedLowerWindowMarkedPartition_tendsto {I : Interval} {C : Coefficients} {N k : ℕ}
    {B : ℝ} (hB : (B : EReal) ≤ I.upper) (p : LevelTransitions I C N) (x : Fin N → ℝ) (t : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (hG : IsUnit (reflectedCutoffGram p x t B).det) (level : Fin k → Fin N) (z : Fin k → ℝ)
    (hz : ∀ a, z a ∈ I.carrier ∩ Iio B) :
    let Z := reflectedArrayPrefactor C N t
    let F := ∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)
    let K := Matrix.of fun a b => finiteReflectedGramKernel p x t B (level a, z a) (level b, z b)
    Filter.Tendsto (fun A : ℝ => (Z / F) * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ (k-S.card) * growingWindowPartition (growingLowerWindow (I.clipAbove B) A)
        (fun i => reflectedTerminalByDegree p x t i.rev) S (fun a => (level a).succ) z)
      Filter.atBot (𝓝 ((Z * (reflectedCutoffGram p x t B).det) * K.det)) := by
  dsimp only
  let J := I.clipAbove B
  let f := fun i : Fin N => reflectedTerminalByDegree p x t i.rev
  have hm (j : Fin N) : PolynomialWeightIntegrable J (f j) := by
    intro d
    rw [show J.carrier = I.carrier ∩ Iio B from I.clipAbove_carrier B]
    exact (hMom j.rev d).mono_set inter_subset_left
  have hGb : (windowBirthGram J B f).det = (reflectedCutoffGram p x t B).det := by
    rw [windowBirthGram_reflected, Matrix.det_submatrix_equiv_self]
  have h := alternating_lowerWindowMarkedPartition_tendsto J (B := B) (min_eq_right hB) f hm (hGb ▸ hG)
    (fun a => (level a).succ) z (fun a => (I.clipAbove_carrier B) ▸ hz a)
  rw [hGb, windowExtendedMatrix_reflected p x t B hMom level z hz] at h
  let F := ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have he (g e : ℝ) : (reflectedArrayPrefactor C N t / F) * ((F * g) * e) =
      reflectedArrayPrefactor C N t * g * e := by field_simp
  dsimp only [F] at he
  simpa only [F, he, J, f] using! (tendsto_const_nhds (x := reflectedArrayPrefactor C N t / F)).mul h

/-- The successive compact-window limits of the signed, factorial-normalized
marked coefficient give exactly the full-domain reflected correlation minor
(57). The remaining identification is between this coefficient and physical
factorial tests of the original triangular array. -/
theorem reflected_compactMarkedCoefficient_limits {I : Interval} (hTop : I.upper = ⊤)
    {C : Coefficients} {N k : ℕ} (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier) :
    let Z := reflectedArrayPrefactor C N t
    let F := ∏ a ∈ Finset.range (N + 1), (a.factorial : ℝ)
    let L := fun B : ℝ => (Z * (reflectedCutoffGram p x t B).det) *
      (Matrix.of fun a b => finiteReflectedGramKernel p x t B (level a, z a) (level b, z b)).det
    (∀ᶠ B : ℝ in Filter.atTop, Filter.Tendsto (fun A : ℝ =>
      (Z / F) * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ (k-S.card) * growingWindowPartition (growingLowerWindow (I.clipAbove B) A)
          (fun i => reflectedTerminalByDegree p x t i.rev) S (fun a => (level a).succ) z)
        Filter.atBot (𝓝 (L B))) ∧
    Filter.Tendsto L Filter.atTop (𝓝 (Matrix.of fun a b =>
      reflectedBiorthogonalKernel p x t (level a, z a) (level b, z b)).det) := by
  obtain ⟨hMom, _, _⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  have hNorm := normalized_finiteVirtualRowGram_det_tendsto hTop p hDensity hExchange x hx t ht
  have hK := finiteReflectedGramKernel_minor_tendsto hTop p hDensity hExchange x hx t ht
    (fun a => (level a, z a)) hz
  constructor
  · have hAll : ∀ᶠ B : ℝ in Filter.atTop, ∀ a, z a < B :=
      Filter.eventually_all.mpr fun a => Filter.eventually_gt_atTop (z a)
    filter_upwards [hNorm.eventually_ne (by norm_num : (1 : ℝ) ≠ 0), hAll] with B hB hZ
    exact reflectedLowerWindowMarkedPartition_tendsto (by simp [hTop]) p x t hMom
      (isUnit_iff_ne_zero.mpr ((mul_ne_zero_iff.mp hB).2)) level z (fun a => ⟨hz a, hZ a⟩)
  · simpa only [reflectedCutoffGram, one_mul] using! hNorm.mul hK


/-- Finite upper endpoints require only the lower compact exhaustion.
The signed normalizer and full top-Gram kernel specialize exactly at the upper endpoint. -/
theorem reflected_compactMarkedCoefficient_limit_at_upper {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    {C : Coefficients} {N k : ℕ} (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier) :
    Filter.Tendsto (fun A : ℝ =>
      (reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ (k-S.card) * growingWindowPartition (growingLowerWindow (I.clipAbove B) A)
            (fun i => reflectedTerminalByDegree p x t i.rev) S (fun a => (level a).succ) z)
      Filter.atBot (𝓝 (Matrix.of fun a b => reflectedBiorthogonalKernel p x t (level a, z a) (level b, z b)).det) := by
  obtain ⟨hMom, _, _⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  have hn := normalized_finiteVirtualRowGram_det_at_upper hUpper p hDensity hExchange x hx t ht
  change reflectedArrayPrefactor C N t * (reflectedCutoffGram p x t B).det = 1 at hn
  have hG : IsUnit (reflectedCutoffGram p x t B).det := isUnit_iff_ne_zero.mpr
    ((mul_ne_zero_iff.mp (show reflectedArrayPrefactor C N t * (reflectedCutoffGram p x t B).det ≠ 0 by
      rw [hn]; norm_num)).2)
  have h := reflectedLowerWindowMarkedPartition_tendsto hUpper.ge p x t hMom hG level z
    (fun a => ⟨hz a, EReal.coe_lt_coe_iff.mp (hUpper ▸ (hz a).2)⟩)
  have hK (a b : Fin k) := finiteReflectedGramKernel_eq_at_upper hUpper p hDensity hExchange x hx t ht
    (level a,z a) (level b,z b) (hz a) (hz b)
  simpa only [hn, one_mul, hK] using! h


/-- The physical coordinates of a growing history, omitting its empty row. -/
def growingArrayFlatten : (m : ℕ) → GrowingHistory (m+1) → ReflectedArray m
  | 0 => fun _ a => Fin.elim0 a.1
  | m + 1 => fun h a =>
      Fin.lastCases (motive := fun r : Fin (m + 1) => Fin (r.val + 1) → ℝ)
        h.2 (fun r => fun c => growingArrayFlatten m h.1 ⟨r, c⟩) a.1 a.2

def growingArrayUnflatten : (m : ℕ) → ReflectedArray m → GrowingHistory (m+1)
  | 0 => fun _ => ((), Fin.elim0)
  | m + 1 => fun A =>
      (growingArrayUnflatten m (fun a : ReflectedArraySite m => A ⟨a.1.castSucc, a.2⟩),
        fun c => A ⟨Fin.last m, c⟩)

theorem growingArrayFlatten_unflatten (m : ℕ) (A : ReflectedArray m) :
    growingArrayFlatten m (growingArrayUnflatten m A) = A := by
  induction m with
  | zero => funext a; exact Fin.elim0 a.1
  | succ m ih =>
    funext a
    rcases a with ⟨r, c⟩
    revert c
    refine Fin.lastCases ?_ (fun r => ?_) r
    · intro c
      simp only [growingArrayFlatten, growingArrayUnflatten, Fin.lastCases_last]
    · intro c
      simp only [growingArrayFlatten, growingArrayUnflatten, Fin.lastCases_castSucc, ih]

theorem growingArrayUnflatten_flatten (m : ℕ) (h : GrowingHistory (m+1)) :
    growingArrayUnflatten m (growingArrayFlatten m h) = h := by
  induction m with
  | zero => exact @Subsingleton.elim (Unit × (Fin 0 → ℝ)) _ _ _
  | succ m ih =>
    apply Prod.ext
    · change growingArrayUnflatten m
        (fun a : ReflectedArraySite m => growingArrayFlatten (m + 1) h ⟨a.1.castSucc, a.2⟩) = h.1
      have he : (fun a : ReflectedArraySite m =>
          growingArrayFlatten (m + 1) h ⟨a.1.castSucc, a.2⟩) = growingArrayFlatten m h.1 := by
        funext a
        simp only [growingArrayFlatten, Fin.lastCases_castSucc]
      rw [he, ih]
    · funext c
      simp only [growingArrayUnflatten, growingArrayFlatten, Fin.lastCases_last]

theorem measurable_growingArrayFlatten (m : ℕ) : Measurable (growingArrayFlatten m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    apply Measurable.of_eval
    intro a
    rcases a with ⟨r, c⟩
    revert c
    refine Fin.lastCases ?_ (fun r => ?_) r
    · intro c
      simpa only [growingArrayFlatten, Fin.lastCases_last, Function.comp_def] using!
        ((measurable_pi_apply c).comp
          (measurable_snd : Measurable (fun h : GrowingHistory (m+1) × (Fin (m + 1) → ℝ) => h.2)))
    · intro c
      simpa only [growingArrayFlatten, Fin.lastCases_castSucc, Function.comp_def] using!
        ((measurable_pi_apply (⟨r, c⟩ : ReflectedArraySite m)).comp
          (ih.comp (measurable_fst : Measurable
            (fun h : GrowingHistory (m+1) × (Fin (m + 1) → ℝ) => h.1))))

theorem measurable_growingArrayUnflatten (m : ℕ) : Measurable (growingArrayUnflatten m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hl : Measurable (fun A : ReflectedArray (m + 1) =>
        fun a : ReflectedArraySite m => A ⟨a.1.castSucc, a.2⟩) :=
      Measurable.of_eval (fun a => measurable_pi_apply (⟨a.1.castSucc, a.2⟩ : ReflectedArraySite (m + 1)))
    have ht : Measurable (fun A : ReflectedArray (m + 1) => fun c : Fin (m + 1) => A ⟨Fin.last m, c⟩) :=
      Measurable.of_eval (fun c => measurable_pi_apply (⟨Fin.last m, c⟩ : ReflectedArraySite (m + 1)))
    exact (ih.comp hl).prodMk ht

/-- Physical array and nested history coordinates as a measurable equivalence. -/
def growingHistoryArrayEquiv (m : ℕ) : GrowingHistory (m+1) ≃ᵐ ReflectedArray m where
  toFun := growingArrayFlatten m
  invFun := growingArrayUnflatten m
  left_inv := growingArrayUnflatten_flatten m
  right_inv := growingArrayFlatten_unflatten m
  measurable_toFun := measurable_growingArrayFlatten m
  measurable_invFun := measurable_growingArrayUnflatten m


/-- Flattening preserves an arbitrary sigma-finite scalar reference per physical level,
including the mixtures of Lebesgue and Dirac measures used for marked partitions. -/
theorem measurePreserving_growingArrayFlatten (m : ℕ) (μ : ℕ → Measure ℝ) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (growingArrayFlatten m) (growingHistoryMeasure μ (m+1))
      (Measure.pi fun a : ReflectedArraySite m => μ (a.1.val+1)) := by
  induction m with
  | zero =>
    refine ⟨measurable_growingArrayFlatten 0, ?_⟩
    change Measure.map _ ((Measure.dirac ()).prod (Measure.pi fun _ : Fin 0 => μ 0)) = _
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ 0) (Fin.elim0 : Fin 0 → ℝ),
      Measure.dirac_prod_dirac, Measure.map_dirac' (measurable_growingArrayFlatten 0),
      Measure.pi_of_empty _ (growingArrayFlatten 0 ((), Fin.elim0))]
  | succ m ih =>
    refine ⟨measurable_growingArrayFlatten (m + 1), ?_⟩
    change Measure.map (growingArrayFlatten (m + 1)) (growingHistoryMeasure μ (m + 1 + 1)) =
      Measure.pi ((fun a : ReflectedArraySite _ => μ (a.1.val+1)))
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (measurable_growingArrayFlatten (m + 1)) (MeasurableSet.univ_pi hs)]
    let sl : ReflectedArraySite m → Set ℝ := fun a => s ⟨a.1.castSucc, a.2⟩
    let st : Fin (m + 1) → Set ℝ := fun c => s ⟨Fin.last m, c⟩
    have hpre : growingArrayFlatten (m + 1) ⁻¹' Set.univ.pi s =
        (growingArrayFlatten m ⁻¹' Set.univ.pi sl) ×ˢ Set.univ.pi st := by
      ext h
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hh
        constructor
        · intro a _
          simpa only [growingArrayFlatten, Fin.lastCases_castSucc, sl, Sigma.eta] using!
            hh ⟨a.1.castSucc, a.2⟩
        · intro c _
          simpa only [growingArrayFlatten, Fin.lastCases_last, st] using hh ⟨Fin.last m, c⟩
      · rintro ⟨hl, ht⟩ ⟨r, c⟩
        revert c
        refine Fin.lastCases ?_ (fun r => ?_) r
        · intro c
          simpa only [growingArrayFlatten, Fin.lastCases_last, st] using ht c (Set.mem_univ _)
        · intro c
          simpa only [growingArrayFlatten, Fin.lastCases_castSucc, sl] using hl ⟨r, c⟩ (Set.mem_univ _)
    change ((growingHistoryMeasure μ (m+1)).prod ((Measure.pi fun _ : Fin (m+1) => μ (m+1))))
      (growingArrayFlatten (m + 1) ⁻¹' Set.univ.pi s) = _
    rw [hpre, Measure.prod_prod]
    have hl : (growingHistoryMeasure μ (m+1)) (growingArrayFlatten m ⁻¹' Set.univ.pi sl) =
        ∏ a : ReflectedArraySite m, (fun a : ReflectedArraySite _ => μ (a.1.val+1)) a (sl a) := by
      rw [← Measure.map_apply (measurable_growingArrayFlatten m)
        (MeasurableSet.univ_pi (fun a => hs ⟨a.1.castSucc, a.2⟩)), ih.map_eq]
      exact Measure.pi_pi _ _
    have ht : (Measure.pi fun _ : Fin (m+1) => μ (m+1)) (Set.univ.pi st) =
        ∏ c : Fin (m + 1), (fun a : ReflectedArraySite _ => μ (a.1.val+1)) ⟨Fin.last m, c⟩ (st c) := by
      exact Measure.pi_pi _ _
    rw [hl, ht]
    conv_rhs => rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    · rw [Fintype.prod_sigma]
      rfl


section SlotInsertion

open InfiniteDyson Filter Function
variable {α ι : Type*} [Fintype α] [Fintype ι] {m : ℕ} (slotLevel : α → Fin m)

/-- The level-compatible marks for a finite slot type. Taking α to be the
sigma type of physical row coordinates allows for a different rank at every level.
These insertion proofs generalize InfiniteDyson.FiniteMarkedGridFubini at 2de1a9ae. -/
def growingSlotMark (level : ι → Fin m) (z : ι → ℝ) (a : α) (i : ι) : Measure ℝ :=
  if slotLevel a = level i then Measure.dirac (z i) else 0

instance (level : ι → Fin m) (z : ι → ℝ) (a : α) (i : ι) :
    IsFiniteMeasure (growingSlotMark slotLevel level z a i) := by
  unfold growingSlotMark
  split <;> infer_instance

/-- Every selected slot has the observation level of the corresponding mark. -/
def growingMarkCompatible (level : ι → Fin m) (e : ι ↪ α) : Prop :=
  ∀ i, slotLevel (e i) = level i

/-- The density obtained by inserting each mark into a distinct compatible
particle slot and integrating all remaining coordinates. -/
def growingMarkedFibreSum (level : ι → Fin m) (H : (α → ℝ) → ℝ)
    (z : ι → ℝ) : ℝ :=
  ∑ e : ι ↪ α, if growingMarkCompatible slotLevel level e then
    ∫ x, H x ∂markedAssignmentMeasure (fun _ : α => volume)
      (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e)
  else 0

theorem growingMarkedFibreSum_nonneg (level : ι → Fin m) (H : (α → ℝ) → ℝ)
    (hH : ∀ x, 0 ≤ H x) (z : ι → ℝ) : 0 ≤ growingMarkedFibreSum slotLevel level H z := by
  unfold growingMarkedFibreSum
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact integral_nonneg hH
  · exact le_rfl

omit [Fintype ι] in
private theorem growingSlotAssignment_eq_dirac {level : ι → Fin m} (z : ι → ℝ)
    (e : ι ↪ α) (he : growingMarkCompatible slotLevel level e) :
    markedAssignmentMeasure (fun _ : α => volume) (growingSlotMark slotLevel level z) (markedAssignmentOfSlot e) =
      markedAssignmentMeasure (fun _ => volume) (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e) := by
  unfold markedAssignmentMeasure
  congr 1
  funext a
  cases hf : markedAssignmentOfSlot e a with
  | none => rfl
  | some j =>
    have ha := (markedAssignmentOfSlot_eq_some_iff e a j).mp hf
    have ht : slotLevel a = level j := ha ▸ he j
    simp only [markedSlotMeasure, growingSlotMark, ite_eq_left ht]

omit [Fintype ι] in
private theorem ae_growingSlot_eq_of_marked {level : ι → Fin m} (z : ι → ℝ)
    (f : α → Option ι) (a : α) (i : ι)
    (hf : f a = some i) (ht : slotLevel a = level i) :
    ∀ᵐ x ∂markedAssignmentMeasure (fun _ : α => volume) (growingSlotMark slotLevel level z) f, x a = z i := by
  let μ b := markedSlotMeasure (fun _ : α => volume) (growingSlotMark slotLevel level z) b (f b)
  let : ∀ b, SigmaFinite (μ b) := fun b => by
    dsimp only [μ]
    cases f b <;> dsimp only [markedSlotMeasure] <;> infer_instance
  have hm : μ a = Measure.dirac (z i) := by
    simp only [μ, hf, markedSlotMeasure, growingSlotMark, ite_eq_left ht]
  have hμ : ∀ᵐ u ∂μ a, u = z i := by
    rw [hm, ae_dirac_eq]
    simp
  change ∀ᵐ x ∂Measure.pi μ, Function.eval a x = z i
  exact (Measure.quasiMeasurePreserving_eval μ a).ae hμ

omit [Fintype ι] in
private theorem ae_growingMark_duplicate_zero (level : ι → Fin m) (z : ι → ℝ)
    (H : (α → ℝ) → ℝ)
    (hcollision : ∀ y a b, a ≠ b → slotLevel a = slotLevel b → y a = y b → H y = 0)
    (f : α → Option ι) (hf : MarkedAssignmentDuplicate f) :
    ∀ᵐ x ∂markedAssignmentMeasure (fun _ : α => volume) (growingSlotMark slotLevel level z) f, H x = 0 := by
  obtain ⟨i, a, b, hab, ha, hb⟩ := hf
  by_cases hla : slotLevel a = level i
  · by_cases hlb : slotLevel b = level i
    · filter_upwards [ae_growingSlot_eq_of_marked slotLevel z f a i ha hla,
        ae_growingSlot_eq_of_marked slotLevel z f b i hb hlb] with x hxa hxb
      exact hcollision x a b hab (hla.trans hlb.symm) (hxa.trans hxb.symm)
    · have hz := markedAssignmentMeasure_eq_zero_of_marked_zero (fun _ : α => volume)
        (growingSlotMark slotLevel level z) f b i hb (ite_eq_right hlb)
      simp only [hz, ae_zero, Filter.eventually_bot]
  · have hz := markedAssignmentMeasure_eq_zero_of_marked_zero (fun _ : α => volume)
      (growingSlotMark slotLevel level z) f a i ha (ite_eq_right hla)
    simp only [hz, ae_zero, Filter.eventually_bot]

/-- Extracting all marks from the physical row product gives exactly the
finite slot-insertion sum. Repeated use of a mark forces a collision or a
zero measure at an incompatible level. -/
theorem alternating_growingMarked_integral_eq_fibre (level : ι → Fin m) (z : ι → ℝ)
    (H : (α → ℝ) → ℝ)
    (hcollision : ∀ y a b, a ≠ b → slotLevel a = slotLevel b → y a = y b → H y = 0)
    (hH : Integrable H (markedProductMeasure (fun _ : α => volume)
      (growingSlotMark slotLevel level z) Finset.univ)) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ)^(Fintype.card ι-S.card) •
      ∫ x, H x ∂markedProductMeasure (fun _ : α => volume) (growingSlotMark slotLevel level z) S) =
      growingMarkedFibreSum slotLevel level H z := by
  rw [alternating_integral_markedProductMeasure_exactlyOnce _ _ _ hH
    (ae_growingMark_duplicate_zero slotLevel level z H hcollision)]
  let A := markedExactlyOnceAssignments (α:=α) (ℓ:=ι)
  let F (f : α → Option ι) := ∫ x, H x ∂markedAssignmentMeasure
    (fun _ : α => volume) (growingSlotMark slotLevel level z) f
  let e := markedSlotAssignmentEquiv (α) ι
  let hco : (↥A : Type _) ≃ {f : α → Option ι // ∀ j, ∃! a, f a = some j} :=
    Equiv.subtypeEquivRight (fun f => by simp [A, markedExactlyOnceAssignments])
  calc
    _ = ∑ f : A, F f.val := (Finset.sum_coe_sort A F).symm
    _ = ∑ g : ι ↪ α, F (markedAssignmentOfSlot g) := by
      refine ((e.trans hco.symm).sum_comp (fun f : A => F f.val)).symm.trans ?_
      apply Finset.sum_congr rfl
      intro g _
      rfl
    _ = _ := by
      unfold growingMarkedFibreSum
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : growingMarkCompatible slotLevel level g
      · rw [ite_eq_left hg]
        unfold F
        rw [growingSlotAssignment_eq_dirac slotLevel z g hg]
      · rw [ite_eq_right hg]
        obtain ⟨j, hj⟩ := not_forall.mp hg
        exact integral_markedAssignmentMeasure_eq_zero_of_marked_zero _ _ _ (g j) j
          (markedAssignmentOfSlot_mark g j) (ite_eq_right hj) H

omit [Fintype ι] in
private theorem integrable_bounded_growingSlot_weight (e : ι ↪ α)
    (H : (α → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun y => g (y ∘ e) • H y) := by
  have hgm : Measurable (fun y : (α) → ℝ => g (y ∘ e)) :=
    hg.comp (Measurable.of_eval fun j => measurable_pi_apply (e j))
  apply (hH.norm.const_mul C).mono' (hgm.aestronglyMeasurable.smul hH.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖g (y ∘ e) • H y‖ ≤ C * ‖H y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem integrable_growingMarkedFibreSum_mul (level : ι → Fin m)
    (H : (α → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => g z • growingMarkedFibreSum slotLevel level H z) := by
  simp_rw [growingMarkedFibreSum, Finset.smul_sum]
  apply integrable_finsetSum
  intro e _
  by_cases he : growingMarkCompatible slotLevel level e
  · simp only [ite_eq_left he]
    have h := integrable_markedAssignmentMeasure_section (markedAssignmentOfSlot e)
      (markedAssignmentOfSlot_exactlyOnce e) H g (by
        simpa only [markedAssignmentSlot_assignmentOfSlot] using
          integrable_bounded_growingSlot_weight e H hH g hg C hC)
    exact h
  · simp only [ite_eq_right he, smul_zero]
    exact integrable_zero _ _ _

/-- Testing the inserted density integrates exactly the labelled compatible
factorial sum against the ordinary full array weight. -/
theorem integral_growingMarkedFibreSum_mul (level : ι → Fin m)
    (H : (α → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    (∫ z, g z • growingMarkedFibreSum slotLevel level H z) =
      ∫ y, (∑ e : ι ↪ α, if growingMarkCompatible slotLevel level e then g (y ∘ e) else 0) • H y := by
  have hf (e : ι ↪ α) (he : growingMarkCompatible slotLevel level e) :=
    integral_markedAssignmentMeasure_fubini (markedAssignmentOfSlot e)
      (markedAssignmentOfSlot_exactlyOnce e) H g (by
        simpa only [markedAssignmentSlot_assignmentOfSlot] using
          integrable_bounded_growingSlot_weight e H hH g hg C hC)
  have hi (e : ι ↪ α) : Integrable (fun z => g z •
      (if growingMarkCompatible slotLevel level e then ∫ x, H x ∂markedAssignmentMeasure
        (fun _ => volume) (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e) else 0)) := by
    by_cases he : growingMarkCompatible slotLevel level e
    · simp only [ite_eq_left he]
      exact integrable_markedAssignmentMeasure_section (markedAssignmentOfSlot e)
        (markedAssignmentOfSlot_exactlyOnce e) H g (by
          simpa only [markedAssignmentSlot_assignmentOfSlot] using
            integrable_bounded_growingSlot_weight e H hH g hg C hC)
    · simp only [ite_eq_right he, smul_zero]
      exact integrable_zero _ _ _
  have hj (e : ι ↪ α) : Integrable (fun y =>
      (if growingMarkCompatible slotLevel level e then g (y ∘ e) else 0) • H y) := by
    by_cases he : growingMarkCompatible slotLevel level e
    · simpa only [ite_eq_left he] using integrable_bounded_growingSlot_weight e H hH g hg C hC
    · simp only [ite_eq_right he, zero_smul]
      exact integrable_zero _ _ _
  simp_rw [growingMarkedFibreSum, Finset.smul_sum, Finset.sum_smul]
  rw [integral_finsetSum _ (fun e _ => hi e), integral_finsetSum _ (fun e _ => hj e)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : growingMarkCompatible slotLevel level e
  · simpa only [ite_eq_left he, markedAssignmentSlot_assignmentOfSlot] using hf e he
  · simp only [ite_eq_right he, smul_zero, zero_smul, integral_zero]

end SlotInsertion

/-- The signed growing density vanishes when a row has a repeated coordinate,
because the entering link then has two equal columns. -/
theorem growingHistoryDensity_row_collision (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ)
    (N : ℕ) (h : GrowingHistory (N+1)) (r : Fin N) (i j : Fin (r.val+1)) (hij : i ≠ j)
    (he : growingArrayFlatten N h ⟨r,i⟩ = growingArrayFlatten N h ⟨r,j⟩) :
    growingHistoryDensity K v N h.1 h.2 = 0 := by
  induction N with
  | zero => exact r.elim0
  | succ n ih =>
    revert i j
    refine Fin.lastCases ?_ (fun r => ?_) r
    · intro i j hij he
      have hy : h.2 i = h.2 j := by simpa only [growingArrayFlatten, Fin.lastCases_last] using he
      rw [growingHistoryDensity]
      apply mul_eq_zero_of_right
      apply Matrix.det_zero_of_column_eq hij
      intro a
      simp [Matrix.of_apply, hy]
    · intro i j hij he
      have he' : growingArrayFlatten n h.1 ⟨r,i⟩ = growingArrayFlatten n h.1 ⟨r,j⟩ := by
        simpa only [growingArrayFlatten, Fin.lastCases_castSucc] using he
      exact mul_eq_zero_of_left (ih h.1 r i j hij he') _

/-- The compact-window density viewed on full physical triangular coordinates. -/
def windowArrayDensity {N : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ) : ReflectedArray N → ℝ :=
  (Set.univ.pi (fun _ : ReflectedArraySite N => J.carrier)).indicator (fun A =>
    growingChainDensity (fun _ => leftIntegralKernel 1) (fun _ _ => 1) N f (growingArrayUnflatten N A))

private theorem windowArrayDensity_collision {N : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (A : ReflectedArray N) (a b : ReflectedArraySite N) (hab : a ≠ b) (hrow : a.1 = b.1)
    (he : A a = A b) : windowArrayDensity J f A = 0 := by
  rcases a with ⟨r,i⟩
  rcases b with ⟨s,j⟩
  change r = s at hrow
  subst s
  unfold windowArrayDensity
  by_cases h : A ∈ Set.univ.pi (fun _ : ReflectedArraySite N => J.carrier)
  · rw [Set.indicator_of_mem h]
    unfold growingChainDensity
    apply mul_eq_zero_of_left
    apply growingHistoryDensity_row_collision _ _ _ _ r i j (fun h => hab (by cases h; rfl))
    simpa only [growingArrayFlatten_unflatten] using he
  · exact Set.indicator_of_notMem h _

                                                                            
                                                                    
theorem restrict_growing_markedProductMeasure {N k : ℕ} (J : Interval) (S : Finset (Fin k))
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier) :
    (InfiniteDyson.markedProductMeasure (fun _ : ReflectedArraySite N => volume)
      (growingSlotMark (fun a => a.1) level z) S).restrict (Set.univ.pi (fun _ => J.carrier)) =
      Measure.pi (fun a : ReflectedArraySite N =>
        markedScalarMeasure J S (fun i => (level i).val+1) z (a.1.val+1)) := by
  unfold InfiniteDyson.markedProductMeasure
  rw [Measure.restrict_pi_pi]
  congr 1
  funext a
  rw [Measure.restrict_add]
  congr 1
  have hh (T : Finset (Fin k)) :
      (∑ j ∈ T, growingSlotMark (fun a : ReflectedArraySite N => a.1) level z a j).restrict J.carrier =
        ∑ j ∈ T, growingSlotMark (fun a : ReflectedArraySite N => a.1) level z a j := by
    induction T using Finset.induction with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Measure.restrict_add, ih]
      congr 1
      unfold growingSlotMark
      split
      · simp [restrict_dirac, hz]
      · simp
  rw [hh]
  unfold growingSlotMark
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.ext_iff, eq_comm]

theorem growingWindowPartition_eq_marked_array {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (S : Finset (Fin k)) (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier) :
    growingWindowPartition J f S (fun a => (level a).succ) z =
      ∫ A, windowArrayDensity J f A ∂InfiniteDyson.markedProductMeasure (fun _ : ReflectedArraySite N => volume)
        (growingSlotMark (fun a => a.1) level z) S := by
  let μ := markedScalarMeasure J S (fun a => (level a).val+1) z
  have hp : MeasurePreserving (growingHistoryArrayEquiv N) (growingHistoryMeasure μ (N+1))
      (Measure.pi fun a : ReflectedArraySite N => μ (a.1.val+1)) := measurePreserving_growingArrayFlatten N μ
  have hm := MeasurableSet.univ_pi (fun _ : ReflectedArraySite N => J.measurableSet_carrier)
  rw [windowArrayDensity, integral_indicator hm, restrict_growing_markedProductMeasure J S level z hz,
    ← hp.integral_comp']
  simp only [growingHistoryArrayEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, growingArrayUnflatten_flatten]
  rfl



theorem integrable_windowArrayDensity_marked {N k : ℕ} (J : Interval)
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) J.carrier)
    (S : Finset (Fin k)) (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier) :
    Integrable (windowArrayDensity J f) (InfiniteDyson.markedProductMeasure (fun _ : ReflectedArraySite N => volume)
      (growingSlotMark (fun a => a.1) level z) S) := by
  let μ := markedScalarMeasure J S (fun a => (level a).val+1) z
  let (n : ℕ) : IsFiniteMeasure (μ n) := finite_markedScalarMeasure J S _ z n
  have hJoint := (growingBounds_of_finite μ N f (fun j =>
    (integral_markedScalarMeasure J S _ z N (f j) (hf j)).1)).2.2.2
  have hp : MeasurePreserving (growingHistoryArrayEquiv N) (growingHistoryMeasure μ (N+1))
      (Measure.pi fun a : ReflectedArraySite N => μ (a.1.val+1)) := measurePreserving_growingArrayFlatten N μ
  rw [windowArrayDensity, integrable_indicator_iff (MeasurableSet.univ_pi (fun _ => J.measurableSet_carrier)),
    IntegrableOn, restrict_growing_markedProductMeasure J S level z hz]
  apply (hp.integrable_comp_emb (growingHistoryArrayEquiv N).measurableEmbedding).mp
  simpa only [Function.comp_def, growingHistoryArrayEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    growingArrayUnflatten_flatten] using! hJoint

/-- In a compact window the alternating marked history integral is precisely the
factorial insertion density over distinct, compatible physical slots. -/
theorem alternating_growingWindowPartition_eq_fibre {N k : ℕ} (J : Interval)
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) J.carrier)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ (k-S.card) *
      growingWindowPartition J f S (fun a => (level a).succ) z) =
      growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) z := by
  simp_rw [growingWindowPartition_eq_marked_array J f _ level z hz]
  simpa only [Fintype.card_fin, smul_eq_mul] using
    alternating_growingMarked_integral_eq_fibre (fun a : ReflectedArraySite N => a.1) level z
      (windowArrayDensity J f) (windowArrayDensity_collision J f)
      (integrable_windowArrayDensity_marked J f hf Finset.univ level z hz)


section FibreExhaustion
open InfiniteDyson Filter
variable {α ι : Type*} [Fintype α] [Fintype ι] {m : ℕ}

/-- Absolute integrability of every individual labelled insertion section. -/
def GrowingFibreIntegrableAt (H : (α → ℝ) → ℝ) (z : ι → ℝ) : Prop :=
  ∀ e : ι ↪ α, Integrable H (markedAssignmentMeasure (fun _ : α => volume)
    (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e))

theorem ae_growingFibreIntegrableAt (H : (α → ℝ) → ℝ) (hH : Integrable H) :
    ∀ᵐ z : ι → ℝ, GrowingFibreIntegrableAt H z := by
  unfold GrowingFibreIntegrableAt
  apply ae_all_iff.mpr
  intro e
  have h := (measurePreserving_markedSlotInsertionEquiv e).integrable_comp_of_integrable hH
  rw [Measure.volume_eq_prod] at h
  filter_upwards [h.prod_right_ae] with z hz
  have hp := measurePreserving_markedAssignmentInsertion (markedAssignmentOfSlot e)
    (markedAssignmentOfSlot_exactlyOnce e) z
  rw [markedAssignmentSlot_assignmentOfSlot] at hp
  have he : MeasurableEmbedding (markedSlotInsertion e z) :=
    (markedSlotInsertionEquiv e).measurableEmbedding.comp (measurableEmbedding_prodMk_left z)
  exact (hp.integrable_comp_emb he).mp hz

/-- A single full-domain L¹ estimate controls exhaustion of the physical array,
including every lower and upper limit at almost every vector of marked sites. -/
theorem growingMarkedFibreSum_exhaustion {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated]
    (slotLevel : α → Fin m) (level : ι → Fin m) (z : ι → ℝ) (H : (α → ℝ) → ℝ)
    (hH : GrowingFibreIntegrableAt H z) (s : κ → Set (α → ℝ))
    (hm : ∀ i, MeasurableSet (s i)) (he : ∀ x, ∀ᶠ i in l, x ∈ s i) :
    Tendsto (fun i => growingMarkedFibreSum slotLevel level ((s i).indicator H) z) l
      (𝓝 (growingMarkedFibreSum slotLevel level H z)) := by
  unfold growingMarkedFibreSum
  apply tendsto_finsetSum
  intro e _
  split_ifs
  · simp_rw [integral_indicator (hm _)]
    exact (show AECover _ l s from ⟨ae_of_all _ he, hm⟩).integral_tendsto_of_countably_generated (hH e)
  · exact tendsto_const_nhds

end FibreExhaustion

/-- Pointwise density formula for the compact-window factorial insertion itself. -/
theorem growingWindowFibre_eq_minor {N k : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = (B : EReal))
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, PolynomialWeightIntegrable J (f i)) (hG : IsUnit (windowBirthGram J B f).det)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier) :
    growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) z =
      ((∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) * (windowBirthGram J B f).det) *
        (windowExtendedMatrix J B f (fun a => (level a).succ) z).det := by
  rw [← alternating_growingWindowPartition_eq_fibre J f (fun i => by simpa using hf i 0) level z hz]
  exact alternating_finiteWindowMarkedPartition J hB f hf hG _ z hz


private theorem windowArrayDensity_inter {N : ℕ} (I J : Interval) (s : Set ℝ)
    (h : J.carrier = I.carrier ∩ s) (f : Fin N → ℝ → ℝ) :
    windowArrayDensity J f = (Set.univ.pi (fun _ : ReflectedArraySite N => s)).indicator (windowArrayDensity I f) := by
  unfold windowArrayDensity
  rw [h, Set.pi_inter_distrib]
  funext A
  by_cases hI : A ∈ Set.univ.pi (fun _ : ReflectedArraySite N => I.carrier) <;>
    by_cases hs : A ∈ Set.univ.pi (fun _ : ReflectedArraySite N => s) <;>
    simp [Set.indicator, hI, hs]

theorem growingFibre_lower_tendsto {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hInt : GrowingFibreIntegrableAt (windowArrayDensity J f) z) :
    Filter.Tendsto (fun A : ℝ => growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level
      (windowArrayDensity (growingLowerWindow J A) f) z) Filter.atBot
      (𝓝 (growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) z)) := by
  simp_rw [windowArrayDensity_inter J _ _ (growingLowerWindow_carrier J _) f]
  apply growingMarkedFibreSum_exhaustion _ _ _ _ hInt _ (fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))
  intro A
  simpa only [Set.mem_univ_pi, Set.mem_Ioi] using Filter.eventually_all.mpr (fun a : ReflectedArraySite N => Filter.eventually_lt_atBot (A a))

theorem growingFibre_upper_tendsto {N k : ℕ} (I : Interval) (f : Fin N → ℝ → ℝ)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hInt : GrowingFibreIntegrableAt (windowArrayDensity I f) z) :
    Filter.Tendsto (fun B : ℝ => growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level
      (windowArrayDensity (I.clipAbove B) f) z) Filter.atTop
      (𝓝 (growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity I f) z)) := by
  simp_rw [windowArrayDensity_inter I _ _ (I.clipAbove_carrier _) f]
  apply growingMarkedFibreSum_exhaustion _ _ _ _ hInt _ (fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Iio))
  intro A
  simpa only [Set.mem_univ_pi, Set.mem_Iio] using Filter.eventually_all.mpr (fun a : ReflectedArraySite N => Filter.eventually_gt_atTop (A a))


/-- The lower-window factorial coefficient tends to the actual full-lower
factorial fibre as soon as its unassigned-coordinate sections are integrable. -/
theorem alternating_window_tendsto_growingFibre {N k : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = B)
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) J.carrier)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ J.carrier)
    (hF : GrowingFibreIntegrableAt (windowArrayDensity J f) z) :
    Filter.Tendsto (fun A : ℝ => ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ (k-S.card) *
      growingWindowPartition (growingLowerWindow J A) f S (fun a => (level a).succ) z)
      Filter.atBot (𝓝 (growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) z)) := by
  apply (growingFibre_lower_tendsto J f level z hF).congr'
  have hA := Filter.eventually_all.mpr (fun i : Fin k => Filter.eventually_lt_atBot (z i))
  filter_upwards [hA] with A hAz
  let := finite_growingLowerWindow J A B hB
  apply (alternating_growingWindowPartition_eq_fibre (growingLowerWindow J A) f _ level z _).symm
  · intro i
    rw [growingLowerWindow_carrier]
    exact (hf i).mono_set inter_subset_left
  · intro i
    rw [growingLowerWindow_carrier]
    exact ⟨hz i, hAz i⟩

/-- Identification of the full extended minor with the physical triangular
insertion density at a vector of sites with absolutely integrable sections. -/
theorem reflected_growingFibre_eq_minor_top {I : Interval} (hTop : I.upper = ⊤)
    {C : Coefficients} {N k : ℕ} (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier)
    (hF : GrowingFibreIntegrableAt (windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)) z) :
    (reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) *
      growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level
        (windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)) z =
      (Matrix.of fun a b => reflectedBiorthogonalKernel p x t (level a,z a) (level b,z b)).det := by
  let f := fun i : Fin N => reflectedTerminalByDegree p x t i.rev
  let Z := reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)
  obtain ⟨hMom, _, _⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  obtain ⟨hl, hu⟩ := reflected_compactMarkedCoefficient_limits hTop p hDensity hExchange x hx t ht level z hz
  have hFu := (tendsto_const_nhds (x := Z)).mul (growingFibre_upper_tendsto I f level z hF)
  apply tendsto_nhds_unique hFu
  apply hu.congr'
  have hzB := Filter.eventually_all.mpr (fun i : Fin k => Filter.eventually_gt_atTop (z i))
  filter_upwards [hl, hzB] with B hB hZ
  have hInt (i : Fin N) : IntegrableOn (f i) (I.clipAbove B).carrier := by
    rw [I.clipAbove_carrier B]
    exact (show IntegrableOn (f i) I.carrier by simpa [f] using hMom i.rev 0).mono_set inter_subset_left
  have hF' : GrowingFibreIntegrableAt (windowArrayDensity (I.clipAbove B) f) z := by
    rw [windowArrayDensity_inter I _ _ (I.clipAbove_carrier B) f]
    exact fun e => (hF e).indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iio)
  have h := alternating_window_tendsto_growingFibre (I.clipAbove B) (B := B) (by simp [Interval.clipAbove,hTop])
    f hInt level z (fun a => (I.clipAbove_carrier B) ▸ ⟨hz a,hZ a⟩) hF'
  exact tendsto_nhds_unique hB ((tendsto_const_nhds (x := Z)).mul h)


abbrev GrowingCompatibleSlots {N k : ℕ} (level : Fin k → Fin N) :=
  {e : Fin k ↪ ReflectedArraySite N // growingMarkCompatible (fun a : ReflectedArraySite N => a.1) level e}

theorem integrable_windowArrayDensity {N : ℕ} (J : Interval) [IsFiniteMeasure (volume.restrict J.carrier)]
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) J.carrier) :
    Integrable (windowArrayDensity J f) := by
  simpa [InfiniteDyson.markedProductMeasure, ← volume_pi] using integrable_windowArrayDensity_marked
    (k := 0) J f hf ∅ Fin.elim0 Fin.elim0 (fun a => a.elim0)

/-- Fibre sections vanish off the compact mark window. -/
theorem growingWindowFibre_eq_zero_of_notMem {N k : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : z ∉ Set.univ.pi (fun _ => J.carrier)) :
    growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) z = 0 := by
  classical
  have hn : ¬ ∀ i, z i ∈ J.carrier := fun h => hz (Set.mem_univ_pi.mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  unfold growingMarkedFibreSum
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with h
  · rw [InfiniteDyson.integral_markedAssignmentMeasure_eq_insertion _ (InfiniteDyson.markedAssignmentOfSlot_exactlyOnce e),
      InfiniteDyson.markedAssignmentSlot_assignmentOfSlot]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    apply Set.indicator_of_notMem
    intro hA
    exact hi (by simpa using Set.mem_univ_pi.mp hA (e i))
  · rfl

/-- The compact-window observation density, extended by zero when any marked
site is outside the physical interval. -/
def growingWindowMinor {N k : ℕ} (J : Interval) (B : ℝ) (f : Fin N → ℝ → ℝ) (level : Fin k → Fin N) :
    (Fin k → ℝ) → ℝ :=
  (Set.univ.pi (fun _ => J.carrier)).indicator fun z =>
    ((∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) * (windowBirthGram J B f).det) *
      (windowExtendedMatrix J B f (fun a => (level a).succ) z).det

theorem growingWindowMinor_eq_fibre {N k : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = (B : EReal))
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, PolynomialWeightIntegrable J (f i)) (hG : IsUnit (windowBirthGram J B f).det)
    (level : Fin k → Fin N) :
    growingWindowMinor J B f level =
      growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level (windowArrayDensity J f) := by
  funext z
  by_cases hz : z ∈ Set.univ.pi (fun _ => J.carrier)
  · rw [growingWindowMinor, Set.indicator_of_mem hz]
    exact (growingWindowFibre_eq_minor J hB f hf hG level z (Set.mem_univ_pi.mp hz)).symm
  · rw [growingWindowMinor, Set.indicator_of_notMem hz, growingWindowFibre_eq_zero_of_notMem J f level z hz]

/-- Full bounded Borel test, on the Lebesgue product in both the triangular
array space and the mark space. Every physical injection compatible with the
specified levels contributes exactly once. -/
theorem growingWindowMinor_boundedBorel {N k : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = (B : EReal))
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, PolynomialWeightIntegrable J (f i)) (hG : IsUnit (windowBirthGram J B f).det)
    (level : Fin k → Fin N) :
    Integrable (growingWindowMinor J B f level) ∧
    ∀ (g : (Fin k → ℝ) → ℝ), Measurable g → (∀ z, ‖g z‖ ≤ 1) →
      (∫ z, growingWindowMinor J B f level z * g z) =
        ∑ e : GrowingCompatibleSlots level, ∫ A, windowArrayDensity J f A * g (A ∘ e.val) := by
  classical
  rw [growingWindowMinor_eq_fibre J hB f hf hG level]
  have hH := integrable_windowArrayDensity J f (fun j => by simpa using hf j 0)
  constructor
  · simpa only [one_smul] using integrable_growingMarkedFibreSum_mul (fun a : ReflectedArraySite N => a.1)
      level (windowArrayDensity J f) hH (fun _ => 1) measurable_const 1 (by simp)
  · intro g hg hbound
    have h := integral_growingMarkedFibreSum_mul (fun a : ReflectedArraySite N => a.1) level
      (windowArrayDensity J f) hH g hg 1 hbound
    simp only [smul_eq_mul, mul_comm (g _) _] at h
    rw [h]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul, mul_comm (g _) _]
    rw [integral_finsetSum]
    · let P := growingMarkCompatible (fun a : ReflectedArraySite N => a.1) level
      let F (e : Fin k ↪ ReflectedArraySite N) := ∫ A, windowArrayDensity J f A * g (A ∘ e)
      change _ = ∑ e : {e // P e}, F e.val
      rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) F, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : P e
      · simp only [P, he, ite_true, F] at *
      · simp [P, he, F] at *
    · intro e _
      by_cases he : growingMarkCompatible (fun a : ReflectedArraySite N => a.1) level e
      · simp only [ite_eq_left he]
        exact hH.mul_bdd (hg.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))).aestronglyMeasurable
          (ae_of_all _ fun A => hbound (A ∘ e))
      · simp [he]


theorem reflected_growingFibre_eq_minor_at_upper {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    {C : Coefficients} {N k : ℕ} (p : LevelTransitions I C N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (level : Fin k → Fin N) (z : Fin k → ℝ) (hz : ∀ a, z a ∈ I.carrier)
    (hF : GrowingFibreIntegrableAt (windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)) z) :
    (reflectedArrayPrefactor C N t / ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ)) *
      growingMarkedFibreSum (fun a : ReflectedArraySite N => a.1) level
        (windowArrayDensity I (fun i => reflectedTerminalByDegree p x t i.rev)) z =
      (Matrix.of fun a b => reflectedBiorthogonalKernel p x t (level a,z a) (level b,z b)).det := by
  have hc : I.clipAbove B = I := by
    cases I with
    | mk l r =>
      change r = _ at hUpper
      simp [Interval.clipAbove, hUpper]
  have hm := (reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht).1
  have h := reflected_compactMarkedCoefficient_limit_at_upper hUpper p hDensity hExchange x hx t ht level z hz
  rw [hc] at h
  have hl := alternating_window_tendsto_growingFibre I hUpper (fun i => reflectedTerminalByDegree p x t i.rev)
    (fun i => by simpa using hm i.rev 0) level z hz hF
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := reflectedArrayPrefactor C N t /
    ∏ a ∈ Finset.range (N+1), (a.factorial : ℝ))).mul hl) h


theorem measurable_windowArrayDensity {N : ℕ} (J : Interval) (f : Fin N → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (windowArrayDensity J f) := by
  have hd : Measurable (fun y : Fin N → ℝ => (Matrix.of fun i j => f i (y j)).det) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact Finset.measurable_sum _ (fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ (fun j _ => (hf _).comp (measurable_pi_apply j))))
  have hm := (measurable_bounded_growingHistory N).1.mul (hd.comp measurable_snd)
  exact (hm.comp (measurable_growingArrayUnflatten N)).indicator (MeasurableSet.univ_pi fun _ => J.measurableSet_carrier)

theorem measurable_growingMarkedFibreSum {α ι : Type*} [Fintype α] [Fintype ι] {m : ℕ}
    (slotLevel : α → Fin m) (level : ι → Fin m) (H : (α → ℝ) → ℝ) (hH : Measurable H) :
    Measurable (growingMarkedFibreSum slotLevel level H) := by
  unfold growingMarkedFibreSum
  apply Finset.measurable_sum
  intro e _
  split_ifs
  · have he (z : ι → ℝ) := InfiniteDyson.integral_markedAssignmentMeasure_eq_insertion
        (InfiniteDyson.markedAssignmentOfSlot e) (InfiniteDyson.markedAssignmentOfSlot_exactlyOnce e) z H
    simp_rw [he]
    let q := InfiniteDyson.markedAssignmentSlot (InfiniteDyson.markedAssignmentOfSlot e)
      (InfiniteDyson.markedAssignmentOfSlot_exactlyOnce e)
    exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (InfiniteDyson.MarkedUnassignedSlots q → ℝ)))
      (hH.comp (InfiniteDyson.markedSlotInsertionEquiv q).measurable).stronglyMeasurable).measurable
  · exact measurable_const

theorem measurable_growingWindowMinor {N k : ℕ} (J : Interval) {B : ℝ} (hB : J.upper = (B : EReal))
    [IsFiniteMeasure (volume.restrict J.carrier)] (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, PolynomialWeightIntegrable J (f i)) (hm : ∀ i, Measurable (f i))
    (hG : IsUnit (windowBirthGram J B f).det) (level : Fin k → Fin N) :
    Measurable (growingWindowMinor J B f level) := by
  rw [growingWindowMinor_eq_fibre J hB f hf hG level]
  exact measurable_growingMarkedFibreSum _ _ _ (measurable_windowArrayDensity J f hm)

end
end ExactSolIPS
