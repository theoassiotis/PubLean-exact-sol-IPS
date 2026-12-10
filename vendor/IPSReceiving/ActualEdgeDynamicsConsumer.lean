import ActualEdgeLawConsumer
import CanonicalLocalMartingaleConsumer
import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowContacts

/-! The exact weak chamber and half-local-time regulator of an actual Brownian
edge chain. The actual independent Brownian integrals satisfy the intrinsic
local-martingale and diagonal-bracket clauses on the original basis. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
open scoped NNReal ENNReal Topology BigOperators Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) μ} {hBa : ∀ i, StronglyAdapted F (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {d : Direction} {x : Fin (n+1) → ℝ}
  (S : ActualEdgeChain hB hBa hind I.carrier C.a
    (fun i => (C.atLevel (n+1) (i.val+1)).b) (ipsEdgeSide d) (fun _ => x))

/-- The actual path with its supplied law and filtration. -/
def edgeChainProcess : Process Ω (n+1) where
  law := μ
  probabilityLaw := inferInstance
  filtration := F
  path := S.path
  adapted := S.adapted
  continuous := S.continuous

/-- The paper's local time is twice the active Skorokhod regulator. -/
def edgeChainLocalTime (i : Fin (n+1)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 * (if ipsEdgeSide d then S.upperPush t ω i else S.lowerPush t ω i)

theorem edgeChain_initial_chamber :
    ∀ᵐ ω ∂μ, S.path 0 ω = x ∧ ∀ t, d.chamber I (S.path t ω) := by
  have hCap (m : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ m → ∀ j : Fin n,
      if ipsEdgeSide d then S.path t ω j.succ ≤ S.path t ω j.castSucc
      else S.path t ω j.castSucc ≤ S.path t ω j.succ := by
    let Q := (S.finitePrefix (fun _ => (m : ℝ≥0))).some
    filter_upwards [Q.path_eq,Q.successor_walls,
      ae_all_iff.mpr (fun i => (Q.equation i).lower_bound),
      ae_all_iff.mpr (fun i => (Q.equation i).upper_bound)] with ω hp hs hL hU t ht j
    cases d
    · have h := hL j.succ t ht
      have hw := (hs t ht j).1
      simp only [ipsEdgeSide,Bool.false_eq_true,ite_false] at hw ⊢
      rwa [hp t ht j.succ,hw] at h
    · have h := hU j.succ t ht
      have hw := (hs t ht j).1
      simp only [ipsEdgeSide,ite_true] at hw ⊢
      rwa [hp t ht j.succ,hw] at h
  filter_upwards [S.initial,S.interior,ae_all_iff.mpr hCap] with ω hi hI hO
  refine ⟨hi,fun t => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge t
  have h : S.path t ω ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := ⟨hI t,hO m t hm⟩
  rw [ipsEdgeWeakInterior_eq] at h
  exact h

theorem edgeChain_inactive_pushes :
    ∀ᵐ ω ∂μ, ∀ t, S.lowerPush t ω 0 = 0 ∧ S.upperPush t ω 0 = 0 ∧
      ∀ j : Fin n, if ipsEdgeSide d then S.lowerPush t ω j.succ = 0 else S.upperPush t ω j.succ = 0 := by
  have hCap (m : ℕ) := (S.finitePrefix (fun _ => (m : ℝ≥0))).some.inactive_pushes
  filter_upwards [ae_all_iff.mpr hCap] with ω h t
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact h m t hm

set_option maxHeartbeats 800000 in
/-- The active regulator is constant on every interval without a predecessor
contact. The two reflection directions use their corresponding actual wall. -/
theorem edgeChain_activePush_constant :
    ∀ᵐ ω ∂μ, ∀ j : Fin n, ∀ s t : ℝ≥0, s ≤ t →
      (∀ r ∈ Icc s t, S.path r ω j.succ ≠ S.path r ω j.castSucc) →
      (if ipsEdgeSide d then S.upperPush t ω j.succ else S.lowerPush t ω j.succ) =
        (if ipsEdgeSide d then S.upperPush s ω j.succ else S.lowerPush s ω j.succ) := by
  have hCap (m : ℕ) : ∀ᵐ ω ∂μ, ∀ j : Fin n, ∀ s t : ℝ≥0, s ≤ t → t ≤ m →
      (∀ r ∈ Icc s t, S.path r ω j.succ ≠ S.path r ω j.castSucc) →
      (if ipsEdgeSide d then S.upperPush t ω j.succ else S.lowerPush t ω j.succ) =
        (if ipsEdgeSide d then S.upperPush s ω j.succ else S.lowerPush s ω j.succ) := by
    let Q := (S.finitePrefix (fun _ => (m : ℝ≥0))).some
    filter_upwards [Q.path_eq,Q.push_eq,Q.successor_walls,
      ae_all_iff.mpr (fun i => (Q.equation i).lower_contact),
      ae_all_iff.mpr (fun i => (Q.equation i).upper_contact)] with ω hp hpush hw hL hU j s t hst htm hNo
    have hsm := hst.trans htm
    cases d
    · simp only [ipsEdgeSide,Bool.false_eq_true,ite_false]
      rw [← (hpush t htm j.succ).1,← (hpush s hsm j.succ).1]
      symm
      apply stieltjes_eq_on_interval_of_ae_contact ((Q.equation j.succ).lowerPush ω)
        (gap := fun r => (Q.equation j.succ).path r ω - Q.lower j.succ ω r)
        ((hL j.succ).mono fun _ h => sub_eq_zero.mpr h) hst htm
      intro r hr
      have hrm := hr.2.trans htm
      have hw' := (hw r hrm j).1
      simp only [ipsEdgeSide,Bool.false_eq_true,ite_false] at hw'
      rw [hp r hrm j.succ,hw']
      exact sub_ne_zero.mpr (hNo r hr)
    · simp only [ipsEdgeSide,ite_true]
      rw [← (hpush t htm j.succ).2,← (hpush s hsm j.succ).2]
      symm
      apply stieltjes_eq_on_interval_of_ae_contact ((Q.equation j.succ).upperPush ω)
        (gap := fun r => (Q.equation j.succ).path r ω - Q.upper j.succ ω r)
        ((hU j.succ).mono fun _ h => sub_eq_zero.mpr h) hst htm
      intro r hr
      have hrm := hr.2.trans htm
      have hw' := (hw r hrm j).1
      simp only [ipsEdgeSide,ite_true] at hw'
      rw [hp r hrm j.succ,hw']
      exact sub_ne_zero.mpr (hNo r hr)
  filter_upwards [ae_all_iff.mpr hCap] with ω h j s t hst hNo
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact h m j s t hst hm hNo

/-- The signed Skorokhod push is the paper's signed half-local-time. -/
theorem edgeChain_signedHalfLocalTime :
    ∀ᵐ ω ∂μ, ∀ i t, d.sign * edgeChainLocalTime S i t ω / 2 =
      S.lowerPush t ω i - S.upperPush t ω i := by
  filter_upwards [edgeChain_inactive_pushes S] with ω h i t
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 := h t
    cases d <;> simp [edgeChainLocalTime,ipsEdgeSide,Direction.sign,h0.1,h0.2.1]
  · have hi := (h t).2.2 j
    cases d <;> simp only [ipsEdgeSide,Bool.false_eq_true,ite_false,ite_true] at hi ⊢
    · simp [edgeChainLocalTime,ipsEdgeSide,Direction.sign,hi]
    · simp [edgeChainLocalTime,ipsEdgeSide,Direction.sign,hi]
      ring

/-- The actual diagonal Brownian coefficient along the edge path. -/
def edgeChainNoise (i : Fin (n+1)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (2*C.a (S.path t ω i))

theorem edgeChainNoise_adapted (i : Fin (n+1)) : StronglyAdapted F (edgeChainNoise S i) := by
  intro t
  exact (Real.continuous_sqrt.comp (continuous_const.mul (show Continuous C.a by
    unfold Coefficients.a
    fun_prop))).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (S.adapted t))

theorem edgeChainNoise_continuous (i : Fin (n+1)) :
    ∀ᵐ ω ∂μ, Continuous (fun t => edgeChainNoise S i t ω) := by
  filter_upwards [S.continuous] with ω hc
  exact Real.continuous_sqrt.comp (continuous_const.mul ((show Continuous C.a by
    unfold Coefficients.a
    fun_prop).comp ((continuous_apply i).comp hc)))

/-- The actual canonical martingale part on the original Brownian basis. -/
def edgeChainMartingalePart (i : Fin (n+1)) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB i) F (hBa i) (hind i) (edgeChainNoise S i)
    (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i)

set_option maxHeartbeats 1000000 in
/-- Original finite-prefix SDEs glue to the global canonical integral equation
with the literal lower-minus-upper Skorokhod regulator. -/
theorem edgeChain_global_canonical_equation :
    ∀ᵐ ω ∂μ, ∀ i t, S.path t ω i = S.path 0 ω i + edgeChainMartingalePart S i t ω +
      (∫ r in (0:ℝ)..(t:ℝ), (C.atLevel (n+1) (i.val+1)).b (S.path r.toNNReal ω i)) +
        (S.lowerPush t ω i - S.upperPush t ω i) := by
  have hCap (m : ℕ) : ∀ᵐ ω ∂μ, ∀ i t, t ≤ (m:ℝ≥0) →
      S.path t ω i = S.path 0 ω i + edgeChainMartingalePart S i t ω +
        (∫ r in (0:ℝ)..(t:ℝ), (C.atLevel (n+1) (i.val+1)).b (S.path r.toNNReal ω i)) +
          (S.lowerPush t ω i - S.upperPush t ω i) := by
    let Q := (S.finitePrefix (fun _ => (m:ℝ≥0))).some
    have hLocal (i : Fin (n+1)) := continuousLocalIto_prefix_locality (hB i) F (hBa i) (hind i)
      (Q.equation i).noise (edgeChainNoise S i) (Q.equation i).noise_adapted (edgeChainNoise_adapted S i)
      (Q.equation i).noise_continuous (edgeChainNoise_continuous S i)
    filter_upwards [Q.path_eq,Q.push_eq,
      ae_all_iff.mpr (fun i => (Q.equation i).noise_prefix),
      ae_all_iff.mpr (fun i => (Q.equation i).drift_prefix),
      ae_all_iff.mpr (fun i => (Q.equation i).integral_equation),
      ae_all_iff.mpr hLocal] with ω hp hpush hNoise hDrift hEq hLoc i t ht
    have hN (r : ℝ≥0) (hr : r ≤ m) : (Q.equation i).noise r ω = edgeChainNoise S i r ω := by
      rw [hNoise i r hr,hp r hr i]
      rfl
    have hIto := hLoc i m hN t ht
    have hDriftIntegral : (∫ r in Ioc (0:ℝ) (t:ℝ), (Q.equation i).drift r.toNNReal ω) =
        ∫ r in (0:ℝ)..(t:ℝ), (C.atLevel (n+1) (i.val+1)).b (S.path r.toNNReal ω i) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' : r.toNNReal ≤ t := by
        exact (Real.toNNReal_le_iff_le_coe).2 hr.2
      dsimp only
      rw [hDrift i r.toNNReal (hr'.trans ht),hp r.toNNReal (hr'.trans ht) i]
    have he := hEq i t ht
    rw [hp t ht i,hp 0 (show (0:ℝ≥0)≤m from bot_le) i,hDriftIntegral,
      (hpush t ht i).1,(hpush t ht i).2,hIto] at he
    change S.path t ω i = S.path 0 ω i + continuousLocalIto (hB i) F (hBa i) (hind i) (edgeChainNoise S i) (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i) t ω + _ + _
    linarith only [he]
  filter_upwards [ae_all_iff.mpr hCap] with ω h i t
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact h m i t hm

/-- Embed a single coordinate noise as a diagonal finite-driver family. -/
def edgeChainDiagonalNoise (i j : Fin (n+1)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if j = i then edgeChainNoise S i t ω else 0

theorem edgeChainDiagonalNoise_adapted (i j : Fin (n+1)) :
    StronglyAdapted F (edgeChainDiagonalNoise S i j) := by
  classical
  intro t
  change StronglyMeasurable[F t] (fun ω => if j = i then edgeChainNoise S i t ω else 0)
  by_cases h : j = i
  · simpa only [h,ite_true] using edgeChainNoise_adapted S i t
  · simpa only [h,ite_false] using (stronglyAdapted_const F (0:ℝ) t)

theorem edgeChainDiagonalNoise_continuous (i j : Fin (n+1)) :
    ∀ᵐ ω ∂μ, Continuous (fun t => edgeChainDiagonalNoise S i j t ω) := by
  classical
  by_cases h : j = i
  · simpa [edgeChainDiagonalNoise,h] using edgeChainNoise_continuous S i
  · exact Eventually.of_forall fun _ => by simpa [edgeChainDiagonalNoise,h] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))

/-- The canonical finite-driver representation of each diagonal integral. -/
theorem edgeChainMartingalePart_eq_diagonal_sum (i : Fin (n+1)) :
    ∀ᵐ ω ∂μ, ∀ t, (∑ j, continuousLocalIto (hB j) F (hBa j) (hind j)
      (edgeChainDiagonalNoise S i j) (edgeChainDiagonalNoise_adapted S i j)
      (edgeChainDiagonalNoise_continuous S i j) t ω) = edgeChainMartingalePart S i t ω := by
  classical
  have hTerm (j : Fin (n+1)) : ∀ᵐ ω ∂μ, ∀ t,
      continuousLocalIto (hB j) F (hBa j) (hind j)
        (edgeChainDiagonalNoise S i j) (edgeChainDiagonalNoise_adapted S i j)
        (edgeChainDiagonalNoise_continuous S i j) t ω =
          if j = i then edgeChainMartingalePart S i t ω else 0 := by
    by_cases h : j = i
    · subst j
      have hLoc := continuousLocalIto_prefix_locality (hB i) F (hBa i) (hind i)
        (edgeChainDiagonalNoise S i i) (edgeChainNoise S i)
        (edgeChainDiagonalNoise_adapted S i i) (edgeChainNoise_adapted S i)
        (edgeChainDiagonalNoise_continuous S i i) (edgeChainNoise_continuous S i)
      filter_upwards [hLoc] with ω hLoc t
      simpa [edgeChainMartingalePart] using hLoc t (fun s _ => by simp [edgeChainDiagonalNoise]) t le_rfl
    · simpa only [h,ite_false] using continuousLocalIto_zero_integrand (hB j) F (hBa j) (hind j)
        (edgeChainDiagonalNoise S i j) (edgeChainDiagonalNoise_adapted S i j)
        (edgeChainDiagonalNoise_continuous S i j) (Eventually.of_forall fun _ _ => by simp [edgeChainDiagonalNoise,h])
  filter_upwards [ae_all_iff.mpr hTerm] with ω h t
  simp only [h]
  simp

set_option maxHeartbeats 1800000 in
/-- Actual independent-Brownian edge chains satisfy the literal intrinsic SDE,
including the diagonal quadratic covariations, on their original filtration. -/
theorem hasDynamics_of_actualEdgeChain
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (F s) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hpos : ∀ z ∈ I.carrier, 0 ≤ C.a z) :
    HasDynamics (edgeChainProcess S) C.a
      (fun i z => (C.atLevel (n+1) (i.val+1)).b (z i))
      (fun i t ω => S.lowerPush t ω i - S.upperPush t ω i) := by
  classical
  refine ⟨edgeChainMartingalePart S,?_,?_,?_⟩
  · intro i
    exact ⟨(continuousLocalIto_spec (hB i) F (hBa i) (hind i) (edgeChainNoise S i)
      (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i)).1,
      isLocalMartingale_continuousLocalIto (hB i) F (hBa i) (hind i) hNull (edgeChainNoise S i)
        (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i)⟩
  · filter_upwards [S.continuous,edgeChain_global_canonical_equation S,
      ae_all_iff.mpr (fun i => continuousLocalIto_zero_time (hB i) F (hBa i) (hind i)
        (edgeChainNoise S i) (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i)),
      ae_all_iff.mpr (fun i => (continuousLocalIto_spec (hB i) F (hBa i) (hind i)
        (edgeChainNoise S i) (edgeChainNoise_adapted S i) (edgeChainNoise_continuous S i)).2.1)] with ω hc hEq hZero hCont i
    refine ⟨hZero i,hCont i,fun t => ⟨?_,hEq i t⟩⟩
    have hDrift : Continuous (fun r : ℝ => (C.atLevel (n+1) (i.val+1)).b (S.path r.toNNReal ω i)) := by
      have hb : Continuous (C.atLevel (n+1) (i.val+1)).b := by
        unfold Coefficients.b
        fun_prop
      exact hb.comp (((continuous_apply i).comp hc).comp continuous_real_toNNReal)
    exact hDrift.intervalIntegrable 0 t
  · intro i j
    have hProd := isLocalMartingale_canonical_product_compensation B hB F hBa hind
      hcross hjoint hNull (edgeChainDiagonalNoise S i) (edgeChainDiagonalNoise S j)
      (edgeChainDiagonalNoise_adapted S i) (edgeChainDiagonalNoise_adapted S j)
      (edgeChainDiagonalNoise_continuous S i) (edgeChainDiagonalNoise_continuous S j)
    apply hProd.congr_indistinguishable hNull
    filter_upwards [edgeChainMartingalePart_eq_diagonal_sum S i,
      edgeChainMartingalePart_eq_diagonal_sum S j,S.interior] with ω hi hj hInt t
    rw [hi t,hj t]
    congr 1
    have hCov (r : ℝ) : (∑ k, edgeChainDiagonalNoise S i k r.toNNReal ω *
        edgeChainDiagonalNoise S j k r.toNNReal ω) =
        if i = j then 2*C.a (S.path r.toNNReal ω i) else 0 := by
      by_cases hij : i = j
      · subst j
        simp only [edgeChainDiagonalNoise,ite_mul,zero_mul,mul_ite,mul_zero]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        simpa only [edgeChainNoise,← sq] using Real.sq_sqrt (mul_nonneg (by norm_num) (hpos _ (hInt _ i)))
      · have he (k : Fin (n+1)) : edgeChainDiagonalNoise S i k r.toNNReal ω *
            edgeChainDiagonalNoise S j k r.toNNReal ω = 0 := by
          by_cases hki : k = i
          · subst k
            simp [edgeChainDiagonalNoise,hij]
          · simp [edgeChainDiagonalNoise,hki]
        simp only [he,Finset.sum_const_zero,hij,ite_false]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact (hCov r).trans (ite_eq_left rfl)
    · simp only [hij,ite_false]
      calc
        (∫ r in Ioc (0:ℝ) (t:ℝ), ∑ k, edgeChainDiagonalNoise S i k r.toNNReal ω *
            edgeChainDiagonalNoise S j k r.toNNReal ω) = ∫ r in Ioc (0:ℝ) (t:ℝ), (0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r _
          exact (hCov r).trans (ite_eq_right hij)
        _ = 0 := integral_zero _ _

/-- All chamber, local-time, and contact clauses of (3)–(6) follow from the
actual edge-prefix equations. The remaining input is the intrinsic Brownian
martingale and diagonal product-bracket clause for its net regulator. -/
theorem isReflected_of_actualEdgeChain_of_dynamics
    (hDynamics : HasDynamics (edgeChainProcess S) C.a
      (fun i z => (C.atLevel (n+1) (i.val+1)).b (z i))
      (fun i t ω => S.lowerPush t ω i - S.upperPush t ω i)) :
    IsReflected d I C x (edgeChainProcess S) := by
  refine ⟨edgeChainLocalTime S,?_,?_,?_⟩
  · intro i
    cases d
    · exact fun t => (continuous_const.mul ((continuous_apply i).comp continuous_id)).comp_stronglyMeasurable
        (S.lowerPush_adapted t)
    · exact fun t => (continuous_const.mul ((continuous_apply i).comp continuous_id)).comp_stronglyMeasurable
        (S.upperPush_adapted t)
  · filter_upwards [edgeChain_initial_chamber S,S.push_regular,edgeChain_inactive_pushes S,
      edgeChain_activePush_constant S] with ω hPath hReg hInactive hContact
    refine ⟨hPath.1,hPath.2,fun i => ?_⟩
    have hRegular : edgeChainLocalTime S i 0 ω = 0 ∧
        Continuous (fun t => edgeChainLocalTime S i t ω) ∧ Monotone (fun t => edgeChainLocalTime S i t ω) := by
      cases d
      · exact ⟨by simp [edgeChainLocalTime,ipsEdgeSide,(hReg i).1.2.2],
          continuous_const.mul (hReg i).1.1,fun s t hst => mul_le_mul_of_nonneg_left ((hReg i).1.2.1 hst) (by norm_num)⟩
      · exact ⟨by simp [edgeChainLocalTime,ipsEdgeSide,(hReg i).2.2.2],
          continuous_const.mul (hReg i).2.1,fun s t hst => mul_le_mul_of_nonneg_left ((hReg i).2.2.1 hst) (by norm_num)⟩
    refine ⟨hRegular.1,hRegular.2.1,hRegular.2.2,?_,?_⟩
    · intro hi t
      have hi' : i = 0 := Fin.ext hi
      subst i
      cases d <;> simp [edgeChainLocalTime,ipsEdgeSide,(hInactive t).1,(hInactive t).2.1]
    · intro j hj s t hst hNo
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k,rfl⟩
      · simp only [Fin.val_zero] at hj
        omega
      · have hj' : j = k.castSucc := Fin.ext (by simpa only [Fin.val_succ,Fin.val_castSucc] using Nat.add_right_cancel hj)
        subst j
        have h := hContact k s t hst hNo
        exact congrArg (fun u : ℝ => 2*u) h
  · obtain ⟨M,hM,hPath,hBracket⟩ := hDynamics
    refine ⟨M,hM,?_,hBracket⟩
    filter_upwards [hPath,edgeChain_signedHalfLocalTime S] with ω hMω hPush i
    refine ⟨(hMω i).1,(hMω i).2.1,fun t => ?_⟩
    rw [hPush i t]
    exact (hMω i).2.2 t

/-- The actual edge chain realizes equations (3)–(6), with both
reflection signs and the paper's half-local-time normalization. No receiving
intrinsic dynamics premise is needed. -/
theorem isReflected_of_actualEdgeChain
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (F s) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hpos : ∀ z ∈ I.carrier, 0 ≤ C.a z) :
    IsReflected d I C x (edgeChainProcess S) :=
  isReflected_of_actualEdgeChain_of_dynamics S
    (hasDynamics_of_actualEdgeChain S hcross hjoint hNull hpos)

#print axioms hasDynamics_of_actualEdgeChain
#print axioms isReflected_of_actualEdgeChain
#print axioms edgeChain_initial_chamber
#print axioms edgeChain_activePush_constant
#print axioms edgeChain_signedHalfLocalTime
#print axioms isReflected_of_actualEdgeChain_of_dynamics

end ExactSolIPS
