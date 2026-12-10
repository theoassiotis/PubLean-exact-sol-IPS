import IntrinsicScalarTransformBracketConsumer
import InterlacingDiffusions.Analysis.ScalarLamperti

/-! The exact Lamperti residual and its compensated square, with bracket
clock equal to the actual compact interior clock. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

theorem lamperti_deriv_sq_mul_two_a {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c z : ℝ} (hc : c ∈ I) (hz : z ∈ I) :
    (deriv (scalarLampertiPrimitive a c) z)^2 * (2*a z) = 1 := by
  have hp : 0 ≤ 2 * a z := mul_nonneg (by norm_num) (R.positive z hz).le
  calc
    _ = (deriv (scalarLampertiPrimitive a c) z * Real.sqrt (2*a z))^2 := by
      rw [mul_pow,Real.sq_sqrt hp]
    _ = 1 := by rw [R.lampertiPrimitive_normalizes_noise hc hz,one_pow]

/-- Compact localization of the intrinsic scalar law gives an actual
Lamperti martingale and its compensated square on the same basis. -/
theorem intrinsicScalar_lamperti_stopped_martingales_of_prefix
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (ha : Continuous a) (hb : Continuous b) {x l u : ℝ} (hx : x ∈ I)
    (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I) (T : ℝ≥0) (hT : 0 < T)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω)) (hX0 : ∀ ω, X 0 ω = x)
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (hLoc : IsLocalMartingale μ F M)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ)) t ω))
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ scalarInteriorExit X l u T ω, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω + M t ω)) :
    let τ := scalarInteriorExit X l u T
    let φ := scalarLampertiPrimitive a x
    let L := scalarDiffusionGenerator a b φ
    let S := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
    Martingale S F μ ∧ Martingale (fun t ω => S t ω*S t ω - ((min t (τ ω) : ℝ≥0):ℝ)) F μ := by
  intro τ φ L S
  let q (z : ℝ) := 2*a z
  let v := vandermondeStoppedRate X q 0 τ
  let d := vandermondeStoppedRate X b 0 τ
  let Y (t : ℝ≥0) (ω : Ω) := X (min t (τ ω)) ω
  let N := stoppedProcess M (fun ω => (τ ω : WithTop ℝ≥0))
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    scalarInteriorExit_isStoppingTime F X l u T hXa hXc
  have hτT (ω : Ω) : τ ω ≤ T := boundedClosedExitTime_le _ _ _
  have hrange (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) : X t ω ∈ Icc l u :=
    scalarInteriorExit_bounds X l u T ω (hXc ω) hT (by rwa [hX0]) (by rwa [hX0]) ht
  have hbound (g : ℝ → ℝ) (hg : Continuous g) : ∃ G : ℝ≥0,
      ∀ ω t, t ≤ τ ω → ‖g (X t ω)‖ ≤ (G : ℝ) := by
    obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc l u) hg.continuousOn
    exact ⟨⟨max G 0,le_max_right _ _⟩,fun ω t ht => (hG _ (hrange ω t ht)).trans (le_max_left _ _)⟩
  obtain ⟨K,hK⟩ := hbound id continuous_id
  obtain ⟨Q,hQ⟩ := hbound q (continuous_const.mul ha)
  obtain ⟨D,hD⟩ := hbound b hb
  have hQ' (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) :
      0 ≤ q (X t ω) ∧ ‖q (X t ω)‖ ≤ (Q:ℝ) :=
    ⟨mul_nonneg (by norm_num) (R.positive _ (hseg (hrange ω t ht))).le,hQ ω t ht⟩
  have hqi : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => q (X r.toNNReal ω)) volume 0 ↑t :=
    ae_of_all _ fun ω t => ((continuous_const.mul ha).comp ((hXc ω).comp
      continuous_real_toNNReal)).intervalIntegrable _ _
  obtain ⟨hN,hCompN,hYa,hYc,hNB,hYK,hYJ⟩ := intrinsicScalar_stop_martingales_of_prefix hNull hXa hXc
    hMa hMc q b (continuous_const.mul ha).measurable hLoc hComp hqi τ hτ heq T K Q D hτT hK hQ' hD
  obtain ⟨f,hf,hfS,_,hfe⟩ := exists_scalar_C2_segment_extension R.isOpen
    (R.lampertiPrimitive_contDiffOn hx) (hlx.trans hxu).le hseg
  have hfe' (t : ℝ≥0) (ω : Ω) : f (Y t ω) = φ (Y t ω) :=
    (hfe _ (hrange ω _ (min_le_right _ _))).self_of_nhds
  have hv₀ (t : ℝ≥0) (ω : Ω) : 0 ≤ v t ω :=
    stoppedRate_nonneg_of_prefix X q τ (fun ω t ht => (hQ' ω t ht).1) t ω
  have hv (t : ℝ≥0) (ω : Ω) : 0 ≤ v t ω ∧ v t ω ≤ (Q:ℝ) :=
    ⟨hv₀ t ω, (le_abs_self _).trans (stoppedRate_norm_le_of_prefix X q τ Q hQ t ω)⟩
  have hd (t : ℝ≥0) (ω : Ω) : ‖d t ω‖ ≤ (D:ℝ) :=
    stoppedRate_norm_le_of_prefix X b τ D hD t ω
  have hCut (t : ℝ≥0) (ht : T < t) (ω : Ω) : v t ω = 0 ∧ d t ω = 0 := by
    have hStop : ¬ t ≤ τ ω := not_le_of_gt ((hτT ω).trans_lt ht)
    simp only [v,d,vandermondeStoppedRate,zero_add,tsub_zero,hStop,and_false,ite_false,and_self]
  have hvp : IsStronglyProgressive F v :=
    stronglyProgressive_stoppedRate_zero hXa hXc (continuous_const.mul ha).measurable hτ
  have hdp : IsStronglyProgressive F d := stronglyProgressive_stoppedRate_zero hXa hXc hb.measurable hτ
  have hvm : Measurable (uncurry v) :=
    measurable_stoppedRate_zero hXa hXc (continuous_const.mul ha).measurable hτ
  have hdm : Measurable (uncurry d) := measurable_stoppedRate_zero hXa hXc hb.measurable hτ
  obtain ⟨hU,hUQ⟩ := boundedIntrinsicTest_martingale_bracket v d hvp hdp hvm hdm Q D hv hd
    T hCut hN hCompN hYa hYc (2*K+D*T) K hNB (ae_of_all _ fun ω t => hYK t ω) hYJ f hf hfS
  let β (t : ℝ≥0) (ω : Ω) := deriv f (Y t ω)*d t ω + (1/2 : ℝ)*iteratedDeriv 2 f (Y t ω)*v t ω
  let γ (t : ℝ≥0) (ω : Ω) := (deriv f (Y t ω))^2*v t ω
  let U (t : ℝ≥0) (ω : Ω) := f (Y t ω) - f (Y 0 ω) - vandermondeTimePrimitive β t ω
  have hβ : β = vandermondeStoppedRate X L 0 τ := by
    funext t ω
    by_cases h : 0 < t ∧ t ≤ τ ω
    · have hz := hrange ω t h.2
      have hfd := (hfe _ hz).deriv_eq
      have hfd₂ := (hfe _ hz).iteratedDeriv_eq 2
      have he : iteratedDeriv 2 (scalarLampertiPrimitive a x) =
          deriv (deriv (scalarLampertiPrimitive a x)) := by
        rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      simp only [β,d,v,vandermondeStoppedRate,zero_add,tsub_zero,h.1,h.2,and_self,ite_true,
        Y,min_eq_left h.2,hfd,hfd₂,he,L,φ,scalarDiffusionGenerator,q]
      ring
    · simp only [β,d,v,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero,add_zero]
  have hγ : γ = vandermondeStoppedRate X (fun _ => 1) 0 τ := by
    funext t ω
    by_cases h : 0 < t ∧ t ≤ τ ω
    · have hz := hrange ω t h.2
      have hfd := (hfe _ hz).deriv_eq
      simpa only [γ,v,vandermondeStoppedRate,zero_add,tsub_zero,h.1,h.2,and_self,ite_true,Y,min_eq_left h.2,hfd,q]
        using lamperti_deriv_sq_mul_two_a R hx (hseg hz)
    · simp only [γ,v,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero]
  have hUE : U = S := by
    funext t ω
    have h0 := (hfe (X 0 ω) (hrange ω 0 bot_le)).self_of_nhds
    simp only [U,S,hfe',hβ,stoppedTimePrimitive_at_zero,Y,zero_min,h0,φ]
  have hγtime (t : ℝ≥0) (ω : Ω) : vandermondeTimePrimitive γ t ω = ((min t (τ ω) : ℝ≥0):ℝ) := by
    rw [hγ,stoppedTimePrimitive_at_zero]
    simp [vandermondeTimePrimitive]
  change Martingale U F μ at hU
  change Martingale (fun t ω => U t ω*U t ω-vandermondeTimePrimitive γ t ω) F μ at hUQ
  exact ⟨hUE ▸ hU,by simpa only [hUE,hγtime] using hUQ⟩

/-- Compact localization of the intrinsic scalar law gives an actual
Lamperti martingale and its compensated square on the same basis. -/
theorem intrinsicScalar_lamperti_stopped_martingales
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (ha : Continuous a) (hb : Continuous b) {x l u : ℝ} (hx : x ∈ I)
    (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I) (T : ℝ≥0) (hT : 0 < T)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω)) (hX0 : ∀ ω, X 0 ω = x)
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (hLoc : IsLocalMartingale μ F M)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ)) t ω))
    (heq : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω + M t ω)) :
    let τ := scalarInteriorExit X l u T
    let φ := scalarLampertiPrimitive a x
    let L := scalarDiffusionGenerator a b φ
    let S := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
    Martingale S F μ ∧ Martingale (fun t ω => S t ω*S t ω - ((min t (τ ω) : ℝ≥0):ℝ)) F μ :=
  intrinsicScalar_lamperti_stopped_martingales_of_prefix R ha hb hx hlx hxu hseg T hT
    hNull hXa hXc hX0 hMa hMc hLoc hComp (heq.mono fun _ h t _ => h t)

#print axioms intrinsicScalar_lamperti_stopped_martingales
#print axioms intrinsicScalar_lamperti_stopped_martingales_of_prefix

end ExactSolIPS
