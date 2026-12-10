module

public import InterlacingDiffusions.Stochastic.CompactPrefixLamperti
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerUniformState
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

/-! The literal compact Lamperti path and the global additive equation
driven by its Brownian motion agree up to the physical stopping clock. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The uniform Euler approximation gives pathwise uniqueness on every
time prefix for the same additive drift and driving path. -/
theorem additive_equation_same_driver_eq {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β)
    {x : ℝ} {W X Y : ℝ≥0 → ℝ} (hX : Continuous X) (hY : Continuous Y) (hX₀ : X 0 = x) (hY₀ : Y 0 = x)
    {T : ℝ≥0}
    (hXeq : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      X t - X s = W t - W s + ∫ r in (s : ℝ)..(t : ℝ), β (X r.toNNReal))
    (hYeq : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      Y t - Y s = W t - W s + ∫ r in (s : ℝ)..(t : ℝ), β (Y r.toNNReal)) : ∀ t ≤ T, X t = Y t := by
  intro t ht
  by_contra h
  let ε := |X t - Y t| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  have hXe := uniformEulerState_eventually_close hβ x hX hX₀ t
    (fun s u hsu hu => hXeq s u hsu (hu.trans ht)) ε hε
  have hYe := uniformEulerState_eventually_close hβ x hY hY₀ t
    (fun s u hsu hu => hYeq s u hsu (hu.trans ht)) ε hε
  obtain ⟨n, hnX, hnY⟩ := (hXe.and hYe).exists
  have h1 := hnX (Fin.last (n + 1))
  have h2 := hnY (Fin.last (n + 1))
  simp only [uniformEulerTimes, Fin.val_last, uniformItoTime_last] at h1 h2
  have hTri := abs_sub_le (X t) (uniformEulerState β x W t n (Fin.last (n + 1))) (Y t)
  rw [abs_sub_comm] at h1
  dsimp [ε] at h1 h2
  linarith only [h1,h2,hTri,abs_pos.mpr (sub_ne_zero.mpr h)]

/-- The actual compact physical path has the same transformed trajectory
as the global additive process up to the original exit, including its
endpoint. At observations strictly before the cap their survival events
agree in the two coordinate systems. -/
theorem lamperti_additive_prefix_match {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) {c l u x : ℝ} (hc : c ∈ I)
    (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I) {T : ℝ≥0} (hT : 0 < T)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β)
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYeq : ∀ᵐ ω ∂P, Y 0 ω = scalarLampertiPrimitive a c x ∧ ∀ s t, s ≤ t → t ≤ T →
      Y t ω - Y s ω = B t ω - B s ω + ∫ r in (s : ℝ)..(t : ℝ), β (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂P, (∀ t ≤ scalarInteriorExit S.path l u T ω,
      Y t ω = scalarLampertiPrimitive a c (S.path t ω)) ∧
    ∀ t < T, (∀ s ≤ t, Y s ω ∈ Ioo (scalarLampertiPrimitive a c l) (scalarLampertiPrimitive a c u)) ↔
      t < scalarInteriorExit S.path l u T ω := by
  let φ := scalarLampertiPrimitive a c
  have hφ : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hMono : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex hφ
    intro z hz
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hz)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (interior_subset hz))))
  filter_upwards [hY,hYeq,(S.lamperti_prefix_of_regular C hC hT hlx hxu R hseg c hc).2] with ω hω hYω hSω
  let τ := scalarInteriorExit S.path l u T ω
  let X (t : ℝ≥0) := φ (S.path (min t τ) ω)
  have hτ : τ ≤ T := boundedClosedExitTime_le _ _ _
  have hX : Continuous X := (hφ.mono hseg).comp_continuous
    ((S.continuous_path ω).comp (continuous_id.min continuous_const))
    (fun t => S.prefix_bounds hT hlx hxu ω (min_le_right t τ))
  have hX₀ : X 0 = φ x := by simp [X, S.initial]
  have hXC (t : ℝ≥0) (ht : t ≤ τ) : X t - φ x = B t ω - B 0 ω +
      ∫ r in (0 : ℝ)..(t : ℝ), β (X r.toNNReal) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hh := hSω t ht
    change φ (S.path t ω) - φ x = _ at hh
    rw [show X t = φ (S.path t ω) by simp only [X, min_eq_left ht], hh]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrτ : r.toNNReal ≤ τ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    change scalarDiffusionGenerator a b φ (S.path r.toNNReal ω) = β (X r.toNNReal)
    have hXR : X r.toNNReal = φ (S.path r.toNNReal ω) := by simp only [X, min_eq_left hrτ]
    rw [hXR]
    exact (hβeq _ (S.prefix_bounds hT hlx hxu ω hrτ)).symm
  have hXE (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ τ) : X t - X s = B t ω - B s ω +
      ∫ r in (s : ℝ)..(t : ℝ), β (X r.toNNReal) := by
    have hc' : Continuous (fun r : ℝ => β (X r.toNNReal)) :=
      hβ.continuous.comp (hX.comp continuous_real_toNNReal)
    rw [← intervalIntegral.integral_interval_sub_left (hc'.intervalIntegrable 0 (t : ℝ))
      (hc'.intervalIntegrable 0 (s : ℝ))]
    linarith only [hXC t ht, hXC s (hst.trans ht)]
  have hMatch (t : ℝ≥0) (ht : t ≤ τ) : Y t ω = φ (S.path t ω) := by
    have h := additive_equation_same_driver_eq hβ hω hX hYω.1 hX₀
      (fun s t hst ht => hYω.2 s t hst (ht.trans hτ)) hXE t ht
    simpa only [X, min_eq_left ht] using h
  refine ⟨hMatch,?_⟩
  intro t ht
  constructor
  · intro hStay
    by_contra! h
    have hWall := scalarInteriorExit_terminal_eq_endpoint S.path l u T ω (S.continuous_path ω)
      (by simpa only [S.initial] using hlx) (by simpa only [S.initial] using hxu) (h.trans_lt ht)
    have hn := hStay τ h
    rw [hMatch τ le_rfl] at hn
    rcases hWall with hWall | hWall
    · rw [hWall] at hn
      exact lt_irrefl (φ l) hn.1
    · rw [hWall] at hn
      exact lt_irrefl (φ u) hn.2
  · intro hSurv s hs
    have hInside := (scalarInteriorExit_survives_iff S.path l u ht ω (S.continuous_path ω)).1 hSurv s hs
    have hI := hseg (Ioo_subset_Icc_self hInside)
    rw [hMatch s (hs.trans hSurv.le)]
    exact ⟨hMono (hseg ⟨le_rfl, hlx.le.trans hxu.le⟩) hI hInside.1,
      hMono hI (hseg ⟨hlx.le.trans hxu.le, le_rfl⟩) hInside.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
