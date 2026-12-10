module

public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianAdditiveExistence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerOpenComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LampertiAdditivePrefixLaw

/-! On a strictly interior compact chart, the weighted Brownian comparison
applies to the original physical paths killed at their chart boundary or
their first mutual collision. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- For a fixed compact-chart extension of the Lamperti drift, the
physical collision-killed paths dominate the weighted Brownian reference.
The same extension and constants work for all starts and horizons. -/
theorem compactLamperti_rank_killed_test_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : Fin r → ℝ) (hx : ∀ i, x i ∈ Ioo l u) {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := φ (x i) + B i t ω - B i 0 ω
    ∀ (H : (Fin r → ℝ) → ℝ≥0∞), Continuous H →
      ∀ C : ℝ≥0, (∀ z, H z ≤ (C : ℝ≥0∞)) →
      (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
        ({ω | ∀ t ≤ T, Z t ω ∈ interiorStrictChamber (Ioo (φ l) (φ u)) r}.indicator
          (fun ω => H (Z T ω))) ω ∂P) ≤
      ∫⁻ ω, ({ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo l u) r}.indicator
        (fun ω => H (fun i => φ (X T ω i)))) ω ∂P := by
  classical
  dsimp only
  let φ := scalarLampertiPrimitive a c
  let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) r
  let V := interiorStrictChamber (Ioo l u) r
  obtain ⟨Y,hYa,hYc,hYeq⟩ := exists_bounded_brownian_additive_equation hB ℱ hBa hind hβ hM (fun i => φ (x i))
  have hYeq' : ∀ᵐ ω ∂P, Y 0 ω = (fun i => φ (x i)) ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i) :=
    hYeq.mono fun _ h => ⟨h.1, fun i s t hs _ => h.2 i s t hs⟩
  have hPrefix (i : Fin r) := lamperti_additive_prefix_match R hc (hx i).1 (hx i).2 hseg (hT.trans hTC)
    (S i) D (hD i) hβ hβeq (fun t ω => Y t ω i) (hYc.mono fun _ hh => (continuous_apply i).comp hh)
    (hYeq.mono fun _ h => ⟨congrFun h.1 i, fun s t hs _ => h.2 i s t hs⟩)
  have hMono : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex (R.lampertiPrimitive_contDiffOn hc).continuousOn
    intro z hz
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hz)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (interior_subset hz))))
  intro H hH C hHC
  have hCompare := lintegral_brownianEuler_open_survival_comparison hB ℱ hBa hind hInd hβ hM
    (fun i => φ (x i)) hT Y (fun t => ((hYa t).mono (ℱ.le t)).aemeasurable) hYc hYeq'
    (isOpen_interiorStrictChamber isOpen_Ioo r : IsOpen U) hH hHC
  refine hCompare.trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr hPrefix] with ω hp
  have hGeom : (∀ t ≤ T, Y t ω ∈ U) ↔ ∀ t ≤ T, X t ω ∈ V := by
    have hPhysical (i : Fin r) := scalarInteriorExit_survives_iff (S i).path l u hTC ω ((S i).continuous_path ω)
    have hConvert (h : ∀ i, T < scalarInteriorExit (S i).path l u Tcap ω) (t : ℝ≥0) (ht : t ≤ T) :
        (Y t ω ∈ U) ↔ X t ω ∈ V := by
      have hEq (i : Fin r) : Y t ω i = φ (X t ω i) := (hp i).1 t (ht.trans (h i).le)
      have hX (i : Fin r) : X t ω i ∈ Ioo l u := (hPhysical i).1 (h i) t ht
      have hY (i : Fin r) : Y t ω i ∈ Ioo (φ l) (φ u) := ((hp i).2 T hTC).2 (h i) t ht
      have hI (i : Fin r) : X t ω i ∈ I := hseg (Ioo_subset_Icc_self (hX i))
      change (StrictMono (Y t ω) ∧ _) ↔ (StrictMono (X t ω) ∧ _)
      constructor
      · rintro ⟨hm,_⟩
        refine ⟨fun i j hij => ?_,hX⟩
        have hc := hm hij
        rw [hEq i,hEq j] at hc
        exact lt_of_not_ge (fun hge => not_le_of_gt hc (hMono.monotoneOn (hI j) (hI i) hge))
      · rintro ⟨hm,_⟩
        refine ⟨fun i j hij => ?_,hY⟩
        rw [hEq i,hEq j]
        exact hMono (hI i) (hI j) (hm hij)
    constructor
    · intro h t ht
      have hSurv (i : Fin r) := ((hp i).2 T hTC).1 (fun s hs => (h s hs).2 i)
      exact (hConvert hSurv t ht).1 (h t ht)
    · intro h t ht
      have hSurv (i : Fin r) := (hPhysical i).2 (fun s hs => (h s hs).2 i)
      exact (hConvert hSurv t ht).2 (h t ht)
  simp only [indicator_apply, mem_ofPred_eq]
  change (if ∀ t ≤ T, Y t ω ∈ U then H (Y T ω) else 0) =
    (if ∀ t ≤ T, X t ω ∈ V then H (fun i => φ (X T ω i)) else 0)
  by_cases hLive : ∀ t ≤ T, X t ω ∈ V
  · rw [ite_eq_left (hGeom.mpr hLive), ite_eq_left hLive]
    congr 1
    funext i
    apply (hp i).1
    exact ((scalarInteriorExit_survives_iff (S i).path l u hTC ω ((S i).continuous_path ω)).2
      (fun t ht => (hLive t ht).2 i)).le
  · rw [ite_eq_right (fun h => hLive (hGeom.mp h)), ite_eq_right hLive]

/-- The two source (YW) drift bounds supply the fixed chart extension
needed in the actual collision-killed comparison. -/
theorem exists_compactLamperti_rank_killed_test_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l < u) (hseg : Icc l u ⊆ I)
    (x : Fin r → ℝ) (hx : ∀ i, x i ∈ Ioo l u) {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := φ (x i) + B i t ω - B i 0 ω
    ∃ (L M : ℝ≥0), ∀ (H : (Fin r → ℝ) → ℝ≥0∞), Continuous H →
      ∀ C : ℝ≥0, (∀ z, H z ≤ (C : ℝ≥0∞)) →
      (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
        ({ω | ∀ t ≤ T, Z t ω ∈ interiorStrictChamber (Ioo (φ l) (φ u)) r}.indicator
          (fun ω => H (Z T ω))) ω ∂P) ≤
      ∫⁻ ω, ({ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo l u) r}.indicator
        (fun ω => H (fun i => φ (X T ω i)))) ω ∂P := by
  obtain ⟨β, L, M, hβ, hM, hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hd hc hlu.le hseg
  exact ⟨L,M,compactLamperti_rank_killed_test_comparison hB ℱ hBa hind hInd R hc hseg
    hβ hM hβeq x hx hT hTC S D hD⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
