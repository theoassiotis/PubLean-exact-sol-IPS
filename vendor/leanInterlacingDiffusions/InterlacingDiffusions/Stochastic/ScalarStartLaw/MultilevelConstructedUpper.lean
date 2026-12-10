module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerLiveRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowGlobal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelLiveReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths

/-! Construct an original upper SDER over a live lower row on the
specified Brownian basis. The Feller estimates ensure global lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ} {n : ℕ}
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) μ}

/-- An actual live upper row and its original equations on the same basis,
retaining individual adapted regulators and their physical supports. -/
structure GTConstructedUpper (C : MultilevelUpperCoefficients)
    (ξ : Ω → GTInteriorRow I (n+1)) (L : GTLiveReferenceRow μ ℱ n) where
  ref : GTLiveReferenceRow μ ℱ (n+1)
  lowerPush_adapted : StronglyAdapted ℱ ref.lowerPush
  upperPush_adapted : StronglyAdapted ℱ ref.upperPush
  lowerPush_continuous : ∀ᵐ ω ∂μ, Continuous (fun t => ref.lowerPush t ω)
  upperPush_continuous : ∀ᵐ ω ∂μ, Continuous (fun t => ref.upperPush t ω)
  initial : ∀ᵐ ω ∂μ, ref.path 0 ω = (ξ ω).val
  domain : ∀ᵐ ω ∂μ, ∀ t i, ref.path t ω i ∈ C.domain
  equation : ∀ r : Ω → ℝ≥0, Nonempty (MultilevelOriginalRowPrefix μ B hB ℱ hBa hind C.σ C.b
    (InterlacingWallIndices.unequal (n+1)) C.eL C.eU ref.path L.path ref.lowerPush ref.upperPush r)

set_option maxHeartbeats 1800000 in
/-- Construct the actual next row under the source endpoint and YW
conditions. The lower row may itself be the outcome of any preceding
rows of the array, with no autonomous lower SDE assumption. -/
theorem exists_gtConstructedUpper
    (C : MultilevelUpperCoefficients) (R : GTSourceRowRegularity I C)
    (ξ : Ω → GTInteriorRow I (n+1)) (hξ : Measurable[ℱ 0] ξ)
    (L : GTLiveReferenceRow μ ℱ n)
    (hLower : ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (interiorStrictChamber I (n+1) : Set _))
    (hInit : ∀ᵐ ω ∂μ, unequalInterlaces (ξ ω).val (L.path 0 ω))
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[ℱ 0] A) :
    Nonempty (GTConstructedUpper (B := B) (hB := hB) (hBa := hBa) (hind := hind) C ξ L) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.regular.isOpen R.regular.ordConnected R.c_mem
  obtain ⟨G⟩ := R.exists_buildGeometry E n
  let σ := fun r => Real.sqrt (2*R.a r)
  let w := InterlacingWallIndices.unequal (n+1)
  let x := fun ω => (ξ ω).val
  have hBnd (j : ℕ) : LipschitzOnWith C.L C.b (Icc (G.outerLower j) (G.outerUpper j)) :=
    C.drift_lipschitz.mono (G.outer_mem j)
  have hσ (j : ℕ) : ContinuousOn σ (Icc (G.outerLower j) (G.outerUpper j)) := by
    simpa only [R.diffusion_eq] using R.continuousOn_noise.mono (G.outer_mem j)
  have hN (j : ℕ) : ∀ p ∈ Icc (G.outerLower j) (G.outerUpper j),
      ∀ q ∈ Icc (G.outerLower j) (G.outerUpper j), p ≠ q → (σ p - σ q)^2 ≤ (C.K : ℝ)*C.ρ |p-q| := by
    intro p hp q hq hpq
    simpa only [R.diffusion_eq] using C.noise_le p (G.outer_mem j hp) q (G.outer_mem j hq) hpq
  have hY : ∀ᵐ ω ∂μ, Continuous (fun t => L.path t ω) ∧
      ∀ t, StrictMono (L.path t ω) ∧ ∀ k, L.path t ω k ∈ I := by
    filter_upwards [L.continuous,hLower] with ω hc hm
    exact ⟨hc,fun t => hm t⟩
  have hStart : ∀ᵐ ω ∂μ, (∀ i, x ω i ∈ C.domain) ∧
      (∀ i k, w.lower i = some k → L.path 0 ω k ≤ x ω i) ∧
      (∀ i k, w.upper i = some k → x ω i ≤ L.path 0 ω k) :=
    hInit.mono fun ω h => ⟨fun i => R.interior_subset ((ξ ω).property.2 i),
      InterlacingWallIndices.unequal_weak_incidence h⟩
  obtain ⟨F⟩ := exists_multilevelBuildRowCompact (P := μ) (B := B) (hB := hB)
    (hBa := hBa) (hind := hind) (σ := σ) (b := C.b) (w := w) (ξ := x)
    G hNull L.adapted hY (measurable_subtype_coe.comp hξ).stronglyMeasurable hStart
    C.modulus C.L (fun _ => C.K) hBnd hσ hN
  let S := F.toStages C.modulus C.L (fun _ => C.K) hBnd hN
  have hLife : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤ :=
    F.ae_lifetime_eq_top_of_feller R.regular R.c_mem R.k_pos R.v_mem R.left_wall R.right_wall
      R.lower_inaccessible R.upper_inaccessible
  have hReg := S.ae_global_regular hLife
  have hXC : ∀ᵐ ω ∂μ, Continuous (fun t => S.path t ω) := hReg.mono fun _ h => h.1
  obtain ⟨f,hf,hfe⟩ := exists_measurable_continuous_path_of_eval μ S.path
    (fun t => ((S.path_adapted t).mono (ℱ.le t)).measurable) hXC
  let U : GTLiveReferenceRow μ ℱ (n+1) :=
    ⟨S.path,S.lowerPush,S.upperPush,S.path_adapted,hXC,f,hf,hfe⟩
  refine ⟨⟨U,S.lowerPush_adapted,S.upperPush_adapted,
    hReg.mono (fun _ h => continuous_pi fun i => ((h.2 i).1).1),
    hReg.mono (fun _ h => continuous_pi fun i => ((h.2 i).2).1),
    ?_,S.ae_global_domain hLife,?_⟩⟩
  · exact S.path_initial (hLife.mono fun _ h => h.symm ▸ WithTop.coe_lt_top 0)
  · intro r
    rw [R.diffusion_eq]
    exact S.exists_originalRowPrefix hLife hNull L.continuous G.domain_lower G.domain_upper r

end InterlacingDiffusions.Stochastic.ScalarStartLaw
