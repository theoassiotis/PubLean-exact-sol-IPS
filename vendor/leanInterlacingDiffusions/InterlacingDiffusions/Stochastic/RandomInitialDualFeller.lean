module

public import InterlacingDiffusions.Stochastic.RandomInitialDualEndpoint
public import InterlacingDiffusions.Stochastic.RandomInitialDualFellerMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerPhysicalDeathSide

/-! A finite physical exit of the actual random-initial dual can occur only
on a side whose primal Feller accessibility integral is infinite. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

/-- The actual finite-lifetime endpoint trace on the lower side forces
actual late spatial cutoffs to use the lower compact boundary. -/
theorem lower_endpoint_ae_subset_cutoff_arrival
    (R : ScalarDiffusionRegularOn a b I) :
    {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)} ≤ᵐ[P]
      {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
        ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=E.lower n} := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint R,F.clock_tendsto_finite_lifetime,
    F.finite_lifetime_spatial_exit] with ω ht hc he hω
  obtain ⟨L,hL,hs⟩ := hω
  have hlim := (ht L hL).comp (hc L hL)
  have hbelow := hlim.eventually (isOpen_Iio.mem_nhds hs)
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  refine ⟨L,hL,?_⟩
  filter_upwards [hbelow,eventually_ge_atTop N] with n hn hnN
  have hsp := he L hL n (hN.trans_le (scalarInteriorHorizon_monotone hnN))
  rcases hsp with hleft | hright
  · exact hleft
  · have hr : F.path (F.clock n ω) ω < x := EReal.coe_lt_coe_iff.mp hn
    rw [hright] at hr
    exact False.elim ((not_lt_of_ge (E.upper_initial n).le) hr)

/-- Symmetric upper endpoint-to-actual-cutoff event inclusion. -/
theorem upper_endpoint_ae_subset_cutoff_arrival
    (R : ScalarDiffusionRegularOn a b I) :
    {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω} ≤ᵐ[P]
      {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
        ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=E.upper n} := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint R,F.clock_tendsto_finite_lifetime,
    F.finite_lifetime_spatial_exit] with ω ht hc he hω
  obtain ⟨L,hL,hs⟩ := hω
  have hlim := (ht L hL).comp (hc L hL)
  have habove := hlim.eventually (isOpen_Ioi.mem_nhds hs)
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  refine ⟨L,hL,?_⟩
  filter_upwards [habove,eventually_ge_atTop N] with n hn hnN
  rcases he L hL n (hN.trans_le (scalarInteriorHorizon_monotone hnN)) with hleft | hright
  · have hr : x < F.path (F.clock n ω) ω := EReal.coe_lt_coe_iff.mp hn
    rw [hleft] at hr
    exact False.elim ((not_lt_of_ge (E.lower_initial n).le) hr)
  · exact hright

/-- Divergence of the lower original Feller integral excludes finite lower
endpoint arrival for the actual random-initial path. -/
theorem ae_lower_endpoint_excluded_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      ¬ F.endpoint ω < (x : EReal) := by
  filter_upwards [F.lower_endpoint_ae_subset_cutoff_arrival R,
    F.ae_no_feller_cutoff_arrival R hc hk hv E.lower
      (E.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R hc hk hv hSigma)]
    with ω hArrival hNo L hL hSide
  obtain ⟨U,hU,he⟩ := hArrival ⟨L,hL,hSide⟩
  exact hNo U hU he

/-- Divergence of the upper original Feller integral excludes finite upper
endpoint arrival for the actual random-initial path. -/
theorem ae_upper_endpoint_excluded_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      ¬ (x : EReal) < F.endpoint ω := by
  filter_upwards [F.upper_endpoint_ae_subset_cutoff_arrival R,
    F.ae_no_feller_cutoff_arrival R hc hk hv E.upper
      (E.fellerPotential_upper_tendsto_of_upperSigma_eq_top R hc hk hv hSigma)]
    with ω hArrival hNo L hL hSide
  obtain ⟨U,hU,he⟩ := hArrival ⟨L,hL,hSide⟩
  exact hNo U hU he

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  {ξ : Ω → ℝ} (Y : RandomInitialInteriorFamily P B hB ℱ hBa hind a (fun r => deriv a r-b r) E ξ)
  (R : ScalarDiffusionRegularOn a b I)

include R in
/-- The only possible physical dual exit rows are those with the matching
primal infinite Σ. This keeps the two endpoint conventions distinct. -/
theorem dual_finite_lifetime_endpoint_of_nonregular {c k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      (Y.endpoint ω = scalarAbsorbingLower I ∧ scalarFellerLowerSigma a b I c k v = ⊤) ∨
      (Y.endpoint ω = scalarAbsorbingUpper I ∧ scalarFellerUpperSigma a b I c k v = ⊤) := by
  have hX : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hk' : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hLower : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      Y.endpoint ω = scalarAbsorbingLower I → scalarFellerLowerSigma a b I c k v = ⊤ := by
    rcases hl with h | h
    · exact Eventually.of_forall fun _ _ _ _ => h
    · have hNo := Y.ae_lower_endpoint_excluded_of_fellerSigma_eq_top R.dual hc hk' hv
        ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans h)
      exact hNo.mono fun ω hNo T hζ hz =>
        (hNo T hζ (hz ▸ scalarAbsorbingLower_lt_coe R.isOpen hX)).elim
  have hUpper : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      Y.endpoint ω = scalarAbsorbingUpper I → scalarFellerUpperSigma a b I c k v = ⊤ := by
    rcases hu with h | h
    · exact Eventually.of_forall fun _ _ _ _ => h
    · have hNo := Y.ae_upper_endpoint_excluded_of_fellerSigma_eq_top R.dual hc hk' hv
        ((R.dual_fellerUpperSigma_eq_upperN hc hk hv).trans h)
      exact hNo.mono fun ω hNo T hζ hz =>
        (hNo T hζ (hz ▸ coe_lt_scalarAbsorbingUpper R.isOpen hX)).elim
  filter_upwards [Y.finite_lifetime_endpoint_boundary R.dual,hLower,hUpper] with ω hb hL hU T hT
  rcases eq_endpoint_of_mem_interior_closure R.ordConnected (hb T hT).1 (hb T hT).2 with he | he
  · exact Or.inl ⟨he,hL T hT he⟩
  · exact Or.inr ⟨he,hU T hT he⟩

end

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
