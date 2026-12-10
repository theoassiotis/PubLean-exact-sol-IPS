module

public import InterlacingDiffusions.Stochastic.OneWallInitialLocalizationData
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall

/-! Canonical prefix equations pasted on a countable time-zero partition.
The chosen branch retains the original Brownian driver and actual pushes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} (index : Ω → ℕ) (hi : Measurable[ℱ 0] index)

include hi in
/-- The selected branch clock is an actual stopping time on the original
space, including on branches with probability zero. -/
theorem isStoppingTime_initial_nat_select (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) :
    IsStoppingTime ℱ (fun ω => τ (index ω) ω) := by
  intro t
  have hE : {ω | τ (index ω) ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ n, {ω | index ω = n} ∩ {ω | τ n ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨index ω,rfl,h⟩, fun ⟨_,rfl,h⟩ => h⟩
  rw [hE]
  exact MeasurableSet.iUnion fun n => ((hi.mono (ℱ.mono bot_le) le_rfl)
    (measurableSet_singleton n)).inter (hτ n t)

include hi in
theorem adapted_initial_nat_select {A : Type*} [MeasurableSpace A] (X : ℕ → ℝ≥0 → Ω → A)
    (hX : ∀ k, Adapted ℱ (X k)) : Adapted ℱ (fun t ω => X (index ω) t ω) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hi' : Measurable index := hi.mono (ℱ.mono bot_le) le_rfl
  have hm : Measurable (fun p : Ω × ℕ => X p.2 t p.1) :=
    measurable_from_prod_countable_left fun k => hX k t
  exact hm.comp (measurable_id.prodMk hi')

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {τ : ℕ → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem ae_select_initial_nat
    {p : ℕ → Ω → Prop} (hp : ∀ k, ∀ᵐ ω ∂P, p k ω) :
    ∀ᵐ ω ∂P, p (index ω) ω :=
  (ae_all_iff.mpr hp).mono fun ω h => h (index ω)

/-- Exact selected autonomous prefix. All branch equations are constructed
with the same driver and filtration, so canonical Itô locality applies. -/
def UnreflectedPrefixEquation.pasteInitialNat
    (S : ∀ k, UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (τ k)) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (fun ω => τ (index ω) ω) := by
  let K : ℝ≥0 → Ω → ℝ := fun t ω => (S (index ω)).noise t ω
  have hKa : StronglyAdapted ℱ K :=
    stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).noise) (fun k => (S k).noise_adapted)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    ae_select_initial_nat index (fun k => (S k).noise_continuous)
  have hLoc (k : ℕ) := continuousLocalIto_prefix_locality_imp
    (hB := hB) (hBa := hBa) (hind := hind) (S k).noise K
    (S k).noise_adapted hKa (S k).noise_continuous hKc
  refine {
    path := fun t ω => (S (index ω)).path t ω
    noise := K
    drift := fun t ω => (S (index ω)).drift t ω
    adapted := stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).path) (fun k => (S k).adapted)
    continuous_path := ae_select_initial_nat index (fun k => (S k).continuous_path)
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).drift)
      (fun k => (S k).drift_adapted)
    drift_continuous := ae_select_initial_nat index (fun k => (S k).drift_continuous)
    drift_integrable := ae_select_initial_nat index (fun k => (S k).drift_integrable)
    noise_prefix := ae_select_initial_nat index (fun k => (S k).noise_prefix)
    drift_prefix := ae_select_initial_nat index (fun k => (S k).drift_prefix)
    integral_equation := ?_ }
  filter_upwards [ae_select_initial_nat index (fun k => (S k).integral_equation),
    ae_select_initial_nat index hLoc] with ω he hl t ht
  exact (he t ht).trans (hl t (fun _ _ => rfl) t le_rfl)

/-- Exact selected reflected prefix, including both increasing regulators
and their Stieltjes contact restrictions at the selected cutoff. -/
def ReflectedPrefixEquation.pasteInitialNat
    {lo hiWall : ℕ → Ω → C(ℝ≥0, ℝ)}
    (S : ∀ k, ReflectedPrefixEquation P B hB ℱ hBa hind σ b (lo k) (hiWall k) (τ k)) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (fun ω => lo (index ω) ω) (fun ω => hiWall (index ω) ω) (fun ω => τ (index ω) ω) := by
  let K : ℝ≥0 → Ω → ℝ := fun t ω => (S (index ω)).noise t ω
  have hKa : StronglyAdapted ℱ K :=
    stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).noise) (fun k => (S k).noise_adapted)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    ae_select_initial_nat index (fun k => (S k).noise_continuous)
  have hLoc (k : ℕ) := continuousLocalIto_prefix_locality_imp
    (hB := hB) (hBa := hBa) (hind := hind) (S k).noise K
    (S k).noise_adapted hKa (S k).noise_continuous hKc
  refine {
    path := fun t ω => (S (index ω)).path t ω
    noise := K
    drift := fun t ω => (S (index ω)).drift t ω
    lowerPush := fun ω => (S (index ω)).lowerPush ω
    upperPush := fun ω => (S (index ω)).upperPush ω
    adapted := stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).path) (fun k => (S k).adapted)
    continuous_path := ae_select_initial_nat index (fun k => (S k).continuous_path)
    continuous_lower := ae_select_initial_nat index (fun k => (S k).continuous_lower)
    continuous_upper := ae_select_initial_nat index (fun k => (S k).continuous_upper)
    lower_zero := ae_select_initial_nat index (fun k => (S k).lower_zero)
    upper_zero := ae_select_initial_nat index (fun k => (S k).upper_zero)
    regulator_adapted := stronglyAdapted_initial_nat_select ℱ index hi
      (fun k t ω => (S k).lowerPush ω t - (S k).upperPush ω t) (fun k => (S k).regulator_adapted)
    lower_bound := ae_select_initial_nat index (fun k => (S k).lower_bound)
    upper_bound := ae_select_initial_nat index (fun k => (S k).upper_bound)
    lower_contact := ae_select_initial_nat index (fun k => (S k).lower_contact)
    upper_contact := ae_select_initial_nat index (fun k => (S k).upper_contact)
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := stronglyAdapted_initial_nat_select ℱ index hi (fun k => (S k).drift)
      (fun k => (S k).drift_adapted)
    drift_continuous := ae_select_initial_nat index (fun k => (S k).drift_continuous)
    drift_integrable := ae_select_initial_nat index (fun k => (S k).drift_integrable)
    noise_prefix := ae_select_initial_nat index (fun k => (S k).noise_prefix)
    drift_prefix := ae_select_initial_nat index (fun k => (S k).drift_prefix)
    integral_equation := ?_ }
  filter_upwards [ae_select_initial_nat index (fun k => (S k).integral_equation),
    ae_select_initial_nat index hLoc] with ω he hl t ht
  exact (he t ht).trans (hl t (fun _ _ => rfl) t le_rfl)

end InterlacingDiffusions.Stochastic
