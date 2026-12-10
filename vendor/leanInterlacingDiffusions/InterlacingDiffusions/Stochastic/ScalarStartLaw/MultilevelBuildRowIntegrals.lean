module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowData
public import MatrixBougerol.ContinuousLocalItoLocality

/-! The literal patch retains the original drift and the canonical
stochastic integral on every finite prefix when the clocks are cofinal. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowStages

variable {Ω ι κ : Type*} [Fintype ι] [LT κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {D : Set ℝ} {w : InterlacingWallIndices ι κ}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {eL eU : Option ℝ}
  (S : MultilevelBuildRowStages P B hB ℱ hBa hind σ b D w ξ Y eL eU)

private theorem continuous_of_compact_prefixes {α : Type*} [TopologicalSpace α] {f : ℝ≥0 → α}
    (h : ∀ T, ContinuousOn f (Iic T)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  have ht : t < t+1 := lt_add_of_pos_right _ zero_lt_one
  exact (h (t+1) t ht.le).continuousAt (Iic_mem_nhds ht)

theorem ae_global_regular (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) :
    ∀ᵐ ω ∂P, Continuous (fun t => S.path t ω) ∧
      ∀ i, (Continuous (fun t => S.lowerPush t ω i) ∧
        Monotone (fun t => S.lowerPush t ω i) ∧ S.lowerPush 0 ω i = 0) ∧
      (Continuous (fun t => S.upperPush t ω i) ∧
        Monotone (fun t => S.upperPush t ω i) ∧ S.upperPush 0 ω i = 0) := by
  filter_upwards [hCofinal,S.regular_before_lifetime,S.patch_eq,
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (S.equation j i).lower_zero.and (S.equation j i).upper_zero]
    with ω hco hr hp hz
  have hLife (T : ℝ≥0) : (T : WithTop ℝ≥0) < S.lifetime ω := hco.symm ▸ WithTop.coe_lt_top T
  have hT (T : ℝ≥0) := hr T (hLife T)
  refine ⟨continuous_of_compact_prefixes fun T => (hT T).1,fun i => ?_⟩
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff 0 ω).mp (hLife 0)
  have h0 := hp j hj 0 hj.le i
  refine ⟨⟨?_,?_,h0.2.1.symm.trans (hz j i).1⟩,⟨?_,?_,h0.2.2.symm.trans (hz j i).2⟩⟩
  · exact continuous_of_compact_prefixes fun T => (continuousOn_pi.mp (hT T).2.1) i
  · intro s t hst
    exact (hT t).2.2.2.1 i hst le_rfl hst
  · exact continuous_of_compact_prefixes fun T => (continuousOn_pi.mp (hT T).2.2.1) i
  · intro s t hst
    exact (hT t).2.2.2.2 i hst le_rfl hst

theorem ae_global_domain (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ t i, S.path t ω i ∈ D := by
  filter_upwards [hCofinal,S.domain_before_lifetime] with ω hc hd t
  exact hd t (hc.symm ▸ WithTop.coe_lt_top t)

/-- Actual compact integrands that read the same original coefficient
on their positive prefixes have an adapted, locally literal patch. -/
private theorem patch_coefficient (i : ι) (f : ℝ → ℝ) (g : ℕ → ℝ≥0 → Ω → ℝ)
    (hg : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ S.clock j ω, g j t ω = f ((S.equation j i).path t ω)) :
    ∀ᵐ ω ∂P, ∀ j, 0 < S.clock j ω → ∀ t ≤ S.clock j ω,
      ywLifetimePatch g t ω = f (S.path t ω i) ∧ ywLifetimePatch g t ω = g j t ω := by
  filter_upwards [ae_all_iff.mpr hg,S.patch_eq,S.clock_mono] with ω hc hp hm j hj t ht
  have he : ∀ᶠ m in atTop, g m t ω = f (S.path t ω i) := by
    filter_upwards [eventually_ge_atTop j] with m hjm
    have hm₀ := hm hjm
    exact (hc m t (ht.trans hm₀)).trans
      (congrArg f (hp m (hj.trans_le hm₀) t (ht.trans hm₀) i).1)
  have hf : ywLifetimePatch g t ω = f (S.path t ω i) := by
    change limsup (fun m => g m t ω) atTop = _
    rw [limsup_congr he,limsup_const]
  refine ⟨hf,hf.trans ?_⟩
  rw [hc j t ht,(hp j hj t ht i).1]

def noise (i : ι) : ℝ≥0 → Ω → ℝ := ywLifetimePatch (fun j => (S.equation j i).noise)

def drift (i : ι) : ℝ≥0 → Ω → ℝ := ywLifetimePatch (fun j => (S.equation j i).drift)

theorem noise_adapted (i : ι) : StronglyAdapted ℱ (S.noise i) :=
  ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (S.equation j i).noise_adapted)

theorem drift_adapted (i : ι) : StronglyAdapted ℱ (S.drift i) :=
  ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (S.equation j i).drift_adapted)

theorem ae_noise_prefix (i : ι) :
    ∀ᵐ ω ∂P, ∀ j, 0 < S.clock j ω → ∀ t ≤ S.clock j ω,
      S.noise i t ω = σ (S.path t ω i) ∧ S.noise i t ω = (S.equation j i).noise t ω :=
  S.patch_coefficient i σ _ (fun j => (S.equation j i).noise_prefix)

theorem ae_drift_prefix (i : ι) :
    ∀ᵐ ω ∂P, ∀ j, 0 < S.clock j ω → ∀ t ≤ S.clock j ω,
      S.drift i t ω = b (S.path t ω i) ∧ S.drift i t ω = (S.equation j i).drift t ω :=
  S.patch_coefficient i b _ (fun j => (S.equation j i).drift_prefix)

theorem ae_global_noise (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => S.noise i t ω) ∧ ∀ t, S.noise i t ω = σ (S.path t ω i) := by
  filter_upwards [hCofinal,S.ae_noise_prefix i,ae_all_iff.mpr fun j => (S.equation j i).noise_continuous]
    with ω hc hn hnc
  have hStage (T : ℝ≥0) := (S.lt_lifetime_iff T ω).mp (hc.symm ▸ WithTop.coe_lt_top T)
  constructor
  · apply continuous_of_compact_prefixes
    intro T
    obtain ⟨j,hj⟩ := hStage T
    exact (hnc j).continuousOn.congr
      (fun t ht => (hn j (bot_le.trans_lt hj) t (ht.trans hj.le)).2)
  · intro t
    obtain ⟨j,hj⟩ := hStage t
    exact (hn j (bot_le.trans_lt hj) t hj.le).1

theorem ae_global_drift (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => S.drift i t ω) ∧ ∀ t, S.drift i t ω = b (S.path t ω i) := by
  filter_upwards [hCofinal,S.ae_drift_prefix i,ae_all_iff.mpr fun j => (S.equation j i).drift_continuous]
    with ω hc hd hdc
  have hStage (T : ℝ≥0) := (S.lt_lifetime_iff T ω).mp (hc.symm ▸ WithTop.coe_lt_top T)
  constructor
  · apply continuous_of_compact_prefixes
    intro T
    obtain ⟨j,hj⟩ := hStage T
    exact (hdc j).continuousOn.congr
      (fun t ht => (hd j (bot_le.trans_lt hj) t (ht.trans hj.le)).2)
  · intro t
    obtain ⟨j,hj⟩ := hStage t
    exact (hd j (bot_le.trans_lt hj) t hj.le).1

theorem ae_global_equation (hCofinal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) (i : ι) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, S.path T ω i - S.path 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), S.drift i r.toNNReal ω) -
      (S.lowerPush T ω i - S.upperPush T ω i) =
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (S.noise i) (S.noise_adapted i)
        ((S.ae_global_noise hCofinal i).mono fun _ h => h.1) T ω := by
  let hn := (S.ae_global_noise hCofinal i).mono fun _ h => h.1
  have hIto (j : ℕ) := continuousLocalIto_prefix_locality (hB i) ℱ (hBa i) (hind i)
    (S.noise i) (S.equation j i).noise (S.noise_adapted i) (S.equation j i).noise_adapted
    hn (S.equation j i).noise_continuous
  filter_upwards [hCofinal,S.patch_eq,S.ae_noise_prefix i,S.ae_drift_prefix i,
    ae_all_iff.mpr hIto,ae_all_iff.mpr fun j => (S.equation j i).integral_equation]
    with ω hc hp hN hD hI hEq T
  obtain ⟨j,hj⟩ := (S.lt_lifetime_iff T ω).mp (hc.symm ▸ WithTop.coe_lt_top T)
  have hpos : 0 < S.clock j ω := bot_le.trans_lt hj
  have hx := hp j hpos T hj.le i
  have h0 := hp j hpos 0 hpos.le i
  have hDrift :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), S.drift i r.toNNReal ω) =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), (S.equation j i).drift r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact (hD j hpos _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hj.le)).2
  rw [← hx.1,← h0.1,← hx.2.1,← hx.2.2,hDrift,hI j T (fun t ht => (hN j hpos t (ht.trans hj.le)).2) T le_rfl]
  exact hEq j T hj.le

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowStages
