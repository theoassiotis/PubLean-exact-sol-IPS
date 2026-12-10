module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedSymmetry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation

/-! Detailed balance for the actual maximal reflected/killable scalar law.
The common speed measure lives in the original open interval. Positive-time
one-wall laws are atomless at the reflecting endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "K" => F.realStartKernel hNull R D L hb hρ hnoise

def realTimeKernel (t : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x => K (x,t),(K).measurable.comp (measurable_id.prodMk measurable_const)⟩

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise

instance realTimeKernel_finite (t : ℝ≥0) : IsFiniteKernel (κ t) :=
  ⟨⟨1,ENNReal.one_lt_top,fun x => F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,t)⟩⟩

theorem realTimeKernel_add (s t : ℝ≥0) :
    κ (s+t) = κ t ∘ₖ κ s := by
  ext1 x
  rw [Kernel.comp_apply]
  change K (x,s+t) = (K (x,s)).bind (fun y => K (y,t))
  by_cases hx : x ∈ insert wall I
  · rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s+t) hx,
      F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s) hx]
    exact F.law_add hNull R D L hb hρ hnoise ⟨x,hx⟩ s t
  · rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,s+t) hx,
      F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,s) hx]
    simp

theorem realTimeKernel_zero_of_mem {x : ℝ} (hx : x ∈ insert wall I) :
    κ 0 x = Measure.dirac x := by
  change K (x,0) = _
  rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,0) hx,F.law_zero]

theorem realTimeKernel_interior_compl_eq_zero (t : ℝ≥0) {x : ℝ} (hx : x ∈ I) :
    κ t x Iᶜ = 0 := by
  by_cases ht : 0 < t
  · let z : ↑(insert wall I : Set ℝ) := ⟨x,Or.inr hx⟩
    change K (x,t) Iᶜ = _
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,t) z.property]
    have hsub : Iᶜ ⊆ (insert wall I)ᶜ ∪ {wall} := by
      intro y hy
      by_cases h : y = wall
      · exact Or.inr (mem_singleton_iff.mpr h)
      · exact Or.inl fun hz => (Set.mem_insert_iff.mp hz).elim h hy
    exact measure_mono_null hsub (measure_union_null
      (F.law_compl_eq_zero R z t) (F.law_singleton_eq_zero R D z ht wall))
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    rw [ht0,F.realTimeKernel_zero_of_mem hNull R D L hb hρ hnoise (Or.inr hx),
      Measure.dirac_apply' _ R.isOpen.measurableSet.compl,
      indicator_of_notMem (show x ∉ Iᶜ from fun h => h hx)]

theorem speedPairMeasure_compl_eq_zero {c k : ℝ} (t : ℝ≥0) :
    (scalarSpeedMeasure a b I c k ⊗ₘ κ t) (I ×ˢ I)ᶜ = 0 := by
  rw [Measure.compProd_apply (R.isOpen.measurableSet.prod R.isOpen.measurableSet).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)] with x hx
  have hs : Prod.mk x ⁻¹' (I ×ˢ I)ᶜ = Iᶜ := by
    ext y
    simp [hx]
  simp only [hs,F.realTimeKernel_interior_compl_eq_zero hNull R D L hb hρ hnoise t hx,Pi.zero_apply]

/-- Exact reversible pair measure of the continued one-wall path at every
time, with no symmetry premise supplied to the theorem. -/
theorem speedPairMeasure_swap {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (t : ℝ≥0) :
    Measure.map Prod.swap (scalarSpeedMeasure a b I c k ⊗ₘ κ t) =
      scalarSpeedMeasure a b I c k ⊗ₘ κ t := by
  obtain ⟨E'⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  exact speedPairMeasure_swap_of_compactTests R hc hk (κ t) E'
    (F.speedPairMeasure_compl_eq_zero hNull R D L hb hρ hnoise t)
    (fun f g hfC hgC hfI hgI hf hg =>
      F.realStartKernel_speed_symmetry_compactTests hNull R D L hb hρ hnoise
        hc hk f g hfC hgC hfI hgI hf hg t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
