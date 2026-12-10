module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularWallCompactClock
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction

/-! The live row of a regular reflecting chart is in its interior at
each fixed positive time. The artificial-side restrictions come from
the literal compact clock. The genuine-side restrictions come from the
fixed-time atomlessness of the actual reflected equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

section Compact

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lo hi : ι → Ω → C(ℝ≥0,ℝ)} {r : ι → Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b (lo i) (hi i) (r i))
  {pL pU : ι → Bool} {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {l u : ℝ}

local notation "X" => fun t ω i => ReflectedPrefixEquation.path (S i) t ω
local notation "κ" => regularWallCompactClock pL pU q T l u X

private theorem ae_interior_at_fixedTime_of_unitNoise
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hσpos : ∀ z ∈ Icc l u, 0 < σ z) (hNorm : ∀ z ∈ Icc l u, deriv f z * σ z = 1)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (hq₀ : ∀ᵐ ω ∂P, 0 ≤ q 0 ω)
    (hStart : ∀ᵐ ω ∂P, ∀ i, (S i).path 0 ω ∈ Icc l u)
    (hCover : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ r i ω)
    (hLower : ∀ i, pL i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, lo i ω s = l)
    (hUpper : ∀ i, pU i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, hi i ω s = u)
    {t : ℝ≥0} (ht : 0 < t)
    (hSep : ∀ᵐ ω ∂P, t ≤ κ ω → ∀ i, lo i ω t < hi i ω t) :
    ∀ᵐ ω ∂P,
      (t ≤ κ ω → ∀ i, (pL i = true → l < (S i).path t ω) ∧ (pU i = true → (S i).path t ω < u)) ∧
      (t < κ ω → ∀ i, (S i).path t ω ∈ Ioo l u) := by
  have hRange := ReflectedPrefixEquation.regularWallCompactClock_within S hqc hq₀ hStart hCover hLower hUpper
  have hNoAtom (i : ι) : ∀ᵐ ω ∂P, (¬ (t ≤ κ ω ∧ lo i ω t = l ∧ lo i ω t < hi i ω t ∧ (S i).path t ω = l)) ∧
      (¬ (t ≤ κ ω ∧ hi i ω t = u ∧ lo i ω t < hi i ω t ∧ (S i).path t ω = u)) := by
    let A := (S i).restrictPrefix κ (hCover i) (lo i) (hi i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hPath : A.path = (S i).path := rfl
    have h := A.fixedTime_compactEndpoint_null_of_C2 f hf hb hσ hσpos hNorm
      (hRange.mono fun _ h s hs => h s hs i) ht
    have hlo : ∀ᵐ ω ∂P, ¬ (t ≤ κ ω ∧ lo i ω t = l ∧ lo i ω t < hi i ω t ∧ (S i).path t ω = l) :=
      ae_iff.mpr (by simpa only [not_not,hPath] using h.1)
    have hhi : ∀ᵐ ω ∂P, ¬ (t ≤ κ ω ∧ hi i ω t = u ∧ lo i ω t < hi i ω t ∧ (S i).path t ω = u) :=
      ae_iff.mpr (by simpa only [not_not,hPath] using h.2)
    exact hlo.and hhi
  have hPhysical (i : ι) : ∀ᵐ ω ∂P, t ≤ κ ω →
      (pL i = true → l < (S i).path t ω) ∧ (pU i = true → (S i).path t ω < u) := by
    have hL : ∀ᵐ ω ∂P, t ≤ κ ω → pL i = true → l < (S i).path t ω := by
      by_cases hp : pL i = true
      · filter_upwards [hCover i,hLower i hp,hNoAtom i,hSep,hRange] with ω hCut hWall hAtom hSepω hR hTime _
        have hLe := (hR t hTime i).1
        exact lt_of_le_of_ne hLe fun he =>
          hAtom.1 ⟨hTime,hWall t (hTime.trans hCut),hSepω hTime i,he.symm⟩
      · exact Eventually.of_forall fun _ _ h => (hp h).elim
    have hU : ∀ᵐ ω ∂P, t ≤ κ ω → pU i = true → (S i).path t ω < u := by
      by_cases hp : pU i = true
      · filter_upwards [hCover i,hUpper i hp,hNoAtom i,hSep,hRange] with ω hCut hWall hAtom hSepω hR hTime _
        have hLe := (hR t hTime i).2
        exact lt_of_le_of_ne hLe fun he =>
          hAtom.2 ⟨hTime,hWall t (hTime.trans hCut),hSepω hTime i,he⟩
      · exact Eventually.of_forall fun _ _ h => (hp h).elim
    filter_upwards [hL,hU] with ω hl hu hs
    exact ⟨hl hs,hu hs⟩
  filter_upwards [ae_all_iff.mpr hPhysical] with ω hp
  refine ⟨fun hs i => hp i hs,fun hs i => ?_⟩
  have hArt := regularWallCompactClock_strict_before hs i
  constructor
  · cases h : pL i with
    | false => exact hArt.1 h
    | true => exact (hp i hs.le).1 h
  · cases h : pU i with
    | false => exact hArt.2 h
    | true => exact (hp i hs.le).2 h

variable {a : ℝ → ℝ}
  (Sₐ : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2*a z)) b (lo i) (hi i) (r i))

local notation "Xₐ" => fun t ω i => ReflectedPrefixEquation.path (Sₐ i) t ω
local notation "κₐ" => regularWallCompactClock pL pU q T l u Xₐ

/-- In a chart containing one finite regular endpoint, a genuine physical
wall has no atom even on the closed prefix. On the strictly surviving
prefix, every upper coordinate is in the open chart. -/
theorem regularWallCompactClock_ae_interior_at_fixedTime_of_bcPlus
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (reflectLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if reflectLower then l else u))
    (hdom : Icc l u \ {if reflectLower then l else u} ⊆ I)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (hq₀ : ∀ᵐ ω ∂P, 0 ≤ q 0 ω)
    (hStart : ∀ᵐ ω ∂P, ∀ i, (Sₐ i).path 0 ω ∈ Icc l u)
    (hCover : ∀ i, ∀ᵐ ω ∂P, κₐ ω ≤ r i ω)
    (hLower : ∀ i, pL i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, lo i ω s = l)
    (hUpper : ∀ i, pU i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, hi i ω s = u)
    {t : ℝ≥0} (ht : 0 < t)
    (hSep : ∀ᵐ ω ∂P, t ≤ κₐ ω → ∀ i, lo i ω t < hi i ω t) :
    ∀ᵐ ω ∂P,
      (t ≤ κₐ ω → ∀ i, (pL i = true → l < (Sₐ i).path t ω) ∧ (pU i = true → (Sₐ i).path t ω < u)) ∧
      (t < κₐ ω → ∀ i, (Sₐ i).path t ω ∈ Ioo l u) := by
  obtain ⟨f,hf,hN⟩ := D.exists_C2_unitNoise_on_compact R reflectLower hlu hdom
  have hC := D.continuousOn_compact R hdom
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) :=
    (continuousOn_const.mul hC.1).sqrt
  have hσpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < Real.sqrt (2*a z) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (D.positive_on_compact R hdom z hz))
  exact ae_interior_at_fixedTime_of_unitNoise Sₐ f hf hC.2 hσ hσpos hN
    hqc hq₀ hStart hCover hLower hUpper ht hSep

/-- The same terminal interior conclusion on a closed chart containing
both finite regular endpoints. The lower and upper reflecting flags
still identify the physical walls of each coordinate equation. -/
theorem regularWallCompactClock_ae_interior_at_fixedTime_of_two_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (hq₀ : ∀ᵐ ω ∂P, 0 ≤ q 0 ω)
    (hStart : ∀ᵐ ω ∂P, ∀ i, (Sₐ i).path 0 ω ∈ Icc l u)
    (hCover : ∀ i, ∀ᵐ ω ∂P, κₐ ω ≤ r i ω)
    (hLower : ∀ i, pL i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, lo i ω s = l)
    (hUpper : ∀ i, pU i = true → ∀ᵐ ω ∂P, ∀ s ≤ r i ω, hi i ω s = u)
    {t : ℝ≥0} (ht : 0 < t)
    (hSep : ∀ᵐ ω ∂P, t ≤ κₐ ω → ∀ i, lo i ω t < hi i ω t) :
    ∀ᵐ ω ∂P,
      (t ≤ κₐ ω → ∀ i, (pL i = true → l < (Sₐ i).path t ω) ∧ (pU i = true → (Sₐ i).path t ω < u)) ∧
      (t < κₐ ω → ∀ i, (Sₐ i).path t ω ∈ Ioo l u) := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  obtain ⟨hb,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data E
  exact ae_interior_at_fixedTime_of_unitNoise Sₐ f hf hb hσ hσpos hN
    hqc hq₀ hStart hCover hLower hUpper ht hSep

end Compact

/-- If every surviving observation is covered by one of the actual
regular prefixes, its marginal law is supported in the physical
interior. This takes a countable union of fixed-time exceptional sets. -/
theorem map_surviving_row_compl_interior_eq_zero_of_regularPrefix_cover
    {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : Ω → ι → ℝ) (hX : Measurable X) (D : Set ℝ) (hD : MeasurableSet D)
    (live : Set Ω) (t : ℝ≥0) (κ : ℕ → Ω → ℝ≥0) (Xstage : ℕ → Ω → ι → ℝ)
    (l u : ℕ → ℝ) (hDstage : ∀ j, Ioo (l j) (u j) ⊆ D)
    (hStage : ∀ j, ∀ᵐ ω ∂P, t < κ j ω → ∀ i, Xstage j ω i ∈ Ioo (l j) (u j))
    (hCover : ∀ᵐ ω ∂P, ω ∈ live → ∃ j, t < κ j ω ∧ X ω = Xstage j ω) :
    ((P.restrict live).map X) ((pi univ fun _ => D)ᶜ) = 0 := by
  have hMeas : MeasurableSet (pi univ (fun _ : ι => D)) :=
    MeasurableSet.pi (to_countable _) (fun _ _ => hD)
  have hM := hX hMeas.compl
  rw [Measure.map_apply hX hMeas.compl, Measure.restrict_apply hM]
  have hGood : ∀ᵐ ω ∂P, ω ∉ X ⁻¹' (pi univ (fun _ : ι => D))ᶜ ∩ live := by
    filter_upwards [ae_all_iff.mpr hStage,hCover] with ω hs hcover
    intro h
    obtain ⟨j,hj,he⟩ := hcover h.2
    apply h.1
    change X ω ∈ pi univ (fun _ : ι => D)
    rw [he]
    exact fun i _ => hDstage j (hs j hj i)
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hGood

end InterlacingDiffusions.Stochastic
