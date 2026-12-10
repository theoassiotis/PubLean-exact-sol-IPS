module

public import InterlacingDiffusions.Stochastic.RandomInitialDualPrefix
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock

/-! A compact autonomous equation can be read from a genuine predeath
scalar solution using only its path and equation strictly before physical
death. The resulting bounded clock is the actual compact first exit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Keep only the positive part of the interior sensor, and stop reading
the scalar path at its physical lifetime. -/
def predeathScalarChartSensor {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → WithTop ℝ≥0) (l u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) < ζ ω then max 0 (scalarInteriorSensor X l u t ω) else 0

private theorem scalarInteriorSensor_nonpos_of_not_mem {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {l u : ℝ} {t : ℝ≥0} {ω : Ω} (h : X t ω ∉ Ioo l u) :
    scalarInteriorSensor X l u t ω ≤ 0 := by
  apply le_of_not_gt
  intro hp
  exact h (by simpa only [scalarInteriorSensor,lt_min_iff,sub_pos,mem_Ioo] using hp)

private theorem predeathScalarChartSensor_continuous {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → WithTop ℝ≥0) (l u : ℝ) (ω : Ω)
    (hX : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ContinuousAt (fun s => X s ω) t)
    (hEscape : ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      ∃ s < d, ∀ t ∈ Ioo s d, X t ω ∉ Ioo l u) :
    Continuous (fun t => predeathScalarChartSensor X ζ l u t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : WithTop ℝ≥0) < ζ ω
  · have hF : ContinuousAt (fun r => max 0 (scalarInteriorSensor X l u r ω)) t :=
      continuousAt_const.max (((hX t ht).sub continuousAt_const).min (continuousAt_const.sub (hX t ht)))
    apply hF.congr_of_eventuallyEq
    have hOpen : IsOpen {r : ℝ≥0 | (r : WithTop ℝ≥0) < ζ ω} :=
      isOpen_Iio.preimage WithTop.continuous_coe
    filter_upwards [hOpen.mem_nhds ht] with r hr
    exact ite_eq_left hr
  · obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
    have hdt : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ le_of_not_gt ht)
    obtain ⟨s,hs,hOutside⟩ := hEscape d hd.symm
    have hConst : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (hs.trans_le hdt)] with r hr
    by_cases hrd : r < d
    · have hlive : (r : WithTop ℝ≥0) < ζ ω := hd ▸ WithTop.coe_lt_coe.mpr hrd
      exact (ite_eq_left hlive).trans (max_eq_left (scalarInteriorSensor_nonpos_of_not_mem X
        (hOutside r ⟨hr,hrd⟩)))
    · exact ite_eq_right (by simpa only [← hd,WithTop.coe_lt_coe] using hrd)

/-- At a finite physical death, a limit on either side of the compact
chart gives eventual escape. Extended real limits include infinite ends. -/
theorem predeathScalarChart_escape_of_endpoint_limit (X : ℝ≥0 → ℝ)
    {d : ℝ≥0} (hd : 0 < d) {l u : ℝ} {e : EReal}
    (hSide : e < (l : EReal) ∨ (u : EReal) < e)
    (hLim : Tendsto (fun t => (X t : EReal)) (𝓝[<] d) (𝓝 e)) :
    ∃ s < d, ∀ t ∈ Ioo s d, X t ∉ Ioo l u := by
  have hOutside : ∀ᶠ t in 𝓝[<] d, X t ∉ Ioo l u := by
    rcases hSide with hl | hu
    · filter_upwards [hLim.eventually (Iio_mem_nhds hl)] with t ht hm
      exact (not_lt_of_ge ((EReal.coe_lt_coe_iff.mp ht).le)) hm.1
    · filter_upwards [hLim.eventually (Ioi_mem_nhds hu)] with t ht hm
      exact (not_lt_of_ge ((EReal.coe_lt_coe_iff.mp ht).le)) hm.2
  exact (mem_nhdsLT_iff_exists_Ioo_subset' hd).mp hOutside

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- A canonical local equation available at bounded stopping times strictly
before physical death gives the actual bounded compact equation. The supplied
path is read only before its own scalar death, never at a collision clock of
the full pair. The extracted equation uses the same Brownian motion. -/
theorem exists_autonomousScalarChart_of_predeath_equation
    (σ b : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ)
    (hXc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ContinuousAt (fun s => X s ω) t)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {ξ : Ω → ℝ} (hξa : StronglyMeasurable[ℱ 0] ξ) (hX0 : X 0 =ᵐ[P] ξ)
    (l u : ℝ) (T : ℝ≥0)
    (hEscape : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      ∃ s < d, ∀ t ∈ Ioo s d, X t ω ∉ Ioo l u)
    (hEq : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ T) →
      (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.path t ω = X t ω) :
    ∃ S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T,
      let τ := scalarInteriorExit S.path l u T
      ∀ᵐ ω ∂P,
        τ ω = boundedClosedExitTime (predeathScalarChartSensor X ζ l u) T ω ∧
        (τ ω : WithTop ℝ≥0) < ζ ω ∧
        (∀ t < τ ω, X t ω ∈ Ioo l u) ∧
        (∀ t ≤ τ ω, S.path t ω = X t ω) := by
  let q := predeathScalarChartSensor X ζ l u
  let q₀ (ω : Ω) := max 0 (min (ξ ω-l) (u-ξ ω))
  have hNonnegPart : Continuous (fun y : ℝ => max 0 y) := continuous_const.max continuous_id
  have hqa : StronglyAdapted ℱ q := by
    intro t
    have hLive : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < ζ ω} := by
      simpa only [Set.compl_ofPred,not_le] using (hζ t).compl
    exact StronglyMeasurable.ite hLive
      (hNonnegPart.comp_stronglyMeasurable ((scalarInteriorSensor_adapted ℱ X l u hXa) t))
      stronglyMeasurable_const
  have hq₀a : StronglyMeasurable[ℱ 0] q₀ :=
    (hNonnegPart.comp ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))).comp_stronglyMeasurable hξa
  have hζpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hEscape] with ω he
    by_contra! h0
    obtain ⟨s,hs,_⟩ := he 0 (le_antisymm h0 bot_le)
    exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ s from bot_le)) hs
  have hq0 : q 0 =ᵐ[P] q₀ := by
    filter_upwards [hζpos,hX0] with ω hl hx
    simp only [q,q₀,predeathScalarChartSensor,WithTop.coe_zero,ite_eq_left hl,scalarInteriorSensor,hx]
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := by
    filter_upwards [hXc,hEscape] with ω hc he
    exact predeathScalarChartSensor_continuous X ζ l u ω hc he
  obtain ⟨Q,hQa,_,hQq⟩ := exists_continuous_adapted_initial_repair ℱ hnull q₀ hq₀a q hqa hqc hq0
  let q' (t : ℝ≥0) (ω : Ω) := Q ω t
  let r := boundedClosedExitTime q' T
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q' hQa (fun ω => (Q ω).continuous) T
  have hRRaw : ∀ᵐ ω ∂P, r ω = boundedClosedExitTime q T ω := by
    filter_upwards [hQq] with ω he
    unfold r boundedClosedExitTime
    simp only [q',he]
  have hBefore : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hEscape,hQq] with ω he hqq
    by_cases htop : ζ ω = ⊤
    · rw [htop]
      exact WithTop.coe_lt_top _
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨s,hs,hOutside⟩ := he d hd.symm
    obtain ⟨s',hss',hs'd⟩ := exists_between hs
    have h0 : q' s' ω ≤ 0 := by
      have hnonpos := scalarInteriorSensor_nonpos_of_not_mem X (hOutside s' ⟨hss',hs'd⟩)
      rw [show q' s' ω = q s' ω from hqq s']
      simp only [q,predeathScalarChartSensor,← hd,WithTop.coe_lt_coe,ite_eq_left hs'd,max_eq_left hnonpos,le_rfl]
    have hrle : r ω ≤ s' := by
      by_contra! hbad
      exact (not_le_of_gt (boundedClosedExitTime_before q' T ω s' hbad)) h0
    rw [← hd,WithTop.coe_lt_coe]
    exact hrle.trans_lt hs'd
  obtain ⟨U,hUX⟩ := hEq r hr (boundedClosedExitTime_le q' T) hBefore
  have hU0 : U.path 0 =ᵐ[P] ξ := by
    filter_upwards [hUX,hX0] with ω h h0
    exact (h 0 bot_le).trans h0
  obtain ⟨Z,hZa,hZ0,hZU⟩ := exists_continuous_adapted_initial_repair ℱ hnull ξ hξa
    U.path U.adapted U.continuous_path hU0
  let z (t : ℝ≥0) (ω : Ω) := Z ω t
  let τ := scalarInteriorExit z l u T
  have hZX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, z t ω = X t ω := by
    filter_upwards [hZU,hUX] with ω h₁ h₂ t ht
    exact (h₁ t).trans (h₂ t ht)
  have hClock : ∀ᵐ ω ∂P, r ω = τ ω := by
    filter_upwards [hQq,hZX,hBefore] with ω hqq hzx hb
    apply boundedClosedExitTime_eq_of_prefix q' (scalarInteriorSensor z l u) T ω
      (Q ω).continuous (scalarInteriorSensor_continuous z l u ω (Z ω).continuous)
    intro t ht
    have hlive := (WithTop.coe_le_coe.mpr ht).trans_lt hb
    simp only [q',hqq t,q,predeathScalarChartSensor,ite_eq_left hlive,scalarInteriorSensor,hzx t ht,
      max_le_iff,le_refl,true_and]
  let V : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b τ := {
    path := z
    noise := U.noise
    drift := U.drift
    adapted := hZa
    continuous_path := Eventually.of_forall fun ω => (Z ω).continuous
    noise_adapted := U.noise_adapted
    noise_continuous := U.noise_continuous
    drift_adapted := U.drift_adapted
    drift_continuous := U.drift_continuous
    drift_integrable := U.drift_integrable
    noise_prefix := by
      filter_upwards [U.noise_prefix,hZU,hClock] with ω h hp hc t ht
      change U.noise t ω = σ (Z ω t)
      rw [hp t]
      exact h t (hc ▸ ht)
    drift_prefix := by
      filter_upwards [U.drift_prefix,hZU,hClock] with ω h hp hc t ht
      change U.drift t ω = b (Z ω t)
      rw [hp t]
      exact h t (hc ▸ ht)
    integral_equation := by
      filter_upwards [U.integral_equation,hZU,hClock] with ω h hp hc t ht
      change Z ω t - Z ω 0 - _ = _
      rw [hp t,hp 0]
      exact h t (hc ▸ ht) }
  let S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T :=
    ⟨z,V,rfl,fun ω => (Z ω).continuous,hZ0⟩
  refine ⟨S,?_⟩
  change ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime q T ω ∧ (τ ω : WithTop ℝ≥0) < ζ ω ∧
    (∀ t < τ ω, X t ω ∈ Ioo l u) ∧ (∀ t ≤ τ ω, z t ω = X t ω)
  filter_upwards [hClock,hRRaw,hBefore,hZX,hQq] with ω hc he hl hp hqq
  rw [← hc]
  refine ⟨he,hl,?_ ,hp⟩
  intro t ht
  have hAlive := (WithTop.coe_lt_coe.mpr ht).trans hl
  have hs := boundedClosedExitTime_before q' T ω t ht
  change 0 < Q ω t at hs
  rw [hqq t] at hs
  simpa only [q,predeathScalarChartSensor,ite_eq_left hAlive,scalarInteriorSensor,lt_max_iff,
    lt_irrefl,false_or,lt_min_iff,sub_pos,mem_Ioo] using hs

end InterlacingDiffusions.Stochastic.ScalarStartLaw
