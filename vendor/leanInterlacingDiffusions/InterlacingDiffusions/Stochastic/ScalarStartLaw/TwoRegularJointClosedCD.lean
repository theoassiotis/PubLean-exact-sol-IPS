module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointDualTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFNeumann

/-! Continuous zero extensions in the absorbing lower start. The
normalized C derivative remains a derivative in the interior terminal
point, including when its starting point tends to an endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 700000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

variable {l u : ℝ}

/-- A zero extension in the starting coordinate is jointly continuous
through the two walls if the traces are uniform on compact terminal
sets and positive times bounded above. -/
theorem closedStart_zero_extension_continuousOn
    (f : ℝ → ℝ → ℝ → ℝ)
    (hI : ContinuousOn (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Ioo l u ×ˢ Ioo l u)))
    (hTrace : ∀ e, e = l ∨ e = u → ∀ {K : Set ℝ}, IsCompact K → K ⊆ Ioo l u →
      ∀ T ε : ℝ, 0 < ε →
      ∀ᶠ y : Ioo l u in scalarEndpointStartFilter (Ioo l u) (e : EReal),
        ∀ t : ℝ, 0 < t → t ≤ T → ∀ z ∈ K, |f t y.val z| < ε) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => if q.2.1 ∈ Ioo l u then f q.1 q.2.1 q.2.2 else 0)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)) := by
  let O := Ioi (0 : ℝ) ×ˢ (Ioo l u ×ˢ Ioo l u)
  let C := Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Ioo l u)
  let g (q : ℝ × ℝ × ℝ) := if q.2.1 ∈ Ioo l u then f q.1 q.2.1 q.2.2 else 0
  intro q hq
  change ContinuousWithinAt g C q
  have ht : 0 < q.1 := hq.1
  have hY : q.2.1 ∈ Icc l u := hq.2.1
  have hZ : q.2.2 ∈ Ioo l u := hq.2.2
  by_cases hYI : q.2.1 ∈ Ioo l u
  · have hMem : q ∈ O := ⟨ht,hYI,hZ⟩
    have hOpen : IsOpen O := isOpen_Ioi.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hEq : g =ᶠ[𝓝 q] (fun z => f z.1 z.2.1 z.2.2) := by
      filter_upwards [hOpen.mem_nhds hMem] with v hv
      exact ite_eq_left hv.2.1
    exact (((hI q hMem).continuousAt (hOpen.mem_nhds hMem)).congr_of_eventuallyEq hEq).continuousWithinAt
  · have hEnd : q.2.1 = l ∨ q.2.1 = u := by
      rcases lt_or_eq_of_le hY.1 with hl | hl
      · rcases lt_or_eq_of_le hY.2 with hu | hu
        · exact (hYI ⟨hl,hu⟩).elim
        · exact Or.inr hu
      · exact Or.inl hl.symm
    have hZero : g q = 0 := ite_eq_right hYI
    change Tendsto g (𝓝[C] q) (𝓝 (g q))
    rw [hZero]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨zₗ,zᵤ,hzₗ,hzᵤ,hK⟩ := scalar_open_interval_margin isOpen_Ioo hZ
    let K := Icc zₗ zᵤ
    let T := q.1 + 1
    let H (y : ℝ) := ∀ t : ℝ, 0 < t → t ≤ T → ∀ z ∈ K, |f t y z| < ε
    have hTr : ∀ᶠ y : Ioo l u in scalarEndpointStartFilter (Ioo l u) (q.2.1 : EReal),
        H y.val := hTrace q.2.1 hEnd isCompact_Icc hK T ε hε
    have hNear : ∀ᶠ y in 𝓝[Ioo l u] q.2.1, H y := by
      rw [← OneWallLifetimeKernelFamily.map_val_scalarEndpointStartFilter_coe
        (I := Ioo l u) q.2.1]
      exact hTr
    have hNear' : ∀ᶠ y in 𝓝 q.2.1, y ∈ Ioo l u → H y := eventually_nhdsWithin_iff.mp hNear
    have hT : ∀ᶠ v in 𝓝[C] q, v.1 ≤ T :=
      ((continuous_fst.continuousAt (x := q)).tendsto.eventually
        (Iio_mem_nhds (lt_add_one q.1))).filter_mono nhdsWithin_le_nhds
        |>.mono fun _ hv => hv.le
    have hNearY : ∀ᶠ v in 𝓝[C] q, v.2.1 ∈ Ioo l u → H v.2.1 :=
      ((continuous_snd.fst.continuousAt (x := q)).tendsto.eventually hNear').filter_mono nhdsWithin_le_nhds
    have hNearZ : ∀ᶠ v in 𝓝[C] q, v.2.2 ∈ K :=
      ((continuous_snd.snd.continuousAt (x := q)).tendsto.eventually
        (Icc_mem_nhds hzₗ hzᵤ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hT,hNearY,hNearZ] with v hv hvt hvy hvz
    rw [Real.dist_eq,sub_zero]
    by_cases hy : v.2.1 ∈ Ioo l u
    · rw [show g v = f v.1 v.2.1 v.2.2 from ite_eq_left hy]
      exact hvy hy v.1 hv.1 hvt v.2.2 hvz
    · rw [show g v = 0 from ite_eq_right hy,abs_zero]
      exact hε

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {E : ScalarTwoRegularExtension a b l u}
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "R" => (dualInteriorRegular (E := E))
local notation "I" => Ioo l u
local notation "p" => actualLifetimeRegularDensityReal G R hNull hc hk
local notation "m" => scalarSpeedDensity E.diffusion E.dualDrift c k

/-- The killed dual D row, continued by zero outside its starting interval. -/
def closedActualDualDensity (t y z : ℝ) : ℝ :=
  if y ∈ I then p t y z else 0

/-- The normalized dual terminal derivative, continued by zero at a
killed starting endpoint while keeping its terminal point interior. -/
def closedActualDualTerminalDerivative (t y z : ℝ) : ℝ :=
  if y ∈ I then deriv (fun v => p t y v / m v) z else 0

theorem closedActualDualDensity_eq_of_start_mem {y : ℝ} (hy : y ∈ I) (t z : ℝ) :
    closedActualDualDensity G hNull hc hk t y z = p t y z :=
  ite_eq_left hy

theorem closedActualDualTerminalDerivative_eq_of_start_mem {y : ℝ} (hy : y ∈ I) (t z : ℝ) :
    closedActualDualTerminalDerivative G hNull hc hk t y z =
      deriv (fun v => p t y v / m v) z :=
  ite_eq_left hy

theorem closedActualDualDensity_eq_zero_of_start_notMem {y : ℝ} (hy : y ∉ I) (t z : ℝ) :
    closedActualDualDensity G hNull hc hk t y z = 0 :=
  ite_eq_right hy

theorem closedActualDualTerminalDerivative_eq_zero_of_start_notMem {y : ℝ} (hy : y ∉ I) (t z : ℝ) :
    closedActualDualTerminalDerivative G hNull hc hk t y z = 0 :=
  ite_eq_right hy

theorem closedActualDualDensity_continuousOn (hlu : l < u) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => closedActualDualDensity G hNull hc hk q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ I)) := by
  apply closedStart_zero_extension_continuousOn
  · exact fun q hq =>
      (actualLifetimeRegularDensityReal_continuousAt G R hNull hc hk (z := q)
        hq.1 hq.2.1 hq.2.2).continuousWithinAt
  · intro e he K hK hKI T ε hε
    have ht (t : ℝ) (ht : 0 < t) (hT : t ≤ T) : 0 < t.toNNReal ∧ t.toNNReal ≤ T.toNNReal :=
      ⟨Real.toNNReal_pos.mpr ht,Real.toNNReal_mono hT⟩
    rcases he with rfl | rfl
    · have h := eventually_actualDualCD_abs_lt_compact_at_physical_end G hNull hc hk hlu true
        hK hKI hK hKI T.toNNReal hε
      filter_upwards [h] with y hy t ht₀ hT z hz
      exact (hy t.toNNReal (ht t ht₀ hT).1 (ht t ht₀ hT).2).2 z hz
    · have h := eventually_actualDualCD_abs_lt_compact_at_physical_end G hNull hc hk hlu false
        hK hKI hK hKI T.toNNReal hε
      filter_upwards [h] with y hy t ht₀ hT z hz
      exact (hy t.toNNReal (ht t ht₀ hT).1 (ht t ht₀ hT).2).2 z hz

theorem closedActualDualTerminalDerivative_continuousOn (hlu : l < u) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => closedActualDualTerminalDerivative G hNull hc hk q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ I)) := by
  unfold closedActualDualTerminalDerivative
  apply closedStart_zero_extension_continuousOn (fun t y z => deriv (fun v => p t y v / m v) z)
  · let φ (q : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((q.1,q.2.1),q.2.2)
    have hφ : Continuous φ := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    have hN : ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun v => p q.1 v q.2.1) q.2.2)
        (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
      (actualLifetimeRegularDensityReal_joint_start_derivs G R hNull hc hk).1.comp (f := φ)
        hφ.continuousOn (fun q hq => ⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩)
    have hM : ContinuousOn (fun q : ℝ × ℝ × ℝ => m q.2.1) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
      (E.regular.dual.speedDensity_continuousOn (mem_univ c) hk).comp
        continuous_snd.fst.continuousOn (fun _ _ => mem_univ _)
    refine (hN.div hM (fun _ _ => (E.regular.dual.speedDensity_pos (c := c) hk (mem_univ _)).ne')).congr ?_
    intro q hq
    exact actualNormalizedDual_terminalDeriv_eq_reversed_start G hNull hc hk
      (Real.toNNReal_pos.mpr hq.1) ⟨q.2.1,hq.2.1⟩ ⟨q.2.2,hq.2.2⟩
  · intro e he K hK hKI T ε hε
    have ht (t : ℝ) (ht : 0 < t) (hT : t ≤ T) : 0 < t.toNNReal ∧ t.toNNReal ≤ T.toNNReal :=
      ⟨Real.toNNReal_pos.mpr ht,Real.toNNReal_mono hT⟩
    rcases he with rfl | rfl
    · have h := eventually_actualDualCD_abs_lt_compact_at_physical_end G hNull hc hk hlu true
        hK hKI hK hKI T.toNNReal hε
      filter_upwards [h] with y hy t ht₀ hT z hz
      exact (hy t.toNNReal (ht t ht₀ hT).1 (ht t ht₀ hT).2).1 z hz
    · have h := eventually_actualDualCD_abs_lt_compact_at_physical_end G hNull hc hk hlu false
        hK hKI hK hKI T.toNNReal hε
      filter_upwards [h] with y hy t ht₀ hT z hz
      exact (hy t.toNNReal (ht t ht₀ hT).1 (ht t ht₀ hT).2).1 z hz

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
