module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightTimeTrace

/-! Actual C-entry Neumann continuation at the regular absorbing primal
right endpoint in (11), when the primal left endpoint is natural or exit.
The derivative cancellation is supplied by the actual primal time trace. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

section Continuation
variable {a b : ℝ → ℝ} {S I : Set ℝ} {wall c k : ℝ}
  (E : ScalarOneWallExhaustion I false wall) (R : ScalarDiffusionRegularOn a b I)
  (D : ScalarRegularEndpointLimits a b I wall) (hc : c ∈ I) (hk : 0 < k)
  (hS : IsOpen S) {p : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
  {t : ℝ} (ht : t ∈ S)
  (hPDE : ∀ x ∈ I, J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)

include E R D hc hk hS J ht hPDE in
/-- A zero primal time trace determines a continuous C extension with
zero inward derivative, without assuming a particular exterior density value. -/
theorem exists_regularAbsorbingRight_CContinuation_of_timeTrace
    (hTime : Tendsto (J.time t) (𝓝[I] wall) (𝓝 0)) :
    ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k p t) I ∧
      ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Iic wall) wall := by
  let C₀ := scalarBlockCEntry a b c k p t
  have hSide : I ∈ 𝓝[<] wall :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨E.cutoff 0,E.wall_gap 0,E.inside 0⟩
  have hLe : 𝓝[<] wall ≤ 𝓝[I] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide)
  obtain ⟨d,hd,hDenom⟩ := E.exists_positive_scaleWeightedDiffusion_trace_of_bcPlus R D hc hk
  have hDer := R.tendsto_deriv_scalarBlockCEntry_zero_of_absorbing_trace hS hc hk J ht hPDE
    (𝓝[I] wall) self_mem_nhdsWithin hd.ne' hTime hDenom
  have hBound : {x | x ∈ I ∧ ‖deriv C₀ x‖ < 1} ∈ 𝓝[<] wall := by
    have hSmall : {x | ‖deriv C₀ x‖ < 1} ∈ 𝓝[<] wall :=
      (hDer.norm.mono_left hLe) (Iio_mem_nhds (by simp))
    exact inter_mem hSide hSmall
  obtain ⟨r,hr,hInt⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hBound
  have hDiff (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ C₀ x :=
    (R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx (hPDE x hx)).differentiableAt
  have hL : LipschitzOnWith 1 C₀ (Ioo r wall) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using
      (convex_Ioo r wall).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hDiff z (hInt (Ioo_subset_Ico_self hz)).1)
        (fun z hz => (hInt (Ioo_subset_Ico_self hz)).2.le) hy hx
  obtain ⟨C₁,hLip,hAgree⟩ := hL.extend_real
  let C := Function.update C₀ wall (C₁ wall)
  have hW : wall ∉ I := D.endpoint_outside
  have hEq : EqOn C C₀ I := fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hW) ..
  have hNear : Ioo r wall ∈ 𝓝[<] wall := Ioo_mem_nhdsLT hr
  have hWithin : Ioo r wall ∈ 𝓝[I] wall := by
    have he : 𝓝[<] wall = 𝓝[I] wall := by
      apply le_antisymm hLe
      apply le_inf nhdsWithin_le_nhds (le_principal_iff.mpr _)
      exact mem_of_superset self_mem_nhdsWithin (fun x hx => E.strict_side_of_mem R.ordConnected hW hx)
    exact he ▸ hNear
  have hCont : ContinuousWithinAt C I wall := by
    change Tendsto C (𝓝[I] wall) (𝓝 (C wall))
    rw [show C wall = C₁ wall from Function.update_self _ _ _]
    apply (hLip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hWithin] with x hx
    exact (hAgree hx).symm.trans (hEq (hInt (Ioo_subset_Ico_self hx)).1).symm
  have hEqAt (x : ℝ) (hx : x ∈ I) : C =ᶠ[𝓝 x] C₀ := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz
    exact hEq hz
  have hLim : Tendsto (deriv C) (𝓝[<] wall) (𝓝 0) := by
    apply (hDer.mono_left hLe).congr'
    filter_upwards [hSide] with x hx
    exact (hEqAt x hx).deriv_eq.symm
  exact ⟨C,hEq,hCont,hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => ((hDiff x hx).congr_of_eventuallyEq (hEqAt x hx)).differentiableWithinAt)
    hCont hSide hLim⟩
end Continuation

section PhysicalUpperAbsorbing
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, z < wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include D hWall hSide q₀ hN hb hρ hNoise in
/-- At a single regular absorbing primal right wall, the actual
positive-time density time jet vanishes. The literal interior C entry
continues to the reflecting dual start with zero inward derivative. -/
theorem actualLifetimeRegularDensityReal_timeTrace_and_CContinuation_regularAbsorbingRight
    {t : ℝ} (ht : 0 < t) (z : I) :
    let pz (r y : ℝ) := p r y z.val
    Tendsto (fun y => deriv (fun r => pz r y) t) (𝓝[I] wall) (𝓝 0) ∧
      ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k pz t) I ∧
        ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Iic wall) wall := by
  let pz (r y : ℝ) := p r y z.val
  have hside (x : ℝ) (hx : x ∈ I) : if false then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I false wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hB) (hBa := hBa) (hind := hind) hNull Rd Dd L hbd hρ hNoise hWall hside
  have hTime := actualLifetimeRegularDensityReal_timeDeriv_tendsto_regularAbsorbingRight
    F Y R Dd hd hNull hc hk q₀ hN L hbd hρ hNoise ht z
  obtain ⟨J,hJ,hPDE⟩ := exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z
  refine ⟨hTime,exists_regularAbsorbingRight_CContinuation_of_timeTrace W R D hc hk isOpen_Ioi J ht (hPDE t ht) ?_⟩
  rw [hJ]
  exact hTime
end PhysicalUpperAbsorbing


section InwardFlux
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, z < wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include hWall hSide in
/-- A finite right wall in the closure is the effective absorbing endpoint. -/
theorem scalarAbsorbingUpper_eq_physical_wall :
    scalarAbsorbingUpper I = (wall : EReal) := by
  have he : (wall : EReal) ∈ closure (Real.toEReal '' I) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt hWall
  have hI : closure (Real.toEReal '' I) ⊆ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe (hSide z hz).le
  · exact (hI he).2


include E R D hWall hSide hc hk in
private theorem scalarFellerUpperSigma_lt_top_of_BCplus :
    scalarFellerUpperSigma a b I c k q₀.val < ⊤ := by
  have hside (x : ℝ) (hx : x ∈ I) : if false then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I false wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hFeller := Rd.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  rw [← R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,← hFeller.2.2.2]
  exact scalarFellerN_lt_top_at_regularWall (W := W) Rd Dd hc hkd q₀

include D hWall hSide in
/-- The genuine killed density has its physical Dirichlet value at the
regular absorbing start and tends to that value from the interior. -/
theorem actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingRight
    {t : ℝ} (ht : 0 < t) (q₀ z : I) :
    p t wall z.val = 0 ∧ ContinuousWithinAt (fun y => p t y z.val) I wall := by
  have hWallValue : p t wall z.val = 0 := by
    unfold actualLifetimeRegularDensityReal actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity
      halfTimeRieszDensity
    simp [actualLifetimeRieszRow,D.endpoint_outside]
  refine ⟨hWallValue,?_⟩
  change Tendsto (fun y => p t y z.val) (𝓝[I] wall) (𝓝 (p t wall z.val))
  rw [hWallValue, ← map_val_scalarEndpointStartFilter_coe (I := I) wall]
  apply tendsto_map'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSigma := scalarFellerUpperSigma_lt_top_of_BCplus (E := E) R D hWall hSide hc hk q₀
  have hEffective : scalarAbsorbingUpper I = (wall : EReal) := scalarAbsorbingUpper_eq_physical_wall hWall hSide
  have hTr := F.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top R hNull hc hk
    (K := {z.val}) isCompact_singleton (singleton_subset_iff.mpr z.property) q₀ hSigma t.toNNReal hε
  rw [hEffective] at hTr
  filter_upwards [hTr] with y hy
  simpa only [Function.comp_def,Real.dist_eq,sub_zero,actualLifetimeRegularDensityReal] using
    hy t.toNNReal (Real.toNNReal_pos.mpr ht) le_rfl z.val (mem_singleton _)

include D hWall hSide q₀ hN hb hρ hNoise in
/-- The Neumann C value at the physical reflecting dual wall is the actual
inward derivative of the Dirichlet primal density with the source scale
factor. The continued C entry has zero inward derivative. -/
theorem actualLifetimeRegularDensityReal_CContinuation_inwardFlux_regularAbsorbingRight
    {t : ℝ} (ht : 0 < t) (z : I) :
    let pz (r y : ℝ) := p r y z.val
    Tendsto (fun y => deriv (fun r => pz r y) t) (𝓝[I] wall) (𝓝 0) ∧
      ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k pz t) I ∧
        ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Iic wall) wall ∧
        HasDerivWithinAt (pz t) (-(scalarScaleDensity a b c k wall)*C wall) (Iic wall) wall := by
  let pz (r y : ℝ) := p r y z.val
  obtain ⟨hT,C,hEq,hC,hNeumann⟩ :=
    actualLifetimeRegularDensityReal_timeTrace_and_CContinuation_regularAbsorbingRight
      F R D hWall hSide hNull hc hk q₀ hN L hb hρ hNoise ht z
  have hside (x : ℝ) (hx : x ∈ I) : if false then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I false wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨n,hn⟩ := W.covers c hc
  have hcJ : c ∈ Icc (W.cutoff n) wall := ⟨hn.le,(hSide c hc).le⟩
  have hScale := (ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint R false
    (W.wall_gap n) D (W.chart_subset n) hcJ hk).1
  have hSide' : I ∈ 𝓝[<] wall :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨W.cutoff 0,W.wall_gap 0,W.inside 0⟩
  have hLe : 𝓝[<] wall ≤ 𝓝[I] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide')
  have hF : ContinuousWithinAt (pz t) I wall :=
    (actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingRight
      F R D hWall hSide hNull hc hk ht q₀ z).2
  have hDiff (y : ℝ) (hy : y ∈ I) : DifferentiableWithinAt ℝ (pz t) I y := by
    have hd := actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk
      (Real.toNNReal_pos.mpr ht) hy z
    exact hd.differentiableWithinAt
  have hDer : Tendsto (deriv (pz t)) (𝓝[I] wall)
      (𝓝 (-(scalarScaleDensity a b c k wall)*C wall)) := by
    apply (hScale.neg.mul hC.tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hEq hy]
    unfold scalarBlockCEntry
    have hM := (scalarScaleDensity_pos a b c hk y).ne'
    field_simp
    rfl
  exact ⟨hT,C,hEq,hC,hNeumann,hasDerivWithinAt_Iic_of_tendsto_deriv hDiff hF hSide' (hDer.mono_left hLe)⟩
end InwardFlux

end InterlacingDiffusions.Stochastic.ScalarStartLaw
