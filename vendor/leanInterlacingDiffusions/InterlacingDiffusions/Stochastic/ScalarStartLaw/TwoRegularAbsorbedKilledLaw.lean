module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryOccupation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! The fully absorbed path and the interior exhaustion have the same
strictly killed law. The endpoint atoms belong to the absorbed law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u x : ℝ}

namespace ScalarCompactHorizonFamily

variable (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
  (R : ScalarDiffusionRegularOn a b I)
  (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)

include R hlx hxu hI

/-- The absorbed path is in the open interval exactly before its true killing
time. Hitting either physical wall is already death for the killed law. -/
theorem ae_alive_iff_path_mem_Ioo :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.exitTime ω ↔ F.path t ω ∈ Ioo l u := by
  filter_upwards [F.before_exit_positive R hlx hxu hI,F.finite_exit_endpoint R hlx hxu hI,
    F.path_freezes_at_exit R hlx hxu hI] with ω hPos hEnd hFreeze t
  constructor
  · intro ht
    simpa only [scalarInteriorSensor,lt_min_iff, sub_pos,mem_Ioo] using hPos t ht
  · intro ht
    by_contra! h
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (h.trans_lt (WithTop.coe_lt_top t)).ne
    have hst : s ≤ t := WithTop.coe_le_coe.mp (hs.trans_le h)
    rcases hEnd s hs.symm with he | he
    · exact (ne_of_gt ht.1) ((hFreeze s hs.symm t hst).trans he)
    · exact (ne_of_lt ht.2) ((hFreeze s hs.symm t hst).trans he)

/-- Restriction of the conservative absorbed law to the open interval
recovers the actual compact killed law. -/
theorem killedLaw_eq_absorbed_restrict (t : ℝ≥0) :
    F.killedLaw t = (P.map (F.path t)).restrict (Ioo l u) := by
  let A := {ω | (t : WithTop ℝ≥0) < F.exitTime ω}
  have hp := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have hAE : A =ᵐ[P] F.path t ⁻¹' Ioo l u :=
    (F.ae_alive_iff_path_mem_Ioo R hlx hxu hI).mono fun _ h => propext (h t)
  rw [ScalarCompactHorizonFamily.killedLaw, Measure.restrict_map hp isOpen_Ioo.measurableSet]
  exact congrArg (Measure.map (F.path t)) (Measure.restrict_congr_set hAE)

variable {D : ScalarInteriorExhaustion (Ioo l u) x}
  (G : ScalarInteriorFamily P B hB ℱ hBa hind a b D)

/-- A compact absorbing construction and any genuine interior exhaustion on
the same Brownian basis coincide as absorbed paths with the same lifetime. -/
theorem ae_eq_interiorLifetime_and_absorbedPaths :
    ∀ᵐ ω ∂P, G.lifetime ω = F.exitTime ω ∧
      ∀ t : ℝ≥0, G.absorbedPath t ω = (F.path t ω : EReal) := by
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, G.clock n ω ≤ F.clock n ω ∧
      ∀ t ≤ G.clock n ω, (G.prefix_data n).path t ω = (F.prefix_data n).path t ω := by
    have hD : D.lower n ≤ D.upper n := ((D.lower_initial n).trans (D.upper_initial n)).le
    have hL := (D.inside n (show D.lower n ∈ Icc (D.lower n) (D.upper n) from ⟨le_rfl,hD⟩)).1
    have hU := (D.inside n (show D.upper n ∈ Icc (D.lower n) (D.upper n) from ⟨hD,le_rfl⟩)).2
    exact ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
      hL.le (D.upper_initial n) (D.lower_initial n) hU.le hI
      (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos n) le_rfl
      (G.prefix_data n) (F.prefix_data n) (G.noise_cap n) (F.noise_cap n)
      (G.noise_bound n) (F.noise_bound n)
  have hStageAE := ae_all_iff.mpr hStage
  filter_upwards [hStageAE,G.path_prefix,F.path_original_prefix R hlx hxu hI,
    F.path_continuous R hlx hxu hI,F.ae_alive_iff_path_mem_Ioo R hlx hxu hI,
    G.finite_lifetime_compact_escape,G.clock_tendsto_finite_lifetime,
    F.path_freezes_at_exit R hlx hxu hI] with ω hStageω hG hF hC hLive hEscape hTendsto hFreeze
  have hAgree (n : ℕ) (t : ℝ≥0) (ht : t ≤ G.clock n ω) : G.path t ω = F.path t ω := by
    exact (hG n t ht).trans (((hStageω n).2 t ht).trans
      (hF n t (ht.trans (hStageω n).1)))
  have hLe : G.lifetime ω ≤ F.exitTime ω := by
    apply iSup_le
    intro n
    exact (WithTop.coe_le_coe.mpr (hStageω n).1).trans (le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n)
  have hEq : G.lifetime ω = F.exitTime ω := by
    apply le_antisymm hLe
    by_contra! hlt
    obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
    let K := (fun t => F.path t ω) '' Icc (0 : ℝ≥0) T
    have hK : IsCompact K := isCompact_Icc.image hC
    have hKI : K ⊆ Ioo l u := by
      rintro z ⟨s,hs,rfl⟩
      exact (hLive s).mp ((WithTop.coe_le_coe.mpr hs.2).trans_lt (hT.trans_lt hlt))
    obtain ⟨N,hN⟩ := hEscape T hT.symm K hK hKI
    have hNle : G.clock N ω ≤ T := WithTop.coe_le_coe.mp
      ((le_iSup (fun m => (G.clock m ω : WithTop ℝ≥0)) N).trans_eq hT.symm)
    apply hN N le_rfl
    rw [hAgree N _ le_rfl]
    exact ⟨G.clock N ω,⟨bot_le,hNle⟩,rfl⟩
  refine ⟨hEq,fun t => ?_⟩
  by_cases ht : (t : WithTop ℝ≥0) < G.lifetime ω
  · obtain ⟨n,hn⟩ := (G.clock_lt_lifetime_coverage ω t).mp ht
    rw [ScalarInteriorFamily.absorbedPath,ite_eq_left ht,hAgree n t hn.le]
  · rw [ScalarInteriorFamily.absorbedPath,ite_eq_right ht]
    have ht' : F.exitTime ω ≤ (t : WithTop ℝ≥0) := hEq.symm.trans_le (le_of_not_gt ht)
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) ht')
    have hs' : s ≤ t := WithTop.coe_le_coe.mp (hs.trans_le ht')
    have hGL : G.lifetime ω = (s : WithTop ℝ≥0) := hEq.trans hs.symm
    have hClock := (hTendsto s hGL).mono_right nhdsWithin_le_nhds
    have hPathL := ((continuous_coe_real_ereal.comp hC).tendsto s).comp hClock
    have hEndpoint : G.endpoint ω = (F.path s ω : EReal) :=
      (hPathL.congr' (Eventually.of_forall fun n => congrArg Real.toEReal
        ((hAgree n (G.clock n ω) le_rfl).symm.trans (hG n (G.clock n ω) le_rfl)))).limsup_eq
    rw [hEndpoint,hFreeze s hs.symm t hs']

/-- The surviving physical trajectory and the genuine interior trajectory
have exactly the same positions before their common exit. -/
theorem ae_eq_interiorLifetime_path_before_exit :
    ∀ᵐ ω ∂P, G.lifetime ω = F.exitTime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.exitTime ω → G.path t ω = F.path t ω := by
  filter_upwards [F.ae_eq_interiorLifetime_and_absorbedPaths R hlx hxu hI G] with ω h
  refine ⟨h.1,fun t ht => ?_⟩
  have hT := h.2 t
  rw [ScalarInteriorFamily.absorbedPath,ite_eq_left (ht.trans_eq h.1.symm)] at hT
  exact EReal.coe_injective hT

/-- Both constructions give the exact same strictly killed law at every
observation time. -/
theorem killedLaw_eq_interiorFamily (t : ℝ≥0) :
    F.killedLaw t = G.killedLaw t := by
  have hAE := F.ae_eq_interiorLifetime_path_before_exit R hlx hxu hI G
  let A := {ω | (t : WithTop ℝ≥0) < F.exitTime ω}
  let C := {ω | (t : WithTop ℝ≥0) < G.lifetime ω}
  have hSets : C =ᵐ[P] A := hAE.mono fun _ h => by
    change (_ < G.lifetime _) = (_ < F.exitTime _)
    rw [h.1]
  rw [ScalarCompactHorizonFamily.killedLaw,ScalarInteriorFamily.killedLaw,
    show P.restrict C = P.restrict A from Measure.restrict_congr_set hSets]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae hAE,ae_restrict_mem (ℱ.le t _ (F.survival_measurableSet t))]
    with ω h hA
  exact (h.2 t hA).symm

end ScalarCompactHorizonFamily

namespace ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

omit F in
/-- The actual coefficient chart for the dual restricted to its live interval. -/
theorem dualInteriorRegular : ScalarDiffusionRegularOn E.diffusion E.dualDrift (Ioo l u) :=
  ⟨isOpen_Ioo, ordConnected_Ioo, E.regular.dual.diffusion.mono (subset_univ _),
    fun z _ => E.regular.dual.positive z (mem_univ _),
    E.regular.dual.drift.mono (subset_univ _)⟩

/-- The exact standard interior killed kernel of the extended dual is the
restriction of the physically absorbed law. The extended coefficients
are the source coefficients throughout that open interval. -/
theorem absorbedPhysicalLaw_restrict_eq_lifetimeKernel {c : ℝ}
    {D : ScalarInteriorExhaustion (Ioo l u) c}
    (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
    (y : Ioo l u) (t : ℝ≥0) :
    (F.absorbedPhysicalLaw t y).restrict (Ioo l u) =
      G.kernel (dualInteriorRegular (E := E)) (y,t) := by
  rw [G.kernel_apply]
  exact ((F.absorbed y).killedLaw_eq_absorbed_restrict E.regular.dual y.property.1 y.property.2
    (subset_univ _) t).symm.trans ((F.absorbed y).killedLaw_eq_interiorFamily E.regular.dual
      y.property.1 y.property.2 (subset_univ _) (G.interior y) t)

/-- The conservative absorbed law, including both genuine endpoint atoms,
also agrees with the usual extended-real lifetime construction. -/
theorem map_absorbedPhysicalLaw_eq_lifetimeAbsorbedLaw {c : ℝ}
    {D : ScalarInteriorExhaustion (Ioo l u) c}
    (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
    (y : Ioo l u) (t : ℝ≥0) :
    (F.absorbedPhysicalLaw t y).map Real.toEReal = (G.interior y).absorbedLaw t := by
  rw [absorbedPhysicalLaw,Measure.map_map continuous_coe_real_ereal.measurable
    (((F.absorbed y).path_adapted t).mono (ℱ.le t)).measurable,ScalarInteriorFamily.absorbedLaw]
  apply Measure.map_congr
  exact ((F.absorbed y).ae_eq_interiorLifetime_and_absorbedPaths E.regular.dual
    y.property.1 y.property.2 (subset_univ _) (G.interior y)).mono fun _ h => (h.2 t).symm

end ScalarTwoRegularSiegmundFamily

end InterlacingDiffusions.Stochastic
