module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeAbsorbedBlockBEstimates
public import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical

/-! The physical two-wall diffusion and the usual interior-killed primal
diffusion use the same trajectory before the first endpoint hit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "σ" => (fun z => Real.sqrt (2*a z))

private theorem push_zero_of_avoids_contact (k : StieltjesFunction ℝ≥0)
    {T t : ℝ≥0} (ht : t ≤ T) (hk : k 0 = 0) {contact : ℝ≥0 → Prop}
    (hcontact : ∀ᵐ s ∂k.measure.restrict (Iic T), contact s)
    (havoid : ∀ s ∈ Ioc 0 t, ¬ contact s) :
    k t = 0 := by
  have hFalse : ∀ᵐ s ∂k.measure.restrict (Ioc 0 t), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun _ hs => hs.2.trans ht) hcontact, ae_restrict_mem measurableSet_Ioc]
      with s hs hmem
    exact havoid s hmem hs
  have hzero : k.measure (Ioc 0 t) = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using ae_iff.mp hFalse
  exact (Reflection.stieltjes_eq_of_measure_Ioc_zero k bot_le hzero).symm.trans hk

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)

include hlu hNull R in
/-- Driven by the same Brownian motion, the actual continuation with
both reflecting walls agrees with the interior diffusion up to its
strict killing time. -/
theorem reflectedPath_agrees_before_interior_lifetime (x : I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < (G.interior x).lifetime ω →
      (F.reflected ⟨x.val, Ioo_subset_Icc_self x.property⟩).path t ω =
        (G.interior x).path t ω := by
  let xc : Icc l u := ⟨x.val,Ioo_subset_Icc_self x.property⟩
  let D' := exhaustionAtStart D (startingStage D x) (mem_startingStage D x)
  let Z := G.interior x
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ Z.clock n ω,
      (F.reflected xc).path t ω = (Z.prefix_data n).path t ω := by
    let p := D'.lower n
    let q := D'.upper n
    let T := scalarInteriorHorizon n
    let U := (Z.prefix_data n).toUnreflected (Z.noise_cap n) (Z.noise_bound n)
    have hpx : p < x := D'.lower_initial n
    have hxq : x.val < q := D'.upper_initial n
    have hJ : Icc p q ⊆ I := D'.inside n
    have hp : l < p := (hJ ⟨le_rfl,(hpx.trans hxq).le⟩).1
    have hq : q < u := (hJ ⟨(hpx.trans hxq).le,le_rfl⟩).2
    have hT := scalarInteriorHorizon_pos n
    obtain ⟨S,hS,_,_,_,_⟩ :=
      F.exists_sourceReflectedPrefix hlu (fun N _ hN => hNull N hN) xc T
    have hS0 : S.path 0 =ᵐ[P] fun _ => x.val := by
      rw [hS]
      exact ae_of_all _ fun ω =>
        (F.reflected xc).path_initial E.regular (mem_univ _) (subset_univ _)
          ⟨by linarith [x.property.1],by linarith [x.property.2]⟩ ω
    let sS := scalarInteriorSensor S.path p q
    let sU := scalarInteriorSensor U.path p q
    let s := fun t ω => min (sS t ω) (sU t ω)
    let κ := boundedClosedExitTime s T
    have hκ (ω : Ω) : κ ω = min (scalarInteriorExit S.path p q T ω) (Z.clock n ω) := by
      have h := boundedClosedExitTime_min_sensor_horizon sS sU T T ω
      have hUcl : boundedClosedExitTime sU T ω = Z.clock n ω := rfl
      rw [← hUcl]
      simpa only [κ,s,min_self,scalarInteriorExit] using h
    have hκS (ω : Ω) := (hκ ω).trans_le (min_le_left _ _)
    have hκU (ω : Ω) := (hκ ω).trans_le (min_le_right _ _)
    have hκT (ω : Ω) : κ ω ≤ T := boundedClosedExitTime_le _ _ _
    have hSB : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, S.path t ω ∈ Icc p q := by
      filter_upwards [S.continuous_path,hS0] with ω hC h0 t ht
      exact scalarInteriorExit_bounds S.path p q T ω hC hT
        (by rw [h0]; exact hpx) (by rw [h0]; exact hxq) (ht.trans (hκS ω))
    have hUB : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, U.path t ω ∈ Icc p q :=
      ae_of_all _ fun ω t ht => (Z.prefix_data n).prefix_bounds hT hpx hxq ω
        (ht.trans (hκU ω))
    have hPush : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
        S.lowerPush ω t = 0 ∧ S.upperPush ω t = 0 := by
      filter_upwards [hSB,S.lower_zero,S.upper_zero,S.lower_contact,S.upper_contact]
        with ω hb hl hu hLc hUc t ht
      constructor
      · exact push_zero_of_avoids_contact _ (ht.trans (hκT ω)) hl hLc
          (fun s hs => (hp.trans_le (hb s (hs.2.trans ht)).1).ne')
      · exact push_zero_of_avoids_contact _ (ht.trans (hκT ω)) hu hUc
          (fun s hs => ((hb s (hs.2.trans ht)).2.trans_lt hq).ne)
    let S₀ : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b κ :=
      { path := S.path
        noise := S.noise
        drift := S.drift
        adapted := S.adapted
        continuous_path := S.continuous_path
        noise_adapted := S.noise_adapted
        noise_continuous := S.noise_continuous
        drift_adapted := S.drift_adapted
        drift_continuous := S.drift_continuous
        drift_integrable := S.drift_integrable
        noise_prefix := S.noise_prefix.mono fun ω h t ht => h t (ht.trans (hκT ω))
        drift_prefix := S.drift_prefix.mono fun ω h t ht => h t (ht.trans (hκT ω))
        integral_equation := by
          filter_upwards [S.integral_equation,hPush] with ω h hp t ht
          simpa only [(hp t ht).1,(hp t ht).2,sub_zero] using h t (ht.trans (hκT ω)) }
    let U₀ := U.scalarRestrict κ (ae_of_all _ hκU)
    have hSa := scalarInteriorSensor_adapted ℱ S.path p q S.adapted
    have hUa := scalarInteriorSensor_adapted ℱ U.path p q U.adapted
    have hsA : StronglyAdapted ℱ s := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hSa t).prodMk (hUa t))
    have hsC : ∀ᵐ ω ∂P, Continuous (fun t => s t ω) := by
      filter_upwards [S.continuous_path,U.continuous_path] with ω hS hU
      exact (scalarInteriorSensor_continuous S.path p q ω hS).min
        (scalarInteriorSensor_continuous U.path p q ω hU)
    have h0 : S₀.path 0 =ᵐ[P] U₀.path 0 := by
      filter_upwards [hS0] with ω hs
      exact hs.trans ((Z.prefix_data n).initial ω).symm
    have hSame := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
      (hpx.trans hxq).le hJ hsA hsC S₀ U₀ hSB hUB h0
    filter_upwards [hSame,S.continuous_path,U.continuous_path] with ω hSame hCS hCU
    have hEq : scalarInteriorExit S.path p q T ω = Z.clock n ω := by
      apply scalar_closedExit_eq_of_shared_prefix sS sU T ω
        (scalarInteriorSensor_continuous S.path p q ω hCS)
        (scalarInteriorSensor_continuous U.path p q ω hCU)
      intro t ht
      have he := hSame t (by change t ≤ κ ω; rw [hκ]; exact ht)
      dsimp only [sS,sU,scalarInteriorSensor,S₀,U₀,UnreflectedPrefixEquation.scalarRestrict] at he ⊢
      rw [he]
    intro t ht
    rw [← hS]
    exact hSame t (by change t ≤ κ ω; rw [hκ,hEq,min_self]; exact ht)
  filter_upwards [ae_all_iff.mpr hStage, Z.path_prefix] with ω hStage hZ t ht
  obtain ⟨n,hn⟩ := (Z.clock_lt_lifetime_coverage ω t).mp ht
  exact (hStage n t hn.le).trans (hZ n t hn.le).symm

include hNull R in
/-- The continued CDF and the interior absorbing CDF can differ only
on the event that the original diffusion has already hit an endpoint. -/
theorem abs_reflectedClosedRealCDF_sub_interior_le_mass_defect
    (t : ℝ≥0) (x : I) (y : ℝ) :
    |F.reflectedClosedRealCDF hlu t x.val y - G.absorbedRealCDF t x.val y| ≤
      1 - (G.kernel R (x,t)).real univ := by
  let xc : Icc l u := ⟨x.val,Ioo_subset_Icc_self x.property⟩
  let X := (F.reflected xc).path
  let Z := G.interior x
  let Alive : Set Ω := {ω | (t : WithTop ℝ≥0) < Z.lifetime ω}
  let A : Set Ω := {ω | X t ω ≤ y}
  let V : Set Ω := {ω | Z.absorbedPath t ω ≤ (y : EReal)}
  have hXm : Measurable (X t) := (((F.reflected xc).path_adapted t).mono (ℱ.le t)).measurable
  have hZm : Measurable (Z.absorbedPath t) :=
    Z.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hAm : MeasurableSet A := hXm measurableSet_Iic
  have hVm : MeasurableSet V := hZm measurableSet_Iic
  have hAlive : MeasurableSet Alive := ℱ.le t _ (Z.survival_measurableSet t)
  have hA : F.reflectedClosedRealCDF hlu t x.val y = P.real A := by
    rw [F.reflectedClosedRealCDF_eq_of_mem hlu t xc.property,reflectedRealCDF,measureReal_def,
      Measure.map_apply hXm measurableSet_Iic]
    rfl
  have hV : G.absorbedRealCDF t x.val y = P.real V := by
    rw [G.absorbedRealCDF_apply x.property,measureReal_def,ScalarInteriorFamily.absorbedLaw,
      Measure.map_apply hZm measurableSet_Iic]
    rfl
  have hMass : (G.kernel R (x,t)).real univ = P.real Alive := by
    rw [measureReal_def,G.kernel_apply R x t,ScalarInteriorFamily.killedLaw,
      Measure.map_apply ((Z.path_adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
    rfl
  rw [hA,hV,hMass,← probReal_compl_eq_one_sub hAlive]
  refine (abs_measureReal_sub_le_measureReal_symmDiff hAm.nullMeasurableSet hVm.nullMeasurableSet).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [F.reflectedPath_agrees_before_interior_lifetime hlu hNull R G x] with ω hω hbad
  intro hIn
  have hZ : (t : WithTop ℝ≥0) < Z.lifetime ω := hIn
  have he : Z.absorbedPath t ω = (X t ω : EReal) := by
    rw [ScalarInteriorFamily.absorbedPath,ite_eq_left hZ,← hω t hZ]
  have hSide : ω ∈ A ↔ ω ∈ V := by
    change X t ω ≤ y ↔ Z.absorbedPath t ω ≤ (y : EReal)
    rw [he]
    exact EReal.coe_le_coe_iff.symm
  exact (mem_symmDiff.mp hbad).elim (fun h => h.2 (hSide.mp h.1)) (fun h => h.2 (hSide.mpr h.1))

variable (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb

/-- The killed primal transition is a submeasure of the physical
continued row, with the same strict lifetime used in the coupling. -/
theorem interior_kernel_le_ambientReflectedTimeKernel (t : ℝ≥0) (x : I) :
    G.kernel R (x,t) ≤ κ t x.val := by
  let xc : Icc l u := ⟨x.val,Ioo_subset_Icc_self x.property⟩
  let X := (F.reflected xc).path
  let Z := G.interior x
  have hκ : κ t x.val = P.map (X t) := by
    change (F.reflectedTimeLaw hlu t (projIcc l u hlu.le x.val)).map Subtype.val = _
    rw [projIcc_of_mem hlu.le xc.property,F.map_reflectedTimeLaw_coe]
  apply Measure.le_iff.mpr
  intro A hA
  have hXm : Measurable (X t) := (((F.reflected xc).path_adapted t).mono (ℱ.le t)).measurable
  have hZm : Measurable (Z.path t) := ((Z.path_adapted t).mono (ℱ.le t)).measurable
  rw [G.kernel_apply R x t,hκ,ScalarInteriorFamily.killedLaw,
    Measure.map_apply hZm hA,Measure.map_apply hXm hA,Measure.restrict_apply (hZm hA)]
  apply measure_mono_ae
  filter_upwards [F.reflectedPath_agrees_before_interior_lifetime hlu hNull R G x] with ω hω hZ
  change (F.reflected xc).path t ω ∈ A
  rw [hω t hZ.2]
  exact hZ.1

/-- On every measurable terminal event the continued row gains at most
the entire mass lost by the interior-killed row. -/
theorem ambientReflectedTimeKernel_compare_interior (t : ℝ≥0) (x : I) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (G.kernel R (x,t)).real A ≤ (κ t x.val).real A ∧
    (κ t x.val).real A ≤ (G.kernel R (x,t)).real A + (1-(G.kernel R (x,t)).real univ) := by
  let μ := κ t x.val
  let η := G.kernel R (x,t)
  have hOrd : η ≤ μ := F.interior_kernel_le_ambientReflectedTimeKernel hlu hNull R G L hb t x
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (κ t x.val))
  let _ : IsFiniteMeasure η := ⟨(G.kernel_mass_le_one R (x,t)).trans_lt ENNReal.one_lt_top⟩
  have hMono (S : Set ℝ) : η.real S ≤ μ.real S :=
    ENNReal.toReal_mono (measure_ne_top μ S) (hOrd S)
  have hμ : μ.real univ ≤ 1 := by
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (F.ambientReflectedTimeKernel_mass_le_one hlu hNull L hb t x.val)
  refine ⟨hMono A,?_⟩
  linarith only [measureReal_add_measureReal_compl (μ := μ) hA,
    measureReal_add_measureReal_compl (μ := η) hA, hMono Aᶜ,hμ]

include R G in
/-- The physical continued row has arbitrarily high polynomial
small-time displacement tails on compact interior windows. -/
theorem ambientReflectedTimeKernel_displacement_tail_le_pow {α β ε : ℝ}
    (hαβ : α ≤ β) (hJ : Icc α β ⊆ I) (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ x : I, x.val ∈ Icc α β →
      ∀ (n : ℕ) (t : ℝ≥0),
        (κ t x.val).real {y | ε ≤ |y-x.val|} ≤ C n*(t:ℝ)^n := by
  obtain ⟨A,hA,hTail⟩ := G.kernel_displacement_tail_le_pow R hαβ hJ hε
  obtain ⟨D₀,hD₀,hDefect⟩ := G.kernel_mass_defect_le_pow R hαβ hJ
  refine ⟨fun n => A n+D₀ n,fun n => add_nonneg (hA n) (hD₀ n),fun x hx n t => ?_⟩
  have hSet : MeasurableSet {y : ℝ | ε ≤ |y-x.val|} := measurableSet_le measurable_const (by fun_prop)
  exact (F.ambientReflectedTimeKernel_compare_interior hlu hNull R G L hb t x hSet).2.trans
    ((add_le_add (hTail x hx n t) (hDefect x hx n t)).trans_eq (by ring))

include hNull R G in
/-- On compact interior windows the actual continued B entry has a
uniform bound and tends to its step value off the diagonal to every
polynomial order. -/
theorem reflectedClosedRealCDF_B_entry_bounds {c₀ : ℝ} (hc : c₀ ∈ I) {k α β ε : ℝ}
    (hαβ : α ≤ β) (hJ : Icc α β ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      (∀ (t : ℝ≥0) (x : I), x.val ∈ Icc α β → ∀ y ∈ Icc α β, ∀ d : ℝ, d = 0 ∨ d = 1 →
        |scalarScaleDensity a b c₀ k y*(F.reflectedClosedRealCDF hlu t x.val y-d)| ≤ M) ∧
      ∀ (t : ℝ≥0) (x : I), x.val ∈ Icc α β → ∀ y ∈ Icc α β, ε ≤ |y-x.val| →
        ∀ n, |scalarScaleDensity a b c₀ k y*
          (F.reflectedClosedRealCDF hlu t x.val y-(if x.val ≤ y then 1 else 0))|
          ≤ C n*(t:ℝ)^n := by
  have hcont : ContinuousOn (scalarScaleDensity a b c₀ k) (Icc α β) :=
    (R.scaleDensity_continuousOn hc k).mono hJ
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let M := max 0 A
  have hM : 0 ≤ M := le_max_left _ _
  have hScale (z : ℝ) (hz : z ∈ Icc α β) : |scalarScaleDensity a b c₀ k z| ≤ M :=
    (hA z hz).trans (le_max_right _ _)
  obtain ⟨B₀,hB₀,hTail⟩ := G.absorbedRealCDF_sub_step_le_pow R hαβ hJ hε
  obtain ⟨D₀,hD₀,hDefect⟩ := G.kernel_mass_defect_le_pow R hαβ hJ
  refine ⟨M,hM,fun n => M*(B₀ n+D₀ n),fun n => mul_nonneg hM (add_nonneg (hB₀ n) (hD₀ n)),?_,?_⟩
  · intro t x _ y hy d hd
    have h₀ : 0 ≤ F.reflectedClosedRealCDF hlu t x.val y := ENNReal.toReal_nonneg
    have h₁ : F.reflectedClosedRealCDF hlu t x.val y ≤ 1 := by
      let xc := projIcc l u hlu.le x.val
      have hm : Measurable ((F.reflected xc).path t) :=
        (((F.reflected xc).path_adapted t).mono (ℱ.le t)).measurable
      change (P.map ((F.reflected xc).path t)).real (Iic y) ≤ 1
      rw [measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def]
      exact measureReal_le_one
    have hCDF : |F.reflectedClosedRealCDF hlu t x.val y-d| ≤ 1 := by
      rcases hd with rfl|rfl
      · simpa only [sub_zero,abs_of_nonneg h₀] using h₁
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
        linarith only [h₀]
    rw [abs_mul, ← mul_one M]
    exact mul_le_mul (hScale y hy) hCDF (abs_nonneg _) hM
  · intro t x hx y hy hSep n
    let d : ℝ := if x.val ≤ y then 1 else 0
    have hErr : |F.reflectedClosedRealCDF hlu t x.val y - G.absorbedRealCDF t x.val y| ≤
        D₀ n*(t:ℝ)^n :=
      (F.abs_reflectedClosedRealCDF_sub_interior_le_mass_defect hlu hNull R G t x y).trans (hDefect x hx n t)
    have hCDF : |F.reflectedClosedRealCDF hlu t x.val y-d| ≤ (B₀ n+D₀ n)*(t:ℝ)^n := by
      have hTri := abs_sub_le (F.reflectedClosedRealCDF hlu t x.val y) (G.absorbedRealCDF t x.val y) d
      have hOrig : |G.absorbedRealCDF t x.val y - d| ≤ B₀ n*(t:ℝ)^n := hTail x hx n t y hSep
      exact hTri.trans ((add_le_add hErr hOrig).trans_eq (by ring))
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hScale y hy) hCDF (abs_nonneg _) hM

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
