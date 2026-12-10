module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallFiniteModels
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallMixedRegularComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MixedSiegmundOrientation
public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedSiegmund

/-! Exact physical Siegmund duality with one regular reflecting wall and
an opposite nonregular end. At each artificial compact wall either the
primal reflection or the dual reflection disappears by nonarrival. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x y : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {J : ScalarInteriorExhaustion I y}
  (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))
  (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) J)

theorem regularReflecting_absorbed_siegmund_zero :
    (X.absorbedLaw 0).real (Iic (y : EReal)) = (Y.absorbedLaw 0).real (Ici (x : EReal)) := by
  have hX : X.absorbedPath 0 = fun _ => (x : EReal) := funext X.absorbedPath_zero
  have hY : Y.absorbedPath 0 = fun _ => (y : EReal) := by
    funext ω
    have hPos : ((0 : ℝ≥0) : WithTop ℝ≥0) < Y.lifetime ω := by
      simpa only [WithTop.coe_zero] using Y.lifetime_pos ω
    rw [ScalarInteriorFamily.absorbedPath,ite_eq_left hPos,Y.path_initial]
  rw [ScalarOneWallFamily.absorbedLaw,ScalarInteriorFamily.absorbedLaw,hX,hY,
    Measure.map_const,Measure.map_const,measure_univ,one_smul,one_smul,measureReal_def,measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases hxy : (x : EReal) ≤ (y : EReal)
  · rw [indicator_of_mem (show (x : EReal) ∈ Iic (y : EReal) from hxy),
      indicator_of_mem (show (y : EReal) ∈ Ici (x : EReal) from hxy)]
    rfl
  · rw [indicator_of_notMem (show (x : EReal) ∉ Iic (y : EReal) from hxy),
      indicator_of_notMem (show (y : EReal) ∉ Ici (x : EReal) from hxy)]

/-- The actual mixed physical laws obey the inclusive Siegmund comparison.
Besides the genuine fixed regular wall, the opposite endpoint may be
accessible on one side. The hypothesis concerns the other side's
nonarrival at that same physical endpoint. -/
theorem regularReflecting_absorbed_siegmund_of_opposite_nonarrival_noYW
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) (dualReflectArtificial : Bool)
    (hXNo : dualReflectArtificial = false → ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    (hYNo : dualReflectArtificial = true → ∀ᵐ ω ∂P, Y.absorbedPath t ω ≠ E.oppositeEndpoint) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  by_cases ht : t = 0
  · subst t
    exact regularReflecting_absorbed_siegmund_zero X Y
  have hPos := pos_iff_ne_zero.mpr ht
  obtain ⟨k,hk⟩ := scalarInteriorHorizon_covers t
  obtain ⟨i,hi⟩ := eventually_atTop.mp (E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hx)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hy)
  let N := max k (max i j)
  let m (n : ℕ) := n + N
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_iff_nat N).mpr tendsto_id
  have hN (n : ℕ) : N ≤ m n := Nat.le_add_left N n
  have htM (n : ℕ) : t ≤ scalarInteriorHorizon (m n) :=
    hk.le.trans (scalarInteriorHorizon_monotone ((le_max_left _ _).trans (hN n)))
  let l (n : ℕ) := E.lower (m n)
  let u (n : ℕ) := E.upper (m n)
  let c (n : ℕ) := (l n + u n) / 2
  have hxn (n : ℕ) : x ∈ Ioo (l n) (u n) := hi (m n)
    (((le_max_left _ _).trans (le_max_right k (max i j))).trans (hN n))
  have hyn (n : ℕ) : y ∈ Ioo (l n) (u n) := hj (m n)
    (((le_max_right _ _).trans (le_max_right k (max i j))).trans (hN n))
  have hlu (n : ℕ) : l n < u n := E.lower_lt_upper (m n)
  have hl (n : ℕ) : l n - 1 < l n := by linarith
  have hu (n : ℕ) : u n < u n + 1 := by linarith
  have hc (n : ℕ) : c n ∈ Ioo (l n - 1) (u n + 1) := by
    have he := hlu n
    change l n - 1 < (l n + u n)/2 ∧ (l n + u n)/2 < u n + 1
    exact ⟨by linarith,by linarith⟩
  let A (n : ℕ) := Classical.choice (E.exists_twoRegularExtension_of_bcPlus R D (m n))
  choose U V hBoth using fun n => exists_compact_reflected_absorbed_siegmund_of_regular hB ℱ hBa hind hnull
    (A n).regular (hc n) (hl n) (hlu n) (hu n) (subset_univ _)
  let W (n : ℕ) (z : Icc (l n) (u n)) :=
    (exists_compact_reflectedScaleFamily_of_regular hB ℱ hBa hind hnull (A n).regular.dual
      (mem_univ (c n)) (hl n) (hlu n) (hu n) (subset_univ _) z.property).some
  let U₀ (n : ℕ) := U n ⟨x,Ioo_subset_Icc_self (hxn n)⟩
  let V₀ (n : ℕ) := V n ⟨y,hyn n⟩
  let W₀ (n : ℕ) := W n ⟨y,Ioo_subset_Icc_self (hyn n)⟩
  let Xn (n : ℕ) : Ω → ℝ := if dualReflectArtificial then (U₀ n).mixedPath isLower t else (U₀ n).path t
  let Yn (n : ℕ) : Ω → ℝ := if dualReflectArtificial then (W₀ n).mixedPath (!isLower) t else (V₀ n).path t
  have hUa (n : ℕ) : AEMeasurable (Xn n) P := by
    cases dualReflectArtificial
    · exact (((U₀ n).path_adapted t).mono (ℱ.le t)).aemeasurable
    · exact (U₀ n).mixedPath_aemeasurable_of_regular (A n).regular (mem_univ _) (hlu n)
        (mem_univ _) (mem_univ _) isLower t
  have hVa (n : ℕ) : AEMeasurable (Yn n) P := by
    cases dualReflectArtificial
    · exact (((V₀ n).path_adapted t).mono (ℱ.le t)).aemeasurable
    · exact (W₀ n).mixedPath_aemeasurable_of_regular (A n).regular.dual (mem_univ _) (hlu n)
        (mem_univ _) (mem_univ _) (!isLower) t
  have hUle (n : ℕ) : (Measure.map (Xn n) P).real (Iic y) = (Measure.map (Yn n) P).real (Ici x) := by
    cases dualReflectArtificial
    · exact hBoth n ⟨x,hxn n⟩ ⟨y,hyn n⟩ t
    · exact compact_mixed_siegmund_oriented (U n) (W n) (A n).regular (hc n) (hl n) (hlu n)
        (hu n) (subset_univ _) (hxn n) (hyn n) isLower hPos
  have hUMatch := ae_all_iff.mpr fun n =>
    X.mixedPath_eq_compactAbsorbedObservation_of_regular_chart hnull (m n) (A n) (U₀ n)
  have hULim : ∀ᵐ ω ∂P, Tendsto (fun n => (Xn n ω : EReal)) atTop (𝓝 (X.absorbedPath t ω)) := by
    cases dualReflectArtificial
    · filter_upwards [X.compactAbsorbedObservation_tendsto R D t,hUMatch,hXNo rfl,
        X.consistency_event,X.path_push_prefix] with ω hLim hMatch hLife hCons hPre
      obtain ⟨q,hq⟩ := (X.clock_lt_lifetime_coverage ω t).mp (hLife ▸ WithTop.coe_lt_top _)
      refine (hLim.comp hm).congr' ?_
      filter_upwards [hm.eventually (eventually_ge_atTop q)] with n hn
      have hTime : t ≤ X.clock (m n) ω := hq.le.trans (hCons q (m n) hn).1
      show (X.compactAbsorbedObservation (m n) t ω : EReal) = ((U₀ n).path t ω : EReal)
      rw [ScalarOneWallFamily.compactAbsorbedObservation,min_eq_left hTime,← (hPre (m n) t hTime).1]
      exact congrArg Real.toEReal ((hMatch n).2.1 t hTime).symm
    · filter_upwards [X.compactAbsorbedObservation_tendsto R D t,hUMatch] with ω hLim hMatch
      exact (hLim.comp hm).congr fun n =>
        congrArg Real.toEReal ((hMatch n).2.2 t (htM n)).symm
  have hYDiff (n : ℕ) : EqOn (A n).diffusion a (Icc (l n) (u n) ∩ I) := fun _ h =>
    (A n).diffusion_eq h.1
  have hYDual (n : ℕ) : EqOn (A n).dualDrift (fun z => deriv a z - b z) (Icc (l n) (u n) ∩ I) :=
    (A n).dualDrift_eq_on_overlap R (hlu n)
  have hVLim : ∀ᵐ ω ∂P, Tendsto (fun n => (Yn n ω : EReal)) atTop (𝓝 (Y.absorbedPath t ω)) := by
    have hLim := Y.physicalChartObservation_tendsto E R.dual D.endpoint_outside hnull t
    cases dualReflectArtificial
    · have hEq := ae_all_iff.mpr fun n => Y.compactAbsorbed_matches_physicalChartObservation E R.dual
        hnull (A n).regular.dual (m n) (m n) (hyn n) (subset_univ _) (hYDiff n) (hYDual n) (V₀ n)
      filter_upwards [hLim,hEq] with ω hLim hEq
      exact (hLim.comp hm).congr fun n => congrArg Real.toEReal ((hEq n).2.2 t (htM n)).symm
    · have hEq := ae_all_iff.mpr fun n =>
        Y.compactMixed_matches_physicalChartObservation_of_strict_artificial E R.dual D.endpoint_outside
          hnull (A n).regular.dual (m n) (m n) (hyn n) (mem_univ _) (hl n) (hu n) (subset_univ _)
          (hYDiff n) (hYDual n) (V₀ n) (W₀ n) t (htM n)
      have hNo := Y.eventually_strict_artificial_of_absorbedPath_ne_opposite E R.dual hnull t
      filter_upwards [hLim,hEq,hNo,hYNo rfl] with ω hLim hEq hStrict hNo
      refine (hLim.comp hm).congr' ?_
      filter_upwards [hm.eventually (hStrict hNo)] with n hn
      exact congrArg Real.toEReal (hEq n hn).symm
  have hXCdf := cdfMeasureReal_Iic_tendsto_of_aemeasurable
    (fun n => continuous_coe_real_ereal.measurable.comp_aemeasurable (hUa n))
    (Measurable.of_uncurry_left (f := X.absorbedPath) (x := t) X.absorbedPath_jointlyMeasurable)
    hULim (y : EReal) (X.absorbedLaw_singleton_of_mem R D hPos (mem_insert_of_mem _ hy))
  have hYCdf := cdfMeasureReal_Ici_tendsto_of_aemeasurable
    (fun n => continuous_coe_real_ereal.measurable.comp_aemeasurable (hVa n))
    (Y.absorbedPath_jointlyMeasurable.of_uncurry_left (x := t)) hVLim (x : EReal)
    (Y.absorbedLaw_singleton_interior R.dual hnull hPos hx)
  have hEq (n : ℕ) :
      (Measure.map (fun ω => (Xn n ω : EReal)) P).real (Iic (y : EReal)) =
      (Measure.map (fun ω => (Yn n ω : EReal)) P).real (Ici (x : EReal)) := by
    rw [map_toEReal_real_Iic (hUa n),map_toEReal_real_Ici (hVa n)]
    exact hUle n
  exact tendsto_nhds_unique (hXCdf.congr hEq) hYCdf


set_option linter.unusedVariables false in
theorem regularReflecting_absorbed_siegmund_of_opposite_nonarrival
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) (dualReflectArtificial : Bool)
    (hXNo : dualReflectArtificial = false → ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    (hYNo : dualReflectArtificial = true → ∀ᵐ ω ∂P, Y.absorbedPath t ω ≠ E.oppositeEndpoint) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) :=
  regularReflecting_absorbed_siegmund_of_opposite_nonarrival_noYW X Y R D hnull hx hy t dualReflectArtificial hXNo hYNo

end InterlacingDiffusions.Stochastic.ScalarStartLaw
