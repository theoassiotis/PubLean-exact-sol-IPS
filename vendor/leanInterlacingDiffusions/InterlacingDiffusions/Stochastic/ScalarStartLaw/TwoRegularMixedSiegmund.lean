module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MixedSiegmundOrientation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSourceSDER
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import LaguerreEvolution.Internal.ClosedExitClockControl

/-! With two finite regular walls, the physical mixed primal and dual
retain their exact absorbing wall and their actual source SDER prefix.
Both wall orientations use the same original closed coefficient chart. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

namespace ScalarCompactReflectedScaleFamily

variable {a b a' b' : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

theorem exists_mixed_source_prefix_congr_coefficients (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hSeg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ha : EqOn a a' (Icc l u)) (hb : EqOn b b' (Icc l u))
    (reflectLower : Bool) (T : ℝ≥0) :
    ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a' z)) b'
      reflectLower (compactScalarOneWall reflectLower l u) (F.mixedClock reflectLower T),
      S.path = F.path ∧
      ∀ ω t, t ≤ F.mixedClock reflectLower T ω → S.path t ω = F.mixedPath reflectLower t ω := by
  obtain ⟨Q,hQ,hMatch⟩ := F.exists_mixed_source_oneWallPrefixEquation R hc hAl hlu huC hSeg hnull
    reflectLower T
  have hRange : ∀ᵐ ω ∂P, ∀ t, Q.path t ω ∈ Icc l u := by
    rw [hQ]
    exact (F.path_regular R hc hAl hlu huC hSeg).mono fun _ h => h.2
  let S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a' z)) b'
      reflectLower (compactScalarOneWall reflectLower l u) (F.mixedClock reflectLower T) := {
    Q with
    noise_prefix := by
      filter_upwards [Q.noise_prefix,hRange] with ω he h t ht
      rw [he t ht,ha (h t)]
    drift_prefix := by
      filter_upwards [Q.drift_prefix,hRange] with ω he h t ht
      exact (he t ht).trans (hb (h t))
  }
  exact ⟨S,hQ,hMatch⟩

/-- A hit strictly before the cap is contact with the actual opposite
physical wall, which the conservatively absorbed mixed state retains. -/
theorem mixedPath_stays_at_absorbing_wall_of_hit
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hAl : A < l) (hlu : l < u)
    (huC : u < C) (hSeg : Icc A C ⊆ I) (reflectLower : Bool) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, F.mixedClock reflectLower T ω < T →
      ∀ t ≥ F.mixedClock reflectLower T ω, F.mixedPath reflectLower t ω = if reflectLower then u else l := by
  filter_upwards [F.mixedClock_eq_source_exit R hc hAl hlu huC hSeg reflectLower,
    F.path_regular R hc hAl hlu huC hSeg] with ω hClock hC
  let τ := F.mixedClock reflectLower T ω
  intro hτ t ht
  let e := if reflectLower then u else l
  let q := halfLineSensor (!reflectLower) e F.path
  have hRaw (S : ℝ≥0) : F.mixedClock reflectLower S ω = boundedClosedExitTime q S ω := hClock S
  have hτ' : boundedClosedExitTime q T ω < T := by rwa [← hRaw T]
  have hQ : Continuous (q · ω) := halfLineSensor_continuous (!reflectLower) e F.path ω hC.1
  have hTouch : q τ ω ≤ 0 := by
    change q (F.mixedClock reflectLower T ω) ω ≤ 0
    rw [hRaw T]
    exact boundedClosedExitTime_touch q T ω hQ hτ'
  have hWall : F.path τ ω = e := by
    have hR := hC.2 τ
    cases reflectLower
    · change F.path τ ω - l ≤ 0 at hTouch
      exact le_antisymm (sub_nonpos.mp hTouch) hR.1
    · change u - F.path τ ω ≤ 0 at hTouch
      exact le_antisymm hR.2 (sub_nonpos.mp hTouch)
  have hκ : F.mixedClock reflectLower t ω = τ := by
    rcases le_total t T with h | h
    · exact (F.mixedClock_prefix reflectLower h ω).trans (min_eq_right ht)
    · have he : τ = min T (F.mixedClock reflectLower t ω) := F.mixedClock_prefix reflectLower h ω
      have hLe : F.mixedClock reflectLower t ω ≤ T := by
        by_contra! hn
        exact hτ.ne (he.trans (min_eq_left hn.le))
      exact (he.trans (min_eq_right hLe)).symm
  rw [mixedPath,hκ]
  exact hWall

end ScalarCompactReflectedScaleFamily

structure ScalarTwoRegularMixedSiegmundFamily
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) where
  primal : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind
    E.diffusion E.drift univ (l-1) l x.val u (u+1) ((l+u)/2)
  dual : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind
    E.diffusion E.dualDrift univ (l-1) l x.val u (u+1) ((l+u)/2)

theorem exists_scalarTwoRegularMixedSiegmundFamily
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) :
    Nonempty (ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
      (hind := hind) E) := by
  have hc : (l + u) / 2 ∈ Ioo (l - 1) (u + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨F,G,_⟩ := exists_compact_mixed_siegmund_of_regular hB ℱ hBa hind hnull E.regular hc
    (show l - 1 < l by linarith) hlu (show u < u + 1 by linarith) (subset_univ _)
  exact ⟨⟨F,G⟩⟩


theorem exists_scalarTwoRegularMixedSiegmundFamily_of_bcPlus
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) :
    ∃ E : ScalarTwoRegularExtension a b l u,
      Nonempty (ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
        (hind := hind) E) := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  exact ⟨E,exists_scalarTwoRegularMixedSiegmundFamily hB ℱ hBa hind hnull E hlu⟩

namespace ScalarTwoRegularMixedSiegmundFamily

variable {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind) E)

theorem cdf (hlu : l < u) (x y : Ioo l u) (reflectLower : Bool) (t : ℝ≥0) :
    (Measure.map ((F.primal ⟨x.val,Ioo_subset_Icc_self x.property⟩).mixedPath reflectLower t) P).real (Iic y.val) =
      (Measure.map ((F.dual ⟨y.val,Ioo_subset_Icc_self y.property⟩).mixedPath (!reflectLower) t) P).real (Ici x.val) := by
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hc : (l+u)/2 ∈ Ioo (l-1) (u+1) := ⟨by linarith,by linarith⟩
  by_cases ht : t = 0
  · subst t
    let X := F.primal ⟨x.val,Ioo_subset_Icc_self x.property⟩
    let Y := F.dual ⟨y.val,Ioo_subset_Icc_self y.property⟩
    have hX : X.mixedPath reflectLower 0 = fun _ => x.val := by
      funext ω
      have h := le_antisymm (X.mixedClock_le reflectLower 0 ω) bot_le
      rw [ScalarCompactReflectedScaleFamily.mixedPath,h]
      exact X.path_initial E.regular (mem_univ _) (subset_univ _)
        (Icc_subset_Icc hAl.le huC.le (Ioo_subset_Icc_self x.property)) ω
    have hY : Y.mixedPath (!reflectLower) 0 = fun _ => y.val := by
      funext ω
      have h := le_antisymm (Y.mixedClock_le (!reflectLower) 0 ω) bot_le
      rw [ScalarCompactReflectedScaleFamily.mixedPath,h]
      exact Y.path_initial E.regular.dual (mem_univ _) (subset_univ _)
        (Icc_subset_Icc hAl.le huC.le (Ioo_subset_Icc_self y.property)) ω
    change (Measure.map (X.mixedPath reflectLower 0) P).real (Iic y.val) =
      (Measure.map (Y.mixedPath (!reflectLower) 0) P).real (Ici x.val)
    rw [hX,hY,Measure.map_const,Measure.map_const,measure_univ,one_smul,one_smul,
      measureReal_def,measureReal_def,Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Ici]
    by_cases hxy : x.val ≤ y.val
    · rw [indicator_of_mem (show x.val ∈ Iic y.val from hxy),
        indicator_of_mem (show y.val ∈ Ici x.val from hxy)]
      rfl
    · rw [indicator_of_notMem (show x.val ∉ Iic y.val from hxy),
        indicator_of_notMem (show y.val ∉ Ici x.val from hxy)]
  · exact compact_mixed_siegmund_oriented F.primal F.dual E.regular hc hAl hlu huC (subset_univ _)
      x.property y.property reflectLower (pos_iff_ne_zero.mpr ht)

theorem exists_primalSourcePrefix (hlu : l < u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (reflectLower : Bool) (T : ℝ≥0) :
    ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      reflectLower (compactScalarOneWall reflectLower l u) ((F.primal x).mixedClock reflectLower T),
      S.path = (F.primal x).path ∧
      ∀ ω t, t ≤ (F.primal x).mixedClock reflectLower T ω → S.path t ω = (F.primal x).mixedPath reflectLower t ω :=
  (F.primal x).exists_mixed_source_prefix_congr_coefficients E.regular (mem_univ _)
    (by linarith) hlu (by linarith) (subset_univ _) hnull E.diffusion_eq E.drift_eq reflectLower T

theorem exists_dualSourcePrefix (hlu : l < u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (y : Icc l u) (reflectLower : Bool) (T : ℝ≥0) :
    ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) E.dualDrift
      reflectLower (compactScalarOneWall reflectLower l u) ((F.dual y).mixedClock reflectLower T),
      S.path = (F.dual y).path ∧
      ∀ ω t, t ≤ (F.dual y).mixedClock reflectLower T ω → S.path t ω = (F.dual y).mixedPath reflectLower t ω :=
  (F.dual y).exists_mixed_source_prefix_congr_coefficients E.regular.dual (mem_univ _)
    (by linarith) hlu (by linarith) (subset_univ _) hnull E.diffusion_eq (fun _ _ => rfl) reflectLower T

end ScalarTwoRegularMixedSiegmundFamily
end InterlacingDiffusions.Stochastic
