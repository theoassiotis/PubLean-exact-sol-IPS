module

public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularScaleModel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftRandomInitial

/-! Compact random-start scalar stages for the bottom row of (32), under
the original interior regularity condition. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

namespace RandomInitialScalarSolution

/-- The canonical zero-drift equation on any finite prefix of the
all-time scalar solution. -/
def toUnreflectedPrefix {σ : ℝ → ℝ} {hσc : Continuous σ} {ξ : Ω → ℝ}
    (Z : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ) (r : Ω → ℝ≥0) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ (fun _ => 0) r where
  path := Z.path
  noise := fun t ω => σ (Z.path t ω)
  drift := fun _ _ => 0
  adapted := Z.adapted
  continuous_path := Eventually.of_forall Z.continuous_path
  noise_adapted := fun t => hσc.comp_stronglyMeasurable (Z.adapted t)
  noise_continuous := Eventually.of_forall fun ω => hσc.comp (Z.continuous_path ω)
  drift_adapted := fun _ => stronglyMeasurable_const
  drift_continuous := Eventually.of_forall fun _ => continuous_const
  drift_integrable := Eventually.of_forall fun _ _ _ => intervalIntegrable_const
  noise_prefix := Eventually.of_forall fun _ _ _ => rfl
  drift_prefix := Eventually.of_forall fun _ _ _ => rfl
  integral_equation := by
    filter_upwards [Z.equation] with ω he t _
    rw [Z.initial ω, he t]
    simp

end RandomInitialScalarSolution

/-- Transport an actual random-start scale solution back to the original
coefficients and the literal closed physical chart exit. -/
theorem regularScaleModel_randomInitial_toPrefix
    (R : ScalarDiffusionRegularOn a b I) {A C c : ℝ}
    (M : RegularScaleModel a b I A C c) (hc : c ∈ I)
    {l u : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hI : Icc A C ⊆ I)
    {T : ℝ≥0} (hT : 0 < T) {ξ : Ω → ℝ} (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    (Z : RandomInitialScalarSolution P B hB ℱ hBa hind M.noise M.lip.continuous
      (scalarScalePrimitive a b c 1 ∘ ξ)) :
    ∃ S : RandomInitialInteriorPrefix P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b l u ξ T,
      S.path = (fun t ω => M.inverse (Z.path t ω)) ∧
      (∀ ω, scalarInteriorExit Z.path (scalarScalePrimitive a b c 1 l)
        (scalarScalePrimitive a b c 1 u) T ω = scalarInteriorExit S.path l u T ω) := by
  have hAC := hAl.trans (hlu.trans huC)
  have hA : A ∈ I := hI ⟨le_rfl,hAC.le⟩
  have hC : C ∈ I := hI ⟨hAC.le,le_rfl⟩
  have hl : l ∈ I := hI ⟨hAl.le,(hlu.trans huC).le⟩
  have hu : u ∈ I := hI ⟨(hAl.trans hlu).le,huC.le⟩
  have h1 : (0 : ℝ) < 1 := by norm_num
  let s := scalarScalePrimitive a b c 1
  have hm := R.scalePrimitive_strictMonoOn hc h1
  have himage : Icc (s A) (s C) ⊆ s '' I := by
    rw [← R.scalePrimitive_image_segment hc h1 hAC.le hI]
    exact image_mono hI
  let X := fun t ω => M.inverse (Z.path t ω)
  let τ := scalarInteriorExit Z.path (s l) (s u) T
  have hξI (ω : Ω) : ξ ω ∈ I :=
    hI ⟨hAl.le.trans (hξ ω).1.le, (hξ ω).2.le.trans huC.le⟩
  have hzinner (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) : Z.path t ω ∈ Icc (s l) (s u) := by
    apply scalarInteriorExit_bounds Z.path (s l) (s u) T ω (Z.continuous_path ω) hT
      (by rw [Z.initial]; exact hm hl (hξI ω) (hξ ω).1)
      (by rw [Z.initial]; exact hm (hξI ω) hu (hξ ω).2) ht
  have hzouter (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) : Z.path t ω ∈ Icc (s A) (s C) :=
    Icc_subset_Icc (hm hA hl hAl).le (hm hu hC huC).le (hzinner ω t ht)
  have hclock : ∀ ω, τ ω = scalarInteriorExit X l u T ω := by
    apply R.inverseScale_exit_eq Z.path Z.continuous_path hc h1 hl hu
      M.inverse M.smooth.continuous T
    intro ω t ht
    exact ⟨himage (hzouter ω t ht),(M.inverse_eq _ (hzouter ω t ht)).self_of_nhds⟩
  have hinit (ω : Ω) : X 0 ω = ξ ω := by
    change M.inverse (Z.path 0 ω) = ξ ω
    rw [(M.inverse_eq _ (hzouter ω 0 bot_le)).self_of_nhds, Z.initial]
    exact R.scaleInverse_scale hc h1 (hξI ω)
  let U := Z.toUnreflectedPrefix τ
  obtain ⟨Q,hQ⟩ := scalar_unreflected_prefix_C2_transform hB ℱ hBa hind U M.inverse M.smooth
    (fun z => Real.sqrt (2 * a z)) b (Eventually.of_forall fun ω t ht => by
      change deriv M.inverse (Z.path t ω) * M.noise (Z.path t ω) =
        Real.sqrt (2 * a (M.inverse (Z.path t ω)))
      have hz := hzouter ω t ht
      have hzim := himage hz
      have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
      have he := M.inverse_eq _ hz
      rw [he.deriv_eq, M.noise_eq _ hz, he.self_of_nhds]
      have h := R.inverseScale_noise hc h1 hix
      rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
      exact h) (Eventually.of_forall fun ω t ht => by
      change deriv M.inverse (Z.path t ω) * 0 +
        (1 / 2 : ℝ) * (iteratedDeriv 2 M.inverse (Z.path t ω) * M.noise (Z.path t ω)^2) =
          b (M.inverse (Z.path t ω))
      have hz := hzouter ω t ht
      have hzim := himage hz
      have hix := ScalarDiffusionRegularOn.scaleInverse_mem hzim
      have he := M.inverse_eq _ hz
      have htwo (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
        rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      rw [htwo,he.deriv.deriv_eq,M.noise_eq _ hz,he.self_of_nhds,
        mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ hix).le)]
      have h := R.inverseScale_drift hc h1 hix
      rw [ScalarDiffusionRegularOn.scale_scaleInverse hzim] at h
      convert h using 1
      ring)
  let Q' := Q.scalarRestrict (scalarInteriorExit X l u T)
    (Eventually.of_forall fun ω => (hclock ω).symm.le)
  exact ⟨⟨X,Q',hQ,fun ω => M.smooth.continuous.comp (Z.continuous_path ω),hinit⟩,rfl,hclock⟩

/-- Existence under (R) alone on a supplied Brownian basis with an
initially measurable start in the compact chart. -/
theorem exists_randomInitialInteriorPrefix_of_regular
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A l u C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hI : Icc A C ⊆ I)
    (hc : c ∈ I) {T : ℝ≥0} (hT : 0 < T) (ξ : Ω → ℝ)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Ioo l u) :
    Nonempty (RandomInitialInteriorPrefix P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b l u ξ T) := by
  let s := scalarScalePrimitive a b c 1
  have hξ' (ω : Ω) : ξ ω ∈ Icc A C :=
    ⟨hAl.le.trans (hξ ω).1.le, (hξ ω).2.le.trans huC.le⟩
  have hAC := hAl.trans (hlu.trans huC)
  obtain ⟨M⟩ := exists_regular_scale_model R A C c hAC hI hc
  have hs : ContinuousOn s (Icc A C) :=
    (R.scalePrimitive_contDiffOn hc 1).continuousOn.mono hI
  have hm : StronglyMeasurable[ℱ 0] (s ∘ ξ) := by
    let : MeasurableSpace Ω := ℱ 0
    exact ((continuousOn_iff_continuous_domRestrict.mp hs).measurable.comp
      (hξa.measurable.subtype_mk (h := hξ'))).stronglyMeasurable
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  have hM : MemLp (s ∘ ξ) 2 P :=
    MemLp.of_bound (hm.mono (ℱ.le 0)).aestronglyMeasurable D
      (Eventually.of_forall fun ω => hD _ (hξ' ω))
  obtain ⟨Z⟩ := exists_randomInitialScalarSolution_bounded (hB := hB) (hBa := hBa)
    (hind := hind) hnull M.L M.D M.lip M.bound (s ∘ ξ) hm hM
  obtain ⟨S,_,_⟩ := regularScaleModel_randomInitial_toPrefix R M hc hAl hlu huC hI hT hξ Z
  exact ⟨S⟩

/-- Nested original-coefficient stages with a common random start. -/
theorem exists_randomInitialInteriorFamily_of_regular
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c : ℝ} (E : ScalarInteriorExhaustion I c) (ξ : Ω → ℝ)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Ioo (E.lower 0) (E.upper 0)) :
    Nonempty (RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ) := by
  have hin (n : ℕ) (ω : Ω) : ξ ω ∈ Ioo (E.lower n) (E.upper n) :=
    ⟨(E.lower_antitone (Nat.zero_le n)).trans_lt (hξ ω).1,
      (hξ ω).2.trans_le (E.upper_monotone (Nat.zero_le n))⟩
  have hc : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hlt (n : ℕ) := (E.lower_initial n).trans (E.upper_initial n)
  have hex (n : ℕ) : Nonempty (RandomInitialInteriorPrefix P B hB ℱ hBa hind
      (fun y => Real.sqrt (2 * a y)) b (E.lower n) (E.upper n) ξ (scalarInteriorHorizon n)) := by
    obtain ⟨A,C,hA,hC,hI⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_randomInitialInteriorPrefix_of_regular R hnull hA (hlt n) hC hI hc
      (scalarInteriorHorizon_pos n) ξ hξa (hin n)
  let S := fun n => (hex n).some
  refine ⟨⟨hξ,S,?_⟩⟩
  intro n m hnm
  exact (S n).nested_consistent_of_regular R (E.lower_antitone hnm) (hlt n) (E.upper_monotone hnm)
    (hin n) (E.inside m) (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m)
    (scalarInteriorHorizon_monotone hnm) (S m)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
