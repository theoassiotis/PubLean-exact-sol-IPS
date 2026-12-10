import IntrinsicLampertiLawConsumer
import CanonicalBesselTheoremConsumer

/-! Absorption reduces killed BESQ law identification to a pre-lifetime
Brownian interior-family representation. The representation is explicit and
is not deduced here from the intrinsic absorbed dynamics. -/
open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS
attribute [local instance] Process.probabilityLaw

/-- Continuous paths agreeing before a positive lifetime have the same
absorbed continuation if one is zero after that lifetime and the other
retains zero once reached. -/
theorem continuous_absorbed_eq_of_eq_before_lifetime
    (X Y : ℝ≥0 → ℝ) (τ : WithTop ℝ≥0) (hτ : 0 < τ)
    (hX : Continuous X) (hY : Continuous Y)
    (hBefore : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → X t = Y t)
    (hAfter : ∀ t : ℝ≥0, τ ≤ (t : WithTop ℝ≥0) → Y t = 0)
    (hAbsorb : ∀ s t, s ≤ t → X s = 0 → X t = 0) : X = Y := by
  funext t
  by_cases ht : (t : WithTop ℝ≥0) < τ
  · exact hBefore t ht
  · have hle : τ ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hle)
    have hLpos : 0 < L := by rw [← hL] at hτ; exact_mod_cast hτ
    have hLt : L ≤ t := by rw [← hL] at hle; exact_mod_cast hle
    have he : EqOn X Y (Iio L) := fun s hs => hBefore s (by rw [← hL]; exact_mod_cast hs)
    have heL : X L = Y L := he.closure hX hY (by
      rw [closure_Iio' (show (Iio L).Nonempty from ⟨0,hLpos⟩)]
      exact (show L ≤ L from le_rfl))
    have hz : Y L = 0 := hAfter L hL.ge
    rw [hAbsorb L t hLt (heL.trans hz), hAfter t hle]

section Family
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Process Ω 1) {δ x : ℝ}
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P.law} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P.law}
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
    (S : ScalarInteriorFamily P.law B hB F hBa hind (bessel δ).a (bessel δ).b E)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[F 0] A)

include hNull

/-- The absorption property discharges all post-lifetime comparison
once the actual scalar prefix representation is available. -/
theorem absorbedBessel_path_eq_of_preLifetime
    (hAbsorb : ∀ᵐ ω ∂P.law, ∀ s t, s ≤ t → P.path s ω 0 = 0 → P.path t ω 0 = 0)
    (hBefore : ∀ᵐ ω ∂P.law, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      P.path t ω 0 = S.path t ω) :
    ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 = besselAbsorbedPosition S t ω := by
  filter_upwards [P.continuous, hAbsorb, hBefore,
    besselAbsorbedPosition_spec_ae S (fun A _ hA => hNull A hA)] with ω hc ha hb hs
  have he := continuous_absorbed_eq_of_eq_before_lifetime
    (fun t => P.path t ω 0) (fun t => besselAbsorbedPosition S t ω)
    (S.lifetime ω) (S.lifetime_pos ω) ((continuous_apply 0).comp hc) hs.1
    (fun t ht => (hb t ht).trans (hs.2.1 t ht).1.symm) hs.2.2 ha
  intro t
  exact congrFun he t

/-- A concrete pre-lifetime representation, together with absorption, gives
the desired positive marginal of the actual killed interior family. -/
theorem absorbedBessel_coordinateLaw_of_preLifetime
    (hAbsorb : ∀ᵐ ω ∂P.law, ∀ s t, s ≤ t → P.path s ω 0 = 0 → P.path t ω 0 = 0)
    (hBefore : ∀ᵐ ω ∂P.law, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      P.path t ω 0 = S.path t ω) (t : ℝ≥0) :
    (Measure.map (fun ω => P.path t ω 0) P.law).restrict (Ioi 0) =
      (S.killedLaw t).restrict (Ioi 0) := by
  rw [Measure.map_congr (by
    filter_upwards [absorbedBessel_path_eq_of_preLifetime P S hNull hAbsorb hBefore]
      with ω hω using hω t)]
  exact besselAbsorbedPosition_restrict_coordinateLaw S (fun A _ hA => hNull A hA) t
end Family

/-- Compact survival only needs interior membership along the fixed time
prefix; no all-time nonarrival assumption is imposed. -/
theorem scalarInteriorExhaustion_exit_cofinal_of_prefix
    {Ω : Type*} {I : Set ℝ} {x : ℝ} (D : ScalarInteriorExhaustion I x)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hXc : Continuous (X · ω))
    (t : ℝ≥0) (hXI : ∀ r ≤ t, X r ω ∈ I) :
    ∃ n, t < scalarInteriorExit X (D.lower n) (D.upper n) (scalarInteriorHorizon n) ω := by
  let S := (fun r => X r ω) '' Icc 0 t
  have hS : IsCompact S := isCompact_Icc.image hXc
  have hS₀ : S.Nonempty := ⟨X 0 ω, ⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
  obtain ⟨l,hl,hll⟩ := hS.exists_isLeast hS₀
  obtain ⟨u,hu,huu⟩ := hS.exists_isGreatest hS₀
  have hSI : S ⊆ I := fun z hz => by
    obtain ⟨r,hr,rfl⟩ := hz
    exact hXI r hr.2
  obtain ⟨i,hi⟩ := D.covers l (hSI hl)
  obtain ⟨j,hj⟩ := D.covers u (hSI hu)
  obtain ⟨k,hk⟩ := scalarInteriorHorizon_covers t
  let n := max (max i j) k
  have hi' : i ≤ n := (le_max_left i j).trans (le_max_left (max i j) k)
  have hj' : j ≤ n := (le_max_right i j).trans (le_max_left (max i j) k)
  have htn : t < scalarInteriorHorizon n :=
    hk.trans_le (scalarInteriorHorizon_monotone (le_max_right (max i j) k))
  refine ⟨n,(scalarInteriorExit_survives_iff X _ _ htn ω hXc).2 ?_⟩
  intro r hr
  have hR : X r ω ∈ S := ⟨r,⟨bot_le,hr⟩,rfl⟩
  exact ⟨(D.lower_antitone hi').trans_lt (hi.1.trans_le (hll hR)),
    ((huu hR).trans_lt hj.2).trans_le (D.upper_monotone hj')⟩

/-- Positivity at a fixed time is exactly the increasing compact-survival
exhaustion for a continuous nonnegative absorbed path. -/
theorem absorbed_positive_iff_compact_survival {Ω : Type*} {x : ℝ}
    (D : ScalarInteriorExhaustion positiveHalfLine.carrier x)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hXc : Continuous (X · ω))
    (hX0 : X 0 ω = x) (hNonneg : ∀ t, 0 ≤ X t ω)
    (hAbsorb : ∀ s t, s ≤ t → X s ω = 0 → X t ω = 0) (t : ℝ≥0) :
    0 < X t ω ↔ ∃ n,
      t < scalarInteriorExit X (D.lower n) (D.upper n) (scalarInteriorHorizon n) ω := by
  constructor
  · intro ht
    apply scalarInteriorExhaustion_exit_cofinal_of_prefix D X ω hXc t
    intro r hr
    apply positiveHalfLine_mem_iff.mpr
    by_contra! hn
    have hz := hAbsorb r t hr (le_antisymm hn (hNonneg r))
    exact ht.ne' hz
  · rintro ⟨n,hn⟩
    have hb := scalarInteriorExit_bounds X (D.lower n) (D.upper n) (scalarInteriorHorizon n)
      ω hXc (by unfold scalarInteriorHorizon; positivity)
      (by rw [hX0]; exact D.lower_initial n) (by rw [hX0]; exact D.upper_initial n) (t := t) hn.le
    exact positiveHalfLine_mem_iff.mp (D.inside n hb)

/-- Apply the compact-survival identity to the exact absorbed
receiving law. This uses only its continuity, start and absorption fields. -/
theorem killedBessel_positive_iff_compact_survival {δ x : ℝ}
    (q : KilledBesselTransitions δ) (hx : 0 < x)
    (D : ScalarInteriorExhaustion positiveHalfLine.carrier x) :
    ∀ᵐ ω ∂(q.law x).law, ∀ t : ℝ≥0, 0 < (q.law x).path t ω 0 ↔
      ∃ n, t < scalarInteriorExit (fun s ω => (q.law x).path s ω 0)
        (D.lower n) (D.upper n) (scalarInteriorHorizon n) ω := by
  filter_upwards [(q.law x).continuous, q.absorbedAtZero x hx] with ω hc ha
  intro t
  exact absorbed_positive_iff_compact_survival D (fun s ω => (q.law x).path s ω 0) ω ((continuous_apply 0).comp hc)
    ha.1 ha.2.1 ha.2.2 t

/-- Increasing compact killed-law comparisons identify the whole positive
marginal. This accepts a separate Brownian realization on each compact chart;
no global Brownian representation of the absorbed path is required. -/
theorem absorbedBessel_coordinateLaw_of_compact_comparisons
    {Ω Λ : Type*} [mΩ : MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
    (P : Process Ω 1) {ν : Measure Λ} [IsProbabilityMeasure ν]
    {B : ℝ≥0 → Λ → ℝ} {hB : IsBrownianReal B ν} {F : Filtration ℝ≥0 mΛ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) ν}
    {δ x : ℝ} {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
    (S : ScalarInteriorFamily ν B hB F hBa hind (bessel δ).a (bessel δ).b E)
    (t : ℝ≥0) (A : ℕ → Set Ω) (hMono : Monotone A)
    (hAlive : ∀ᵐ ω ∂P.law, 0 < P.path t ω 0 ↔ ∃ n, ω ∈ A n)
    (hCompact : ∀ n, Measure.map (fun ω => P.path t ω 0) (P.law.restrict (A n)) =
      (S.prefix_data n).killedLaw t) :
    (Measure.map (fun ω => P.path t ω 0) P.law).restrict (Ioi 0) = S.killedLaw t := by
  let X := fun ω => P.path t ω 0
  have hX : Measurable X := (measurable_pi_apply 0).comp
    (((P.adapted t).mono (P.filtration.le t)).measurable)
  ext U hU
  rw [Measure.restrict_map hX measurableSet_Ioi,Measure.map_apply hX hU,
    Measure.restrict_apply (hX hU),S.killedLaw_apply_eq_iSup t hU]
  have hs : (X ⁻¹' U) ∩ (X ⁻¹' Ioi 0) =ᵐ[P.law] ⋃ n, (X ⁻¹' U) ∩ A n := by
    filter_upwards [hAlive] with ω hω
    simp only [mem_inter_iff,mem_preimage,mem_Ioi,mem_iUnion]
    apply propext
    constructor
    · rintro ⟨hu,hp⟩
      obtain ⟨n,hn⟩ := hω.mp hp
      exact ⟨n,hu,hn⟩
    · rintro ⟨n,hu,hn⟩
      exact ⟨hu,hω.mpr ⟨n,hn⟩⟩
  have hm : Monotone (fun n => (X ⁻¹' U) ∩ A n) := fun n m hnm =>
    inter_subset_inter_right _ (hMono hnm)
  rw [measure_congr hs,hm.measure_iUnion]
  apply iSup_congr
  intro n
  have he := congrArg (fun m : Measure ℝ => m U) (hCompact n)
  change (Measure.map X (P.law.restrict (A n))) U = (S.prefix_data n).killedLaw t U at he
  rw [Measure.map_apply hX hU,Measure.restrict_apply (hX hU)] at he
  exact he

/-- A full Brownian extension agreeing with the stopped Lamperti residual
identifies the original compact killed marginal. The extension can be on a
different probability space, connected only by a measure-preserving projection. -/
theorem compactKilledLaw_eq_of_extendedLamperti
    {Ω Λ : Type*} [mΩ : MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ s, Measurable (X s))
    (hXc : ∀ᵐ ω ∂μ, Continuous (X · ω))
    (π : Λ → Ω) (hπ : MeasurePreserving π ν μ)
    {B : ℝ≥0 → Λ → ℝ} {hB : IsBrownianReal B ν} {F : Filtration ℝ≥0 mΛ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) ν}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hd : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {x c l u : ℝ} (hc : c ∈ I) (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I)
    {T : ℝ≥0} (hT : 0 < T)
    (S : ScalarStoppedPrefixSDE ν B hB F hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ η ∂ν, ∀ t, ‖S.noise t η‖ ≤ (C : ℝ))
    (hStart : ∀ᵐ ω ∂μ, X 0 ω = x)
    (hEquation : ∀ᵐ η ∂ν, ∀ s : ℝ≥0,
      s ≤ scalarInteriorExit (fun r η => X r (π η)) l u T η →
      scalarLampertiPrimitive a c (X s (π η))-scalarLampertiPrimitive a c x =
        B s η-B 0 η + ∫ r in Ioc (0 : ℝ) (s : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (X r.toNNReal (π η)))
    (t : ℝ≥0) (ht : t < T) :
    Measure.map (fun ω => X t ω)
      (μ.restrict {ω | t < scalarInteriorExit (fun r ω => X r ω) l u T ω}) =
        S.killedLaw t := by
  let Y := fun r η => X r (π η)
  have hYm (s : ℝ≥0) : Measurable (Y s) := (hXm s).comp hπ.measurable
  have hYc := hπ.quasiMeasurePreserving.ae hXc
  have hY : ∀ᵐ η ∂ν, Continuous (Y · η) ∧ Y 0 η = x := by
    filter_upwards [hYc,hπ.quasiMeasurePreserving.ae hStart] with η hc hs
    exact ⟨hc,hs⟩
  have hPathm : Measurable (fun ω s => X s ω) := Measurable.of_eval hXm
  have hPathLaw : μ.map (fun ω s => X s ω) = ν.map (fun η s => Y s η) := by
    rw [← hπ.map_eq,Measure.map_map hPathm hπ.measurable]
    rfl
  have hLift := compact_killedLaw_eq_of_pathLaw X Y hXm hYm hXc hYc hPathLaw
    id measurable_id l u T t ht
  change Measure.map (X t) (μ.restrict _) = _
  change Measure.map (X t) (μ.restrict _) = Measure.map (Y t) (ν.restrict _) at hLift
  rw [hLift]
  have hPrefix := scalarStoppedPrefix_eq_of_lamperti_additive_before_exit R hb hd hc hlx hxu
    hseg hT S C hC hY hEquation
  change Measure.map (Y t) (ν.restrict _) = Measure.map (S.path t) (ν.restrict _)
  have hs : {η | t < scalarInteriorExit Y l u T η} =ᵐ[ν]
      {η | t < scalarInteriorExit S.path l u T η} := hPrefix.mono fun η hη => by
        change (t < scalarInteriorExit Y l u T η) = (t < scalarInteriorExit S.path l u T η)
        rw [hη.1]
  rw [Measure.restrict_congr_set hs]
  apply Measure.map_congr
  have hSurv : MeasurableSet {η | t < scalarInteriorExit S.path l u T η} :=
    (F.le t) _ (by
      have h := (S.exit_isStoppingTime t).compl
      simpa only [WithTop.coe_le_coe,compl_ofPred,not_le] using h)
  filter_upwards [ae_restrict_of_ae hPrefix,ae_restrict_mem hSurv] with η hη htη
  exact hη.2 t htη.le

#print axioms continuous_absorbed_eq_of_eq_before_lifetime
#print axioms absorbedBessel_path_eq_of_preLifetime
#print axioms absorbedBessel_coordinateLaw_of_preLifetime
#print axioms scalarInteriorExhaustion_exit_cofinal_of_prefix
#print axioms absorbed_positive_iff_compact_survival
#print axioms killedBessel_positive_iff_compact_survival
#print axioms absorbedBessel_coordinateLaw_of_compact_comparisons
#print axioms compactKilledLaw_eq_of_extendedLamperti
end ExactSolIPS
