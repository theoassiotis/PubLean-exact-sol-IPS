module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedDoobReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalConstructedCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw

/-! Theorem 2.19 for a supplied already-transformed two-wall unequal system
with its original reflecting contacts and independent Brownian drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Pair" => (XA × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η rate t) (H h))
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "Z0" => twoRegularDoobPositionFallback
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

include Dₗ Dᵤ in
/-- The supplied continuous upper SDER has the actual Doob semigroup when
the supplied lower diffusion has its prescribed Doob law and is independent
of the original upper Brownian drivers. The upper initial law is a point
mass, and the lower posterior is the actual normalized link. -/
theorem suppliedTwoRegularUnequalDoob_markov
    (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x.val)
    (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (S.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty P S.lower hY M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (η rate (t-s)) h)
    (hLowerInit : P.map (S.lower 0) = (Λ h x).map (liveYProjection : Live → Y)) :
    HasSuppliedTwoRegularUnequalDoobLaw F₀ hlu hNull₀ Lb hb R G hc
      x rate h S := by
  let ι := Fin (n+2)
  let κ := Fin (n+1)
  let J := ι ⊕ κ
  let Pnew := constructedBrownianDriverMeasure J
  let Bnew := constructedBrownianDriver J
  let _ : IsProbabilityMeasure Pnew := constructedBrownianDriverMeasure_probability J
  have hBnew := (constructedBrownianDrivers_contract J).1
  have hBnewm := constructedCouplingDriver_measurable J
  have hBnewi := constructedBrownianDrivers_iIndepFun_paths J
  obtain ⟨ν,hν,hSDER,_,hDν,hIndν,hLiveν,_,hXInit,hYInit,⟨MJ,hMK,hFDD⟩,
    ⟨MY,hYν,hKY,hYMarkov⟩,_,_⟩ :=
    TwoRegularJointRandomStage.actualTwoRegularUnequalContinuousCoupling F₀ hlu hNull₀ Lb hb R
      Dₗ Dᵤ G hc Pnew Bnew hBnew hBnewm hBnewi x rate h hρ hNoise Ly hyb hh hPosFin hEigen hH
  let _ : IsProbabilityMeasure ν := hν
  let CPath := C(ℝ≥0,V)
  let z₀ : Live := Z0 x
  let Yν (t : ℝ≥0) (f : CPath) : Y := liveYProjection (observationIn z₀ (fun z : V => z.1) (f t))
  let Xν (t : ℝ≥0) (f : CPath) : XA := (f t).1.1
  have hXν₀ : ∀ᵐ f ∂ν, ∀ i, Xν 0 f i = x.val i := by
    have hm : Measurable (Xν 0) :=
      measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
    have he : ∀ᵐ f ∂ν, Xν 0 f = x.val := by
      apply ae_of_ae_map (f := Xν 0) (p := fun z => z = x.val) hm.aemeasurable
      rw [show ν.map (Xν 0) = Measure.dirac x.val from hXInit]
      exact ae_eq_dirac (fun z : XA => z)
    exact he.mono fun _ hω i => congrFun hω i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ Ioo l u) ∧
      (∀ i, (f t).1.1 i ∈ Icc l u) ∧
      (∀ i k, InterlacingWallIndices.lower w i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, InterlacingWallIndices.upper w i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    filter_upwards [hLiveν] with f hf t
    have hLive := (hf t).1
    exact ⟨hLive.2.1,hLive.2.2.2,hLive.2.2.1,
      InterlacingWallIndices.unequal_weak_incidence hLive.1⟩
  have hBm (i : ι) (t : ℝ≥0) : Measurable (B i t) := (((hBa i) t).mono (ℱ.le t)).measurable
  have hInput : IdentDistrib
      (fun ω => ((fun t => (S.lower t ω).val),fun i t => B i t ω))
      (fun f : CPath => ((fun t => (f t).1.2),fun i t => canonicalReflectedDriver i (f t))) P ν :=
    suppliedDoobInput_identDistrib_canonicalDriver
      (hY := hY) (hY' := hYν)
      Subtype.val measurable_subtype_coe (fun t ω => (S.lower t ω).val)
      (Eventually.of_forall fun _ _ => rfl) S.lower_continuous
      (fun t => hLiveν.mono fun _ hω => (hω t).2.2)
      (hLowerInit.trans hYInit.symm) (fun s t hst => (hKY s t).trans (hLowerK s t hst).symm)
      hLowerMarkov hYMarkov (fun i => (hB i).toIsPreBrownianReal) hBm S.drivers_independent
      S.lower_independent_of_drivers (fun i => (hSDER.driver_isBrownian i).toIsPreBrownianReal) hDν hIndν
  let Ξ := NullMeasurableSpace CPath ν
  let Pν := ν.completion
  let _ : IsProbabilityMeasure Pν := completion_probability ν
  let ℱν : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ξ) :=
    completedPrefixFiltration (canonicalFiltration (E := V)) ν
  let raw : Ξ → CPath := fun f => f
  let Bν (i : ι) (t : ℝ≥0) (f : Ξ) := canonicalReflectedDriver i (raw f t)
  let Y' (t : ℝ≥0) (f : Ξ) := (raw f t).1.2
  let X' (t : ℝ≥0) (f : Ξ) := (raw f t).1.1
  have hBraw (i : ι) : StronglyAdapted (canonicalFiltration (E := V))
      (fun t f => canonicalReflectedDriver i (f t)) :=
    canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
  have hBνa (i : ι) : StronglyAdapted ℱν (Bν i) :=
    completedPrefixFiltration_adapted (hBraw i)
  have hBν (i : ι) : IsBrownianReal (Bν i) Pν :=
    completedPrefixDriver_isBrownian (hSDER.driver_isBrownian i) (hBraw i)
  have hindν (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun f => Bν i t f - Bν i s f) inferInstance) (ℱν s) Pν :=
    completedPrefixDriver_increment_indep (hSDER.driver_increment_indep i) s t hst
  have hNullν (N : Set Ξ) (_ : MeasurableSet N) (hN : Pν N = 0) : MeasurableSet[ℱν 0] N :=
    completedPrefixFiltration_null_initial (ℱ := canonicalFiltration (E := V)) (P := ν) N hN
  let up : C(V,ι → ℝ) := ⟨fun e => e.1.1,continuous_fst.comp continuous_fst⟩
  have hXa : StronglyAdapted ℱν X' := fun t => by
    let : MeasurableSpace Ξ := ℱν t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := ν)
      (canonicalFiltration_adapted (canonicalUpperPosition (κ := κ) i))) t).measurable
  have hYa : StronglyAdapted ℱν Y' := fun t => by
    let : MeasurableSpace Ξ := ℱν t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := ν)
      (canonicalFiltration_adapted (canonicalLowerCoordinate (ι := ι) i))) t).measurable
  have hXc : ∀ᵐ f ∂Pν, Continuous (fun t => X' t f) :=
    Eventually.of_forall fun f => up.continuous.comp (raw f).continuous
  have hYc : ∀ᵐ f ∂Pν, Continuous (fun t => Y' t f) :=
    Eventually.of_forall fun f => canonicalReflectedLowerRow.continuous.comp (raw f).continuous
  have hbC : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hv => (E.drift_eq hv).symm)
  have hUpperν (T : ℝ≥0) : Nonempty
      (SuppliedTwoRegularRankedReflectedPrefix Pν Bν hBν ℱν hBνa hindν
        (fun r => Real.sqrt (2*a r)) b w l u X' Y' (fun _ => T)) :=
    ⟨(hSDER.toTwoRegularRankedPrefix measurableSet_Icc hbC (fun _ => T)
      (hGeoν.mono fun _ hω t _ => (hω t).2.2.2)).complete⟩
  let Wread (ω : Ω) (j : ι × ℝ≥0) : ℝ := B j.1 j.2 ω
  let Wread' (f : Ξ) (j : ι × ℝ≥0) : ℝ := Bν j.1 j.2 f
  let unpack (p : (ℝ≥0 → κ → ℝ) × (ι → ℝ≥0 → ℝ)) :=
    ((fun j : ι × ℝ≥0 => p.2 j.1 j.2),p.1)
  have hu : Measurable unpack := (Measurable.of_eval fun j : ι × ℝ≥0 =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_snd)).prodMk measurable_fst
  have hRead : Measurable (fun f : CPath =>
      ((fun p : ι × ℝ≥0 => canonicalReflectedDriver p.1 (f p.2)),fun t => (f t).1.2)) :=
    (Measurable.of_eval fun j : ι × ℝ≥0 => (canonicalReflectedDriver (κ := κ) j.1).continuous.measurable.comp
      (ContinuousMap.measurable_eval j.2)).prodMk (Measurable.of_eval fun t =>
        canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t))
  have hInput' : IdentDistrib (fun ω => (Wread ω,fun t => (S.lower t ω).val))
      (fun f => (Wread' f,fun t => Y' t f)) P Pν :=
    (hInput.comp hu).trans (identDistrib_completeObservable ν hRead).symm
  let Ωc := NullMeasurableSpace Ω P
  let Pc := P.completion
  let _ : IsProbabilityMeasure Pc := completion_probability P
  let ℱc : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ωc) := completedPrefixFiltration ℱ P
  let Bc (i : ι) (t : ℝ≥0) (ω : Ωc) := B i t ω
  let Xc (t : ℝ≥0) (ω : Ωc) := S.upper t ω
  let Yc (t : ℝ≥0) (ω : Ωc) := (S.lower t ω).val
  have hBca (i : ι) : StronglyAdapted ℱc (Bc i) := completedPrefixFiltration_adapted (hBa i)
  have hBc (i : ι) : IsBrownianReal (Bc i) Pc := completedPrefixDriver_isBrownian (hB i) (hBa i)
  have hindc (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => Bc i t ω - Bc i s ω) inferInstance) (ℱc s) Pc :=
    completedPrefixDriver_increment_indep (hind i) s t hst
  have hXca : StronglyAdapted ℱc Xc := fun t => by
    let : MeasurableSpace Ωc := ℱc t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := P) (fun s =>
      (continuous_apply i).comp_stronglyMeasurable (S.upper_adapted s))) t).measurable
  have hYca : StronglyAdapted ℱc Yc := fun t => by
    let : MeasurableSpace Ωc := ℱc t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := P) (fun s =>
      (continuous_apply i).comp_stronglyMeasurable (S.lower_real_adapted s))) t).measurable
  have hUpperc (T : ℝ≥0) : Nonempty
      (SuppliedTwoRegularRankedReflectedPrefix Pc Bc hBc ℱc hBca hindc
        (fun r => Real.sqrt (2*a r)) b w l u Xc Yc (fun _ => T)) :=
    (S.upper_prefix T).map fun U => U.complete
  have hInputc : IdentDistrib
      (fun (ω : Ωc) => ((fun j : ι × ℝ≥0 => Bc j.1 j.2 ω),fun t => Yc t ω))
      (fun f : Ξ => (Wread' f,fun t => Y' t f)) Pc Pν := by
    have hm : Measurable (fun ω : Ω => (Wread ω,fun t => (S.lower t ω).val)) :=
      (Measurable.of_eval fun j : ι × ℝ≥0 => hBm j.1 j.2).prodMk
        (Measurable.of_eval fun t => ((S.lower_real_adapted t).mono (ℱ.le t)).measurable)
    exact (identDistrib_completeObservable P hm).trans hInput'
  let fallback := StrictUnequalInitialFibre.midpoint x
  have hID := (completion_toRaw_measurePreserving ν).quasiMeasurePreserving
  have hOriginal := (completion_toRaw_measurePreserving P).quasiMeasurePreserving
  have hPair := suppliedTwoRegular_pair_joint_identDistrib_of_ae_continuous w R hlu Dₗ Dᵤ Lb hb
    x.val fallback.val (fun i => Ioo_subset_Icc_self (x.property.2 i))
    (fallback.mem_interval R.ordConnected) fallback.strictMono
    fallback.weak_incidence.1 fallback.weak_incidence.2
    hBc hBca hindc hBν hBνa hindν
    (fun N _ => completedPrefixFiltration_null_initial (ℱ := ℱ) (P := P) N) hNullν
    (fun i t => (i,t)) (fun ω j => Bc j.1 j.2 ω) Wread' (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    Yc Y' hYca hYa (hOriginal.ae S.lower_continuous) hYc hInputc
    Xc X' hXca hXa (hOriginal.ae S.upper_continuous) hXc
    (hOriginal.ae S.upper_initial) (hID.ae hXν₀)
    (hOriginal.ae S.actual_geometry) (hID.ae hGeoν) hUpperc hUpperν
  have hPath : Measurable (fun (f : CPath) t => (f t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)
  exact hasSuppliedTwoRegularUnequalDoobLaw_of_identDistrib F₀ hlu hNull₀ Lb hb R G hc
    x rate h hh hPosFin hEigen hH S ν MJ hMK hFDD
    ((identDistrib_completeObservable P (Measurable.of_eval S.observation_measurable)).symm.trans
      ((hPair.comp measurable_snd).trans (identDistrib_completeObservable ν hPath)))

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
