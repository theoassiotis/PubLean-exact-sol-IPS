module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalContinuousCoupling
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem

/-! The unequal nonregular transformed law for the actual supplied rows. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}

set_option quotPrecheck false
set_option Elab.async false
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (x : interiorStrictChamber I (n+2)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate

open ContinuousPathHorizon
local notation "ValSpace" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

variable {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {Q : Measure Ω'} [IsProbabilityMeasure Q] [Q.IsComplete]
  {B : Fin (n+2) → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (B i) Q)
  {ℱ : Filtration ℝ≥0 m'}
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) Q)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h

set_option maxHeartbeats 2400000 in
/-- The actual supplied unequal transformed pair induces the source joint
and upper Markov laws. The input lower process is given by its actual
normalized initial marginal and elapsed dual Doob kernels. -/
theorem suppliedUnequalDoob_markov_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hH : ∀ x', 0 < H x' ∧ H x' < ∞)
    (U : SuppliedTransformedSystem Q B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Yset) (hYm : ∀ t, StronglyMeasurable (U.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty Q U.lower hYm M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s))
    (hLowerInit :
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
      Q.map (U.lower 0) = Measure.map liveYProjection (normalizedLink L hPair ∘ₘ Measure.dirac x)) :
    let z₀ := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    let Xobs (t : ℝ≥0) (ω : Ω') := observationIn x Prod.fst (U.observation t ω)
    let Jobs (t : ℝ≥0) (ω : Ω') := observationIn z₀ id (U.observation t ω)
    letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
    letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
      actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
    (∀ᵐ ω ∂Q, ∀ t, U.upper t ω ∈ interiorStrictChamber I (n+2) ∧
      (Xobs t ω).val = U.upper t ω ∧ (Jobs t ω).val = U.observation t ω) ∧
    Q.map (Xobs 0) = Measure.dirac x ∧
    Q.map (Jobs 0) = normalizedLink L hPair ∘ₘ Measure.dirac x ∧
    (∃ (MX : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
      (∀ s t, MX.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H) ∧
      HasNaturalMarkovProperty Q Xobs hX MX) ∧
    (∃ (MJ : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
      (∀ s t, MJ.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
      HasNaturalMarkovProperty Q Jobs hJ MJ) := by
  intro z₀ Xobs Jobs
  letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
  let P := Measure.pi (fun _ : Fin (n+2) ⊕ Fin (n+1) => P₀)
  let D : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → ((Fin (n+2) ⊕ Fin (n+1)) → Ω₀) → ℝ :=
    finiteBrownianCopy B₀
  have hB₀m (t : ℝ≥0) : Measurable (B₀ t) := ((hBa₀ t).mono (ℱ₀.le t)).measurable
  have hD (i) : IsBrownianReal (D i) P := finiteBrownianCopy_isBrownianReal P₀ B₀ hB₀ i
  have hDm (i) (t : ℝ≥0) : Measurable (D i t) := (hB₀m t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => D i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths P₀ B₀ hB₀m
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨C,ν,F,hν,hSDER,_,hiD,hGD,hRank,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,
    ⟨MJ,hJm,hJK,hJMarkov⟩,⟨MX,hXm,hXK,hXMarkov⟩,⟨MY,hYmν,hYK,hYMarkov⟩⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC F₀ G₀ R hNull hc hk P D hD hDm hDi
      x rate h hv hLower hUpper Lb Ly K hb hyb hρ hnoise hh hPosFin hEigen hH
  letI : IsProbabilityMeasure ν := hν
  let Xν (t : ℝ≥0) (f : C(ℝ≥0,ValSpace)) := observationIn x (fun z : ValSpace => z.1.1) (f t)
  let Yν (t : ℝ≥0) (f : C(ℝ≥0,ValSpace)) :=
    observationIn (liveYProjection z₀) (fun z : ValSpace => z.1.2) (f t)
  let Jν (t : ℝ≥0) (f : C(ℝ≥0,ValSpace)) := observationIn z₀ (fun z : ValSpace => z.1) (f t)
  have hXAtZero : ∀ᵐ f ∂ν, Xν 0 f = x := by
    apply ae_of_ae_map (f := Xν 0) (p := fun q => q = x) ((hXm 0).measurable.aemeasurable)
    rw [show ν.map (Xν 0) = Measure.dirac x from hXInit]
    exact ae_eq_dirac (fun q : Xset => q)
  have hXν₀ : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x.val i := by
    filter_upwards [hXAtZero,hXPhys] with f h0 hp i
    exact congrFun ((hp 0).symm.trans (congrArg Subtype.val h0)) i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t, StrictMono (f t).1.2 ∧
      (∀ k, (f t).1.2 k ∈ I) ∧ (∀ i, (f t).1.1 i ∈ I) ∧
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    filter_upwards [hRank,hXPhys,hYJPhys] with f hr hx hy t
    have hYI : ∀ k, (f t).1.2 k ∈ I := (hy t).1 ▸ (Yν t f).property.2
    have hXI : ∀ i, (f t).1.1 i ∈ I := hx t ▸ (Xν t f).property.2
    exact ⟨(hr t).2,hYI,hXI,InterlacingWallIndices.unequal_weak_incidence (hr t).1⟩
  have hYJEq : Yν 0 =ᵐ[ν] liveYProjection ∘ Jν 0 := by
    filter_upwards [hYJPhys] with f hf
    apply Subtype.ext
    exact (hf 0).1.trans (congrArg Prod.snd (hf 0).2).symm
  have hInitYν : ν.map (Yν 0) =
      Measure.map liveYProjection (normalizedLink L hPair ∘ₘ Measure.dirac x) := by
    rw [Measure.map_congr hYJEq, ← Measure.map_map measurable_liveYProjection (hJm 0).measurable]
    exact congrArg (Measure.map liveYProjection) hJInit
  let fallback := StrictUnequalInitialFibre.midpoint x
  have hFallback := fallback.weak_incidence
  obtain ⟨charts⟩ := SuppliedLiveLowerCharts.exists_charts E x.property.2
    (fallback.mem_interval R.ordConnected) fallback.strictMono hFallback.1 hFallback.2
  let Uaug := U.nullAugmented
  have hPairLaw := suppliedDoobPair_identDistrib_canonical hB
    (fun i => stronglyAdapted_nullAugmentedFiltration ℱ Q (B i) (hBa i))
    (fun i _ _ hst => nullAugmented_increment_indep (hindD := hind) i hst)
    (fun N _ => nullAugmentedFiltration_null_initial ℱ Q N) R charts Lb K hb hρ hnoise
    hSDER hXν₀ hGeoν hiD hGD U.upper (fun t ω => (U.lower t ω).val)
    Uaug.upper_adapted Uaug.lower_real_adapted U.upper_continuous U.lower_continuous U.upper_initial
    U.actual_geometry Uaug.upper_prefix U.drivers_independent U.lower_independent_of_drivers
    (Z := U.lower) (Z' := Yν) (hZ := hYm) (hZ' := hYmν)
    Subtype.val measurable_subtype_coe (.of_forall fun _ _ => rfl)
    (fun t => hYJPhys.mono fun _ hf => (hf t).1) (hLowerInit.trans hInitYν.symm)
    (fun s t hst => (hYK s t).trans (hLowerK s t hst).symm) hLowerMarkov hYMarkov
  let Uν (t : ℝ≥0) (f : C(ℝ≥0,ValSpace)) := (f t).1
  have hUν (t : ℝ≥0) : Measurable (Uν t) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hStrictν : ∀ᵐ f ∂ν, ∀ t, (f t).1.1 ∈ interiorStrictChamber I (n+2) :=
    hXPhys.mono fun f hf t => hf t ▸ (Xν t f).property
  have hOpenX := isOpen_interiorStrictChamber R.isOpen (n+2)
  have hStrict := ae_forall_mem_open_of_identDistrib
    (fun t => measurable_fst.comp (U.observation_measurable t))
    (fun t => measurable_fst.comp (hUν t)) U.upper_continuous
    (.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
    (hPairLaw.comp (u := fun q : ℝ≥0 → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) => fun t => (q t).1)
      (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))) hOpenX hStrictν
  have hMX := suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    (U := U.observation) (V := Uν) hPairLaw (observationIn x Prod.fst)
    (measurable_observationIn hOpenX.measurableSet x measurable_fst)
    U.observation_measurable hUν hXMarkov (Measure.dirac x) hXInit
  have hMJ := suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    (U := U.observation) (V := Uν) hPairLaw (observationIn z₀ id)
    (measurable_observationIn
      (interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
        R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed) z₀ measurable_id)
    U.observation_measurable hUν hJMarkov (normalizedLink L hPair ∘ₘ Measure.dirac x) hJInit
  refine ⟨?_,hMX.2,hMJ.2,⟨MX,_,hXK,hMX.1⟩,⟨MJ,_,hJK,hMJ.1⟩⟩
  filter_upwards [hStrict,U.actual_geometry] with ω hs hg t
  have hLive : U.observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
    rcases hg t with ⟨hy,hyi,hl,hu⟩
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ hl hu,hy,(hs t).2,hyi⟩
  exact ⟨hs t, observationIn_coe_of_mem x Prod.fst _ (hs t),
    observationIn_coe_of_mem z₀ id _ hLive⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
