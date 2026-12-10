module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedHorizonCarrier
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowContacts
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits

/-! Original reflected equations on finite windows with both true
moving walls and designated physical reflection. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- The extended coefficients take their original limiting values at
the regular endpoint and are continuous on the half-closed interval. -/
theorem ScalarRegularEndpointLimits.continuousOn_insertWall
    {a b : ℝ → ℝ} {I : Set ℝ} {e : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e) :
    ContinuousOn a (insert e I) ∧ ContinuousOn b (insert e I) := by
  have extend {f : ℝ → ℝ} (hf : ContinuousOn f I) (hw : ContinuousWithinAt f I e) :
      ContinuousOn f (insert e I) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | h
    · exact continuousWithinAt_insert_self.mpr hw
    · exact (hf.continuousAt (R.isOpen.mem_nhds h)).continuousWithinAt
  exact ⟨extend R.diffusion.continuousOn D.diffusion_limit,extend R.drift D.drift_limit⟩

namespace Stochastic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]


section Gaps
variable [LT κ]

/-- The lower contact is the adjacent Y wall, or the physical lower
reflector on an exterior lower side. The absent side has no contact. -/
def oneWallLowerContactGap (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) (i : ι) : C(((ι → ℝ) × (κ → ℝ)),ℝ) :=
  match w.lower i with
  | some k => ⟨fun z => z.1 i - z.2 k,
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply k).comp continuous_snd)⟩
  | none => if isLower then
      ⟨fun z => z.1 i - wall,((continuous_apply i).comp continuous_fst).sub continuous_const⟩
      else ContinuousMap.const _ 1

/-- The upper contact is the adjacent Y wall, or the physical upper
reflector on an exterior upper side. The absent side has no contact. -/
def oneWallUpperContactGap (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) (i : ι) : C(((ι → ℝ) × (κ → ℝ)),ℝ) :=
  match w.upper i with
  | some k => ⟨fun z => z.2 k - z.1 i,
      ((continuous_apply k).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)⟩
  | none => if isLower then ContinuousMap.const _ 1
      else ⟨fun z => wall - z.1 i,continuous_const.sub ((continuous_apply i).comp continuous_fst)⟩

omit [Fintype ι] [Fintype κ] in
theorem oneWallLowerContactGap_zero_iff (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) (i : ι) (z : ((ι → ℝ) × (κ → ℝ))) :
    oneWallLowerContactGap w isLower wall i z = 0 ↔
      (∃ k, w.lower i = some k ∧ z.1 i = z.2 k) ∨
        (isLower = true ∧ w.lower i = none ∧ z.1 i = wall) := by
  cases h : w.lower i <;> cases isLower <;>
    simp [oneWallLowerContactGap,h,sub_eq_zero]

omit [Fintype ι] [Fintype κ] in
theorem oneWallUpperContactGap_zero_iff (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) (i : ι) (z : ((ι → ℝ) × (κ → ℝ))) :
    oneWallUpperContactGap w isLower wall i z = 0 ↔
      (∃ k, w.upper i = some k ∧ z.1 i = z.2 k) ∨
        (isLower = false ∧ w.upper i = none ∧ z.1 i = wall) := by
  cases h : w.upper i <;> cases isLower <;>
    simp [oneWallUpperContactGap,h,sub_eq_zero] <;> exact eq_comm

end Gaps

/-- A finite horizon of the actual reflected equations and individual
regulators. Each regulator's physical contact is a zero set of the
specified continuous gap in the observed pair. -/
structure ReflectedContactHorizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Q : Measure Ω) [IsProbabilityMeasure Q] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) Q) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) Q)
    (a b : ℝ → ℝ) (lowerGap upperGap : ι → C(((ι → ℝ) × (κ → ℝ)),ℝ))
    (Z : ℝ≥0 → Ω → ((ι → ℝ) × (κ → ℝ))) (T : ℝ≥0) where
  lowerPush : ℝ≥0 → Ω → ι → ℝ
  upperPush : ℝ≥0 → Ω → ι → ℝ
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  cutoff : ℕ → Ω → ℝ≥0
  lo : ℕ → ι → Ω → C(ℝ≥0, ℝ)
  hi : ℕ → ι → Ω → C(ℝ≥0, ℝ)
  equation : ∀ j i, ReflectedPrefixEquation Q (B i) (hB i) ℱ (hBa i) (hind i)
    (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (cutoff j)
  covers : ∀ᵐ ω ∂Q, ∃ j, (∀ t ≤ T, t ≤ cutoff j ω) ∧ ∀ t ≤ T, ∀ i,
    (equation j i).path t ω = (Z t ω).1 i ∧
      (equation j i).lowerPush ω t = lowerPush t ω i ∧
      (equation j i).upperPush ω t = upperPush t ω i
  contact : ∀ i, ∀ᵐ ω ∂Q, ∀ j,
    (∀ᵐ t ∂((equation j i).lowerPush ω).measure.restrict (Iic (cutoff j ω)),
      lowerGap i (Z t ω) = 0) ∧
    (∀ᵐ t ∂((equation j i).upperPush ω).measure.restrict (Iic (cutoff j ω)),
      upperGap i (Z t ω) = 0)
  physical_equation : ∀ i, ∀ᵐ ω ∂Q, ∀ j t, t ≤ cutoff j ω →
    (equation j i).noise t ω = Real.sqrt (2*a ((Z t ω).1 i)) ∧
    (Z t ω).1 i - (Z 0 ω).1 i - (∫ r in Ioc (0 : ℝ) (t : ℝ), b ((Z r.toNNReal ω).1 i)) -
      (lowerPush t ω i - upperPush t ω i) =
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (equation j i).noise
          (equation j i).noise_adapted (equation j i).noise_continuous t ω

namespace ReflectedContactHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {lowerGap upperGap : ι → C(((ι → ℝ) × (κ → ℝ)),ℝ)}
  {Z : ℝ≥0 → Ω → ((ι → ℝ) × (κ → ℝ))} {T : ℝ≥0}
  (H : ReflectedContactHorizon P hB ℱ hBa hind a b lowerGap upperGap Z T)

/-- Both stored pushes have the literal Stieltjes support on the
covering chart, hence are constant on intervals away from their gap. -/
theorem ae_regulator_geometry (i : ι) :
    ∀ᵐ ω ∂P,
      H.lowerPush 0 ω i = 0 ∧ H.upperPush 0 ω i = 0 ∧
      MonotoneOn (fun t => H.lowerPush t ω i) (Iic T) ∧
      MonotoneOn (fun t => H.upperPush t ω i) (Iic T) ∧
      (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Icc s t, lowerGap i (Z r ω) ≠ 0) →
        H.lowerPush s ω i = H.lowerPush t ω i) ∧
      (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Icc s t, upperGap i (Z r ω) ≠ 0) →
        H.upperPush s ω i = H.upperPush t ω i) := by
  filter_upwards [H.covers,H.contact i,
    ae_all_iff.mpr fun j => (H.equation j i).lower_zero,
    ae_all_iff.mpr fun j => (H.equation j i).upper_zero] with ω hCover hContact hL₀ hU₀
  obtain ⟨j,hj,hPath⟩ := hCover
  let l := (H.equation j i).lowerPush ω
  let u := (H.equation j i).upperPush ω
  have hl (t : ℝ≥0) (ht : t ≤ T) : l t = H.lowerPush t ω i := (hPath t ht i).2.1
  have hu (t : ℝ≥0) (ht : t ≤ T) : u t = H.upperPush t ω i := (hPath t ht i).2.2
  refine ⟨(hl 0 bot_le).symm.trans (hL₀ j),(hu 0 bot_le).symm.trans (hU₀ j),?_,?_,?_ ,?_⟩
  · intro s hs t ht hst
    exact (hl s hs).symm.le.trans ((l.mono hst).trans (hl t ht).le)
  · intro s hs t ht hst
    exact (hu s hs).symm.le.trans ((u.mono hst).trans (hu t ht).le)
  · intro s t hst ht hNo
    exact (hl s (hst.trans ht)).symm.trans
      ((stieltjes_eq_on_interval_of_ae_contact l (hContact j).1 hst (hj t ht) hNo).trans (hl t ht))
  · intro s t hst ht hNo
    exact (hu s (hst.trans ht)).symm.trans
      ((stieltjes_eq_on_interval_of_ae_contact u (hContact j).2 hst (hj t ht) hNo).trans (hu t ht))

omit H in
/-- Package the actual chart equations without changing any path, push,
integrand, or driver. The chart walls may be artificial away from their
physical contact sets, which the input identifies separately. -/
def of_aligned_prefixes
    (lowerPush upperPush : ℝ≥0 → Ω → ι → ℝ)
    (hL : StronglyAdapted ℱ lowerPush) (hU : StronglyAdapted ℱ upperPush)
    (cutoff : ℕ → Ω → ℝ≥0) (lo hi : ℕ → ι → Ω → C(ℝ≥0,ℝ))
    (equation : ∀ j i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (cutoff j))
    (cover : ∀ᵐ ω ∂P, ∃ j, T ≤ cutoff j ω)
    (align : ∀ i, ∀ᵐ ω ∂P, ∀ j t, t ≤ cutoff j ω →
      (equation j i).path t ω = (Z t ω).1 i ∧
      (equation j i).lowerPush ω t = lowerPush t ω i ∧
      (equation j i).upperPush ω t = upperPush t ω i)
    (contacts : ∀ i, ∀ᵐ ω ∂P, ∀ j t, t ≤ cutoff j ω →
      ((equation j i).path t ω = lo j i ω t → lowerGap i (Z t ω) = 0) ∧
      ((equation j i).path t ω = hi j i ω t → upperGap i (Z t ω) = 0)) :
    ReflectedContactHorizon P hB ℱ hBa hind a b lowerGap upperGap Z T where
  lowerPush := lowerPush
  upperPush := upperPush
  lowerPush_adapted := hL
  upperPush_adapted := hU
  cutoff := cutoff
  lo := lo
  hi := hi
  equation := equation
  covers := by
    filter_upwards [cover,ae_all_iff.mpr align] with ω hCov hA
    obtain ⟨j,hj⟩ := hCov
    exact ⟨j,fun _ ht => ht.trans hj,fun t ht i => hA i j t (ht.trans hj)⟩
  contact := fun i => by
    filter_upwards [contacts i,
      ae_all_iff.mpr fun j => (equation j i).lower_contact,
      ae_all_iff.mpr fun j => (equation j i).upper_contact] with ω hC hl hu j
    constructor
    · filter_upwards [hl j,ae_restrict_mem measurableSet_Iic] with t h hle
      exact (hC j t hle).1 h
    · filter_upwards [hu j,ae_restrict_mem measurableSet_Iic] with t h hle
      exact (hC j t hle).2 h
  physical_equation := fun i => by
    filter_upwards [align i,
      ae_all_iff.mpr fun j => (equation j i).noise_prefix,
      ae_all_iff.mpr fun j => (equation j i).drift_prefix,
      ae_all_iff.mpr fun j => (equation j i).integral_equation] with ω hA hn hb he j t ht
    obtain ⟨hPath,hLow,hUp⟩ := hA j t ht
    have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), (equation j i).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b ((Z r.toNNReal ω).1 i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      change (equation j i).drift r.toNNReal ω = b ((Z r.toNNReal ω).1 i)
      rw [hb j r.toNNReal hr',(hA j r.toNNReal hr').1]
    refine ⟨(hn j t ht).trans (congrArg (fun v => Real.sqrt (2*a v)) hPath),?_⟩
    have hh := he j t ht
    rwa [hPath,(hA j 0 (zero_le.trans ht)).1,hDrift,hLow,hUp] at hh

section ObservedEquation

open ReflectedCouplingHorizon (observedNoise)

local notation "X" => (fun t ω i => (Z t ω).1 i)
local notation "L" => H.lowerPush
local notation "U" => H.upperPush

variable {J : Set ℝ} (hJ : MeasurableSet J) (hσ : ContinuousOn (fun r => Real.sqrt (2 * a r)) J)

include hJ hσ in
theorem observedNoise_adapted (hZ : StronglyAdapted ℱ Z) (i : ι) :
    StronglyAdapted ℱ (observedNoise (Z := Z) (T := T) (a := a) J i) := by
  intro t
  have hX := (hZ (min t T)).mono (ℱ.mono (min_le_left _ _))
  exact ((measurable_interiorCoefficient hJ hσ).comp
    (((measurable_pi_apply i).comp measurable_fst).comp hX.measurable)).stronglyMeasurable

include hσ in
theorem observedNoise_continuous (i : ι)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω i) (Iic T))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω i ∈ J) :
    ∀ᵐ ω ∂P, Continuous (fun t => observedNoise (Z := Z) (T := T) (a := a) J i t ω) := by
  filter_upwards [hXc,hXI] with ω hc hI
  exact ((continuousOn_interiorCoefficient hσ).comp hc hI).comp_continuous
    (continuous_id.min continuous_const) (fun _ => min_le_right _ _)

variable (hZ : StronglyAdapted ℱ Z)

local notation "K" => observedNoise (Z := Z) (T := T) (a := a) J

include hJ hσ in
/-- After a chart has covered the observation horizon, the original
equation holds with the single X-observed diffusion coefficient. -/
theorem observed_equation (i : ι)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω i) (Iic T))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω i ∈ J) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, K i t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient J b (X r.toNNReal ω i)) -
      (L t ω i - U t ω i) =
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i)
          (observedNoise_adapted (Z := Z) (T := T) hJ hσ hZ i)
          (observedNoise_continuous (Z := Z) (T := T) hσ i hXc hXI) t ω := by
  have hK : ∀ᵐ ω ∂P, ∀ t ≤ T, K i t ω = Real.sqrt (2 * a (X t ω i)) :=
    hXI.mono fun ω h t ht => by
      simpa only [observedNoise,min_eq_left ht] using interiorCoefficient_eq_of_mem (fun r => Real.sqrt (2 * a r)) (h t ht)
  have hNoise (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ min T (H.cutoff j ω),
      (H.equation j i).noise t ω = K i t ω := by
    filter_upwards [H.physical_equation i,hK] with ω he hk t ht
    exact (he j t (ht.trans (min_le_right _ _))).1.trans (hk t (ht.trans (min_le_left _ _))).symm
  have hIto (j : ℕ) := continuousLocalIto_congr_on_prefix
    (hB := hB i) (hBa := hBa i) (hind := hind i) (H.equation j i).noise (K i)
    (H.equation j i).noise_adapted (observedNoise_adapted (Z := Z) (T := T) hJ hσ hZ i)
    (H.equation j i).noise_continuous (observedNoise_continuous (Z := Z) (T := T) hσ i hXc hXI)
    (fun ω => min T (H.cutoff j ω)) (hNoise j)
  filter_upwards [ae_all_iff.mpr hIto,H.physical_equation i,H.covers,hK,hXI]
    with ω hi he hCover hk hI t ht
  obtain ⟨j,hj,_⟩ := hCover
  have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient J b (X r.toNNReal ω i)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact interiorCoefficient_eq_of_mem b
      (hI r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
  exact ⟨hk t ht,by
    rw [hd]
    exact (he j t (hj t ht)).2.trans (hi j t (le_min ht (hj t ht)))⟩

end ObservedEquation

end ReflectedContactHorizon
end Stochastic
end InterlacingDiffusions
