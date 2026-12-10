module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedSpeedSymmetry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallScalarGraphEstimate

/-! Reversibility and the actual speed-L² semigroup at two regular
reflecting walls. The two-wall time derivative is an operator derivative. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction Interval

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

local notation "I" => Ioo l u
local notation "midpoint" => (l+u)/2
local notation "speed" => scalarSpeedMeasure a b I midpoint 1
local notation "weightAtMidpoint" => scalarSpeedDensity a b midpoint 1
local notation "e" => (Subtype.val : Icc l u → ℝ)
local notation "p" => projIcc l u hlu.le

/-- Read the actual closed-interval transition in the ambient real
coordinate. Every outside start is projected to the physical interval. -/
def ambientReflectedTimeKernel (t : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x => (F.reflectedTimeLaw hlu t (p x)).map e,
    (Measure.measurable_map e measurable_subtype_coe).comp
      ((F.reflectedTimeLaw_measurable hlu hNull Lb hb t).comp continuous_projIcc.measurable)⟩

local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb

instance ambientReflectedTimeKernel_markov (t : ℝ≥0) : IsMarkovKernel (K t) := by
  constructor
  intro x
  constructor
  change (Measure.map e (F.reflectedTimeLaw hlu t (p x))) univ = 1
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
  rw [reflectedTimeLaw,Measure.map_apply (F.reflectedObservation_measurable hlu t (p x))
    MeasurableSet.univ,preimage_univ,measure_univ]

theorem ambientReflectedTimeKernel_zero_of_mem {x : ℝ} (hx : x ∈ Icc l u) :
    K 0 x = Measure.dirac x := by
  change (Measure.map e (F.reflectedTimeLaw hlu 0 (p x))) = _
  rw [F.reflectedTimeLaw_zero hlu,Measure.map_dirac' measurable_subtype_coe,projIcc_of_mem hlu.le hx]

theorem ambientReflectedTimeKernel_add (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  ext1 x
  rw [Kernel.comp_apply]
  change (F.reflectedTimeLaw hlu (s+t) (p x)).map e =
    ((F.reflectedTimeLaw hlu s (p x)).map e).bind (K t)
  have h := F.reflectedTimeLaw_eq_bind hlu hNull Lb hb (p x) s t (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  change F.reflectedTimeLaw hlu (s+t) (p x) =
    (F.reflectedTimeLaw hlu s (p x)).bind (F.reflectedTimeLaw hlu t) at h
  rw [h,Measure.map_bind (F.reflectedTimeLaw_measurable hlu hNull Lb hb t).aemeasurable
    measurable_subtype_coe.aemeasurable,Measure.bind_map measurable_subtype_coe.aemeasurable
      (K t).measurable.aemeasurable]
  congr 1
  funext y
  change (F.reflectedTimeLaw hlu t y).map e = (F.reflectedTimeLaw hlu t (p y.val)).map e
  rw [projIcc_of_mem hlu.le y.property]

theorem integral_ambientReflectedTimeKernel (g : ℝ →ᵇ ℝ) (t : ℝ≥0) (x : ℝ) :
    (∫ y, g y ∂K t x) = F.reflectedAction hlu g t x := by
  change (∫ y, g y ∂(F.reflectedTimeLaw hlu t (p x)).map e) = _
  rw [integral_map_of_stronglyMeasurable measurable_subtype_coe g.continuous.stronglyMeasurable]
  simp only [reflectedAction,Real.toNNReal_coe]

include hlu in
theorem twoRegular_speed_measure_eq_restrict_withDensity (E₀ : ScalarTwoRegularExtension a b l u) :
    speed = (volume.restrict I).withDensity
      (fun x => ENNReal.ofReal (scalarSpeedDensity E₀.diffusion E₀.drift midpoint 1 x)) := by
  have hEq : EqOn weightAtMidpoint (scalarSpeedDensity E₀.diffusion E₀.drift midpoint 1) I := by
    intro x hx
    have hc : midpoint ∈ Icc l u := ⟨by linarith,by linarith⟩
    have hx' := Ioo_subset_Icc_self hx
    rw [scalarSpeedDensity,scalarSpeedDensity,E₀.diffusion_eq hx',E₀.scaleDensity_eq hc hx']
  have he : (fun x => ENNReal.ofReal (scalarSpeedWeight a b I midpoint 1 x)) =
      (Ioo l u).indicator (fun x => ENNReal.ofReal (scalarSpeedDensity E₀.diffusion E₀.drift midpoint 1 x)) := by
    funext x
    by_cases hx : x ∈ I
    · rw [scalarSpeedWeight,indicator_of_mem hx,indicator_of_mem hx,hEq hx]
    · rw [scalarSpeedWeight,indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.ofReal_zero]
  rw [scalarSpeedMeasure,he,withDensity_indicator measurableSet_Ioo]

include hlu in
/-- The speed measure on the open interval between two regular endpoints
is finite, with its original coefficients and midpoint normalization. -/
theorem twoRegular_speed_measure_isFinite (E₀ : ScalarTwoRegularExtension a b l u) :
    IsFiniteMeasure speed := by
  rw [twoRegular_speed_measure_eq_restrict_withDensity hlu E₀]
  have hm := E₀.regular.speedDensity_continuousOn (mem_univ midpoint)
    (show (0 : ℝ) < 1 by norm_num)
  exact isFiniteMeasure_withDensity_ofReal
    (((hm.mono (subset_univ (Icc l u))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).hasFiniteIntegral)

/-- The original speed measure and the reflected time kernel satisfy
detailed balance on the physical compact interval. -/
theorem ambientReflectedTimeKernel_speed_swap (t : ℝ≥0) :
    Measure.map Prod.swap (speed ⊗ₘ K t) = speed ⊗ₘ K t := by
  let m₀ := scalarSpeedDensity E.diffusion E.drift midpoint 1
  have hspeed := twoRegular_speed_measure_eq_restrict_withDensity hlu E
  have hmc := E.regular.speedDensity_continuousOn (mem_univ midpoint) (show (0:ℝ) < 1 by norm_num)
  let _ : IsFiniteMeasure speed := twoRegular_speed_measure_isFinite hlu E
  have hm : Measurable (fun x => ENNReal.ofReal (m₀ x)) :=
    (continuousOn_univ.mp hmc).measurable.ennreal_ofReal
  have hTest (f g : ℝ →ᵇ ℝ) :
      Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (speed ⊗ₘ K t) :=
    ((f.compContinuous ⟨Prod.fst,continuous_fst⟩) *
      (g.compContinuous ⟨Prod.snd,continuous_snd⟩)).integrable _
  have hCalc (f g : ℝ →ᵇ ℝ) :
      (∫ z, f z.1 * g z.2 ∂(speed ⊗ₘ K t)) =
        ∫ x in I, weightAtMidpoint x * f x * F.reflectedAction hlu g t x := by
    rw [Measure.integral_compProd (hTest f g)]
    simp only [integral_const_mul,F.integral_ambientReflectedTimeKernel hlu hNull Lb hb]
    rw [hspeed,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hx' := Ioo_subset_Icc_self hx
    have hc : midpoint ∈ Icc l u := ⟨by linarith,by linarith⟩
    have he : m₀ x = weightAtMidpoint x := by
      dsimp [m₀]
      rw [scalarSpeedDensity,scalarSpeedDensity,E.diffusion_eq hx',E.scaleDensity_eq hc hx']
    rw [ENNReal.toReal_ofReal (E.regular.speedDensity_pos (show (0 : ℝ) < 1 by norm_num) (mem_univ x)).le,
      smul_eq_mul]
    change m₀ x * (f x * F.reflectedAction hlu g t x) = weightAtMidpoint x * f x * F.reflectedAction hlu g t x
    rw [he,mul_assoc]
  apply measure_ext_of_integral_product_tests
  intro f g
  have hfg : Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) :=
    (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [integral_map measurable_swap.aemeasurable hfg.aestronglyMeasurable]
  have he : (fun z : ℝ × ℝ => f (Prod.swap z).1 * g (Prod.swap z).2) =
      fun z => g z.1 * f z.2 := by funext z; exact mul_comm _ _
  rw [he,hCalc g f,hCalc f g]
  rcases eq_zero_or_pos t with rfl | ht
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hA (j : ℝ →ᵇ ℝ) : F.reflectedAction hlu j 0 x = j x := by
      change F.reflectedAction hlu j (↑(0 : ℝ≥0)) x = j x
      rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb j 0 x,
        F.ambientReflectedTimeKernel_zero_of_mem hlu hNull Lb hb (Ioo_subset_Icc_self hx)]
      exact integral_dirac _ x
    change weightAtMidpoint x * g x * F.reflectedAction hlu f 0 x = weightAtMidpoint x * f x * F.reflectedAction hlu g 0 x
    rw [hA,hA,mul_right_comm]
  · rw [restrict_Ioo_eq_restrict_Ioc (μ := volume),← intervalIntegral.integral_of_le hlu.le,
      ← intervalIntegral.integral_of_le hlu.le]
    exact F.reflectedAction_speed_symmetry hlu hNull Lb hb g f (NNReal.coe_pos.mpr ht)

variable (R : ScalarDiffusionRegularOn a b (Ioo l u))

theorem ambientReflectedTimeKernel_mass_le_one (t : ℝ≥0) (x : ℝ) : K t x univ ≤ 1 :=
  (measure_univ (μ := K t x)).le

local notation "mass" => F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb
local notation "rev" => F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb

/-- The actual two-ended reflected semigroup on complex L² of the
original speed measure. -/
def reflectedL2Operator (t : ℝ≥0) : Lp ℂ 2 speed →L[ℂ] Lp ℂ 2 speed :=
  kernelL2Operator speed (K t) (mass t) (rev t)

local notation "S" => F.reflectedL2Operator hlu hNull Lb hb

include R in
theorem reflectedL2Operator_zero : S 0 = 1 := by
  have hSupport : ∀ᵐ x ∂speed, x ∈ I :=
    ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := midpoint) (k := 1) R)
  exact kernelL2Operator_eq_id_of_ae_dirac speed (K 0) (mass 0) (rev 0)
    (hSupport.mono fun x hx =>
      F.ambientReflectedTimeKernel_zero_of_mem hlu hNull Lb hb (Ioo_subset_Icc_self hx))

theorem reflectedL2Operator_add (s t : ℝ≥0) : S (s+t) = S s * S t := by
  exact kernelL2Operator_comp speed (K s) (mass s) (rev s) (K t) (K (s+t))
    (mass t) (mass (s+t)) (rev t) (rev (s+t))
    (F.ambientReflectedTimeKernel_add hlu hNull Lb hb s t)

theorem reflectedL2Operator_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (S t) :=
  kernelL2Operator_isSelfAdjoint speed (K t) (mass t) (rev t)

include R in
theorem reflectedL2Operator_stronglyContinuous (f : Lp ℂ 2 speed) : Continuous (fun t : ℝ≥0 => S t f) := by
  have hSeed : midpoint ∈ I := ⟨by linarith,by linarith⟩
  have hDirac (x : ℝ) (hx : x ∈ I) : K 0 x = Measure.dirac x :=
    F.ambientReflectedTimeKernel_zero_of_mem hlu hNull Lb hb (Ioo_subset_Icc_self hx)
  have hTest (x : ℝ) (_ : x ∈ I) (g : ℝ →ᵇ ℝ) :
      ContinuousAt (fun t : ℝ≥0 => ∫ y, g y ∂K t x) 0 := by
    have he : (fun t : ℝ≥0 => ∫ y, g y ∂K t x) =
        (fun t : ℝ≥0 => F.reflectedAction hlu g (t : ℝ) x) :=
      funext fun t => F.integral_ambientReflectedTimeKernel hlu hNull Lb hb g t x
    rw [he]
    exact ((F.reflectedAction_continuous_time hlu g x).comp NNReal.continuous_coe).continuousAt
  have hFin (t : ℝ≥0) : IsFiniteKernel (K t) := inferInstance
  have hLimit : Tendsto (fun t : ℝ≥0 => S t f) (𝓝 0) (𝓝 f) :=
    @speedKernelL2Operator_tendsto_zero a b I midpoint R hSeed 1 (by norm_num)
      K hFin mass rev hDirac hTest f
  exact contractiveOperatorFamily_stronglyContinuous S (F.reflectedL2Operator_add hlu hNull Lb hb)
    (fun t => kernelL2Operator_opNorm_le speed (K t) (mass t) (rev t)) f hLimit

include R in
/-- Positive-time differentiability of the true two-wall speed-L²
operator. -/
theorem reflectedL2Operator_hasDerivAt {t : ℝ} (ht : 0 < t) :
    let S₀ := fun r : ℝ => S r.toNNReal
    HasDerivAt S₀ (deriv S₀ t) t :=
  (Analysis.positiveSemigroup_hasDerivAt S
    (F.reflectedL2Operator_zero hlu hNull Lb hb R)
    (F.reflectedL2Operator_add hlu hNull Lb hb)
    (Analysis.positiveSemigroup_of_selfAdjoint S (F.reflectedL2Operator_add hlu hNull Lb hb)
      (F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb))
    (F.reflectedL2Operator_stronglyContinuous hlu hNull Lb hb R) ht).differentiableAt.hasDerivAt

include hlu in
/-- Original speed graph norms bound classical profiles and their first
derivatives uniformly through both of the finite physical endpoints. -/
theorem twoRegular_speed_L2_graph_estimate (E₀ : ScalarTwoRegularExtension a b l u)
    (R₀ : ScalarDiffusionRegularOn a b (Ioo l u)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioo (l-1) (u+1)) → MemLp f 2 speed →
        MemLp (scalarDiffusionGenerator a b f) 2 speed → ∀ x ∈ Icc l u,
        ‖f x‖ + ‖deriv f x‖ ≤ C * (eLpNorm f 2 speed).toReal +
          D * (eLpNorm (scalarDiffusionGenerator a b f) 2 speed).toReal := by
  have hc : midpoint ∈ I := ⟨by linarith,by linarith⟩
  have hci := Ioo_subset_Icc_self hc
  let _ : IsFiniteMeasure speed := twoRegular_speed_measure_isFinite hlu E₀
  have hs : ContinuousOn (scalarScaleDensity a b midpoint 1) (Icc l u) :=
    ((E₀.regular.scaleDensity_continuousOn (mem_univ midpoint) 1).mono (subset_univ _)).congr
      (fun _ hx => (E₀.scaleDensity_eq hci hx 1).symm)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨C,D,hC,hD,hCD⟩ := oneWall_scalar_speed_L2_graph_estimate_of_bounds R₀ hc
    (show (0:ℝ) < 1 by norm_num) hci (max 0 M) (le_max_left _ _)
    (fun x hx => (hM x hx).trans (le_max_right _ _)) (measure_lt_top speed (Icc l u))
  refine ⟨C,D,hC,hD,?_⟩
  intro f hf hF hL x hx
  have hSub : Icc l u ⊆ Ioo (l-1) (u+1) := fun _ hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hInterior := hCD f (hf.mono (Ioo_subset_Icc_self.trans hSub)) hF hL
  have hX : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Ioo.mem_nhds (hSub hx))
  have hD' : ContinuousAt (deriv f) x :=
    (hX.derivWithin (m := 1) (by norm_num)).continuousAt
  have hMem : x ∈ closure I := by rwa [closure_Ioo hlu.ne]
  let _ := mem_closure_iff_nhdsWithin_neBot.mp hMem
  exact le_of_tendsto (hX.continuousAt.norm.add hD'.norm).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun y hy => hInterior y ⟨hy,Ioo_subset_Icc_self hy⟩)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
