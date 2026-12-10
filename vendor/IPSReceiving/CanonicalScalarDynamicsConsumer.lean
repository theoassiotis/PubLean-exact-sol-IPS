import CanonicalScalarPathConsumer
import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Intrinsic scalar dynamics transport to the continuous-path
sample space. This transports a supplied solution; it does not assert uniqueness. -/

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

/-- An adapted literal time primitive of a canonical scalar state function. -/
def canonicalScalarPrimitive (g : ℝ → ℝ) : ℝ≥0 → ScalarSample → ℝ :=
  adaptedTimePrimitive (fun t z => g (z t 0))

theorem canonicalScalarPrimitive_eq (g : ℝ → ℝ) (hg : Continuous g) (z : ScalarSample) (t : ℝ≥0) :
    canonicalScalarPrimitive g t z = ∫ r in (0:ℝ)..(t:ℝ), g (z r.toNNReal 0) := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact adaptedTimePrimitive_eq_integral _ z (hg.comp ((continuous_apply 0).comp z.continuous)) t

theorem canonicalScalarPrimitive_continuous (g : ℝ → ℝ) (hg : Continuous g) (z : ScalarSample) :
    Continuous (fun t => canonicalScalarPrimitive g t z) := by
  have he : (fun t => canonicalScalarPrimitive g t z) =
      (fun t : ℝ≥0 => ∫ r in Ioc (0:ℝ) (t:ℝ), g (z r.toNNReal 0)) :=
    funext (adaptedTimePrimitive_eq_integral _ z (hg.comp ((continuous_apply 0).comp z.continuous)))
  rw [he]
  exact timeIntegralPrimitive_continuous _ (fun s t =>
    ((hg.comp ((continuous_apply 0).comp z.continuous)).comp continuous_real_toNNReal).intervalIntegrable s t)

theorem canonicalScalarPrimitive_adapted {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (g : ℝ → ℝ) (hg : Continuous g) :
    StronglyAdapted P.canonicalScalarProcess.filtration (canonicalScalarPrimitive g) :=
  adaptedTimePrimitive_stronglyAdapted _ _ (fun t => hg.comp_stronglyMeasurable
    ((continuous_apply 0).comp_stronglyMeasurable (P.canonicalScalarProcess.adapted t)))

private theorem scalar_a_cont (C : Coefficients) : Continuous C.a := by unfold Coefficients.a; fun_prop
private theorem scalar_b_cont (C : Coefficients) : Continuous C.b := by unfold Coefficients.b; fun_prop

set_option maxHeartbeats 1600000 in
/-- Canonicalization preserves the literal intrinsic scalar SDE and bracket
martingale by bounded stopping and measure pushforward, with no Brownian
representation or uniqueness assertion. -/
theorem Process.canonicalScalarProcess_hasDynamics_of_primitive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1) (C : Coefficients) (g : ℝ → ℝ)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A)
    (primitive : ℝ≥0 → ScalarSample → ℝ)
    (hAdapted : StronglyAdapted P.canonicalScalarProcess.filtration primitive)
    (hPrimitive : ∀ z t, primitive t z = ∫ r in (0 : ℝ)..(t : ℝ), g (z r.toNNReal 0))
    (hIntegrable : ∀ z : ScalarSample, ∀ u v : ℝ,
      IntervalIntegrable (fun r => g (z r.toNNReal 0)) volume u v)
    (hDynamics : HasDynamics P C.a (fun _ z => g (z 0)) (fun _ _ _ => 0)) :
    HasDynamics P.canonicalScalarProcess C.a (fun _ z => g (z 0)) (fun _ _ _ => 0) := by
  obtain ⟨M,hM,hEq,hBracket⟩ := hDynamics
  let f := P.scalarPathVersion
  let residual : ℝ≥0 → ScalarSample → ℝ := fun t z => z t 0 - z 0 0 - primitive t z
  have hRa : StronglyAdapted P.canonicalScalarProcess.filtration residual := by
    intro t
    exact (((continuous_apply 0).comp_stronglyMeasurable (P.canonicalScalarProcess.adapted t)).sub
      (((continuous_apply 0).comp_stronglyMeasurable (P.canonicalScalarProcess.adapted 0)).mono
        (P.canonicalScalarProcess.filtration.mono bot_le))).sub (hAdapted t)
  have hRc (z : ScalarSample) : Continuous (fun t => residual t z) := by
    have hPrim : Continuous (fun t => primitive t z) := by
      simp only [hPrimitive]
      exact (intervalIntegral.continuous_primitive (hIntegrable z) 0).comp NNReal.continuous_coe
    exact (((continuous_apply 0).comp z.continuous).sub continuous_const).sub hPrim
  have hR0 (z : ScalarSample) : residual 0 z = 0 := by
    simp [residual, hPrimitive]
  have hf := P.scalarPathVersion_measurable hNull
  have hPast := P.scalarPathVersion_past_measurable hNull
  have hSource : ∀ᵐ ω ∂P.law, ∀ t, M 0 t ω = residual t (f ω) := by
    filter_upwards [P.scalarPathVersion_eq_ae,hEq] with ω hp he t
    have hE := ((he 0).2.2 t).2
    change P.path t ω 0 = P.path 0 ω 0 + M 0 t ω + _ + 0 at hE
    dsimp only [residual]
    rw [hPrimitive,hp t,hp 0]
    have hI : (∫ r in (0:ℝ)..(t:ℝ), g ((f ω) r.toNNReal 0)) =
        ∫ r in (0:ℝ)..(t:ℝ), g (P.path r.toNNReal ω 0) := by
      apply intervalIntegral.integral_congr
      intro r _
      exact congrArg (fun z : Fin 1 → ℝ => g (z 0)) (hp r.toNNReal)
    rw [hI]
    linarith
  have hNew : IsLocalMartingale P.canonicalScalarProcess.law P.canonicalScalarProcess.filtration
      (residual) :=
    IsLocalMartingale.of_measurable_map_of_continuous f hf hPast hNull hRa
      hRc hR0 ((hM 0).2.congr_indistinguishable hNull hSource)
  refine ⟨fun _ => residual,fun _ => ⟨hRa,hNew⟩,?_,?_⟩
  · exact Eventually.of_forall fun z i => ⟨hR0 z,hRc z,fun t => ⟨
      hIntegrable z 0 t,
      by
        rw [Fin.eq_zero i]
        change z t 0 = z 0 0 + residual t z + (∫ r in (0:ℝ)..(t:ℝ), g (z r.toNNReal 0)) + 0
        dsimp only [residual]
        rw [hPrimitive]
        ring⟩⟩
  · intro i j
    rw [Fin.eq_zero i,Fin.eq_zero j]
    let V := fun z => 2*C.a z
    have hV : Continuous V := continuous_const.mul (scalar_a_cont C)
    let Z : ℝ≥0 → ScalarSample → ℝ := fun t z => residual t z * residual t z - canonicalScalarPrimitive V t z
    have hZa : StronglyAdapted P.canonicalScalarProcess.filtration Z := fun t =>
      ((hRa t).mul (hRa t)).sub (canonicalScalarPrimitive_adapted P V hV t)
    have hZc (z : ScalarSample) : Continuous (fun t => Z t z) :=
      ((hRc z).mul (hRc z)).sub (canonicalScalarPrimitive_continuous V hV z)
    have hZ0 (z : ScalarSample) : Z 0 z = 0 := by
      simp only [Z,hR0,mul_zero,canonicalScalarPrimitive,adaptedTimePrimitive_zero,Pi.zero_apply,sub_self]
    have hZSource : ∀ᵐ ω ∂P.law, ∀ t,
        (M 0 t ω * M 0 t ω - if (0:Fin 1)=0 then ∫ r in (0:ℝ)..(t:ℝ), 2*C.a (P.path r.toNNReal ω 0) else 0) = Z t (f ω) := by
      filter_upwards [hSource,P.scalarPathVersion_eq_ae] with ω hm hp t
      simp only [ite_true]
      rw [hm t]
      dsimp only [Z]
      congr 1
      rw [canonicalScalarPrimitive_eq V hV]
      apply intervalIntegral.integral_congr
      intro r _
      exact congrArg (fun z : Fin 1 → ℝ => 2*C.a (z 0)) (hp r.toNNReal).symm
    have hZ := IsLocalMartingale.of_measurable_map_of_continuous f hf hPast hNull hZa hZc hZ0
      ((hBracket 0 0).congr_indistinguishable hNull hZSource)
    have he : Z = (fun t z => residual t z * residual t z -
        if (0:Fin 1)=0 then ∫ r in (0:ℝ)..(t:ℝ), 2*C.a (P.canonicalScalarProcess.path r.toNNReal z 0) else 0) := by
      funext t z
      simp only [Z,ite_true]
      rw [canonicalScalarPrimitive_eq V hV]
      rfl
    rwa [he] at hZ

/-- Transport the scalar SDE with the smooth drift of the paper. -/
theorem Process.canonicalScalarProcess_hasDynamics
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1) (C : Coefficients)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A)
    (hDynamics : HasDynamics P C.a (fun _ z => C.b (z 0)) (fun _ _ _ => 0)) :
    HasDynamics P.canonicalScalarProcess C.a (fun _ z => C.b (z 0)) (fun _ _ _ => 0) :=
  P.canonicalScalarProcess_hasDynamics_of_primitive C C.b hNull (canonicalScalarPrimitive C.b)
    (canonicalScalarPrimitive_adapted P C.b (scalar_b_cont C))
    (canonicalScalarPrimitive_eq C.b (scalar_b_cont C))
    (fun z u v =>
      (((scalar_b_cont C).comp ((continuous_apply 0).comp z.continuous)).comp
        continuous_real_toNNReal).intervalIntegrable u v)
    hDynamics

/-- Staying in the physical open interval for every time is a Borel path
condition, by compact-open subbasic sets and integer horizons. -/
theorem measurableSet_scalarPathInterior (I : Interval) (x : ℝ) :
    MeasurableSet {z : ScalarSample | z 0 0 = x ∧ ∀ t, z t 0 ∈ I.carrier} := by
  have hInitial : MeasurableSet {z : ScalarSample | z 0 0 = x} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0)) measurable_const
  have hInt : MeasurableSet {z : ScalarSample | ∀ t, z t 0 ∈ I.carrier} := by
    have he : {z : ScalarSample | ∀ t, z t 0 ∈ I.carrier} =
        ⋂ n : ℕ, {z : ScalarSample | MapsTo z (Icc (0:ℝ≥0) n) {v : Fin 1 → ℝ | v 0 ∈ I.carrier}} := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · exact fun h _ t _ => h t
      · intro h t
        obtain ⟨n,hn⟩ := exists_nat_ge t
        exact h n ⟨bot_le,hn⟩
    rw [he]
    apply MeasurableSet.iInter
    intro n
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      (I.isOpen_carrier.preimage (continuous_apply 0))).measurableSet
  exact hInitial.inter hInt

/-- A supplied intrinsic scalar diffusion has the same intrinsic dynamics
on the exact continuous-path sample carrier. -/
theorem Process.canonicalScalarProcess_isScalarDiffusion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1) (I : Interval) (C : Coefficients) (x : ℝ)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A)
    (hP : IsScalarDiffusion I C x P) : IsScalarDiffusion I C x P.canonicalScalarProcess := by
  have hD : HasDynamics P C.a (fun _ z => C.b (z 0)) (fun _ _ _ => 0) := by
    simpa only [Fin.eq_zero] using hP.1
  refine ⟨?_,?_⟩
  · simpa only [Fin.eq_zero] using P.canonicalScalarProcess_hasDynamics C hNull hD
  · change ∀ᵐ z ∂P.law.map P.scalarPathVersion, z 0 0 = x ∧ ∀ t, z t 0 ∈ I.carrier
    apply (ae_map_iff (P.scalarPathVersion_measurable hNull).aemeasurable (measurableSet_scalarPathInterior I x)).2
    filter_upwards [P.scalarPathVersion_eq_ae,hP.2] with ω hp h
    exact ⟨by rw [hp 0]; exact h.1,fun t => by rw [hp t]; exact h.2 t⟩

#print axioms measurableSet_scalarPathInterior
#print axioms Process.canonicalScalarProcess_isScalarDiffusion
#print axioms Process.canonicalScalarProcess_hasDynamics
#print axioms Process.canonicalScalarProcess_hasDynamics_of_primitive

end ExactSolIPS
