module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Kernel.DensityComposition

/-! The actual upper Karlin–McGregor transitions on the strict
half-closed chamber, with interior terminal rows at positive times. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v : I)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "d" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "State" => insert wall I

variable {m : ℕ}

local notation "Upper" => interiorStrictChamber State m
local notation "Interior" => interiorStrictChamber I m
local notation "Ref" => (volume : Measure (Fin m → ℝ)).restrict Interior

/-- The strict half-closed upper state is Borel, including the
legitimate physical wall starts. -/
theorem measurableSet_oneWallUpperState (hI : MeasurableSet I) :
    MeasurableSet Upper :=
  (measurableSet_strictChamber m).inter (measurableSet_scalarInteriorProduct (hI.insert wall) m)

/-- The ambient positive-time determinant kernel, with both states in
original physical coordinates. -/
def actualOneWallUpperAmbientKernel (t : ℝ≥0) : Kernel (Fin m → ℝ) (Fin m → ℝ) :=
  densityKernel Ref (fun x y => ENNReal.ofReal (determinantKernel (d t) x y))

/-- The upper transition at all times, with reflecting-wall starts
retained in the type and the identity at time zero. -/
def actualOneWallUpperKernel (t : ℝ≥0) : Kernel Upper Upper :=
  if 0 < t then
    ((F.actualOneWallUpperAmbientKernel G R D hNull hc hk L hb hρ hNoise u v t).comap
      Subtype.val measurable_subtype_coe).comapRight
      (MeasurableEmbedding.subtype_coe (measurableSet_oneWallUpperState R.isOpen.measurableSet))
  else Kernel.id

@[simp] theorem actualOneWallUpperKernel_zero :
    F.actualOneWallUpperKernel (m := m) G R D hNull hc hk L hb hρ hNoise u v 0 = Kernel.id := by
  simp only [actualOneWallUpperKernel,lt_irrefl,ite_false]

local notation "K" => F.actualOneWallUpperKernel (m := m) G R D hNull hc hk L hb hρ hNoise u v
local notation "Kₐ" => F.actualOneWallUpperAmbientKernel (m := m) G R D hNull hc hk L hb hρ hNoise u v

variable (q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

include q₀ huv hEnd in
theorem measurable_determinant_upperScalarDensity {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (determinantKernel (n := m) (d t))) := by
  have h := F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht
  change Measurable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => (Matrix.of
    (fun (i j : Fin m) => d t (z.1 i) (z.2 j))).det)
  simp_rw [Matrix.det_apply',Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro i _
  have hCoord : Measurable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => (z.1 (σ i),z.2 i)) :=
    ((measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact h.comp hCoord

include q₀ huv hEnd in
theorem actualOneWallUpperAmbientKernel_apply {t : ℝ≥0} (ht : 0 < t) (x : Fin m → ℝ) :
    Kₐ t x = (Ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) x y)) :=
  densityKernel_apply _ (F.measurable_determinant_upperScalarDensity (m := m) G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hEnd ht).ennreal_ofReal x

include q₀ huv hEnd in
theorem map_actualOneWallUpperKernel_eq_ambient {t : ℝ≥0} (ht : 0 < t) (x : Upper) :
    Measure.map Subtype.val (K t x) = Kₐ t x.val := by
  have hMeas : MeasurableSet Upper := measurableSet_oneWallUpperState R.isOpen.measurableSet
  rw [actualOneWallUpperKernel,ite_eq_left ht,Kernel.comapRight_apply,Kernel.comap_apply,
    map_comap_subtype_coe hMeas]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [F.actualOneWallUpperAmbientKernel_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht]
  have hT := ae_restrict_mem (μ := (volume : Measure (Fin m → ℝ)))
    (isOpen_interiorStrictChamber R.isOpen m).measurableSet
  exact (hT.mono (fun _ hy => ⟨hy.1,fun i => mem_insert_of_mem wall (hy.2 i)⟩)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

include q₀ huv hEnd in
/-- The exact ambient row required by the first projection. -/
theorem map_actualOneWallUpperKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : Upper) :
    Measure.map Subtype.val (K t x) =
      (Ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (p t u v) x.val y)) := by
  rw [F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht,
    F.actualOneWallUpperAmbientKernel_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen m).measurableSet] with y hy
  exact congrArg ENNReal.ofReal
    (F.determinantKernel_upperScalarDensity_eq G R D hNull hc hk L hb hρ hNoise u v t x.property.2 hy.2)

include q₀ huv hEnd in
/-- The Borel kernel is the actual one-wall collision-killed law on any
complete independent Brownian coordinate basis with the supplied
original-coefficient scalar families. -/
theorem map_actualOneWallUpperKernel_eq_collisionKilledLaw
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω-A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))
    {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber State (n+1)) :
    Measure.map Subtype.val
      (F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t x) =
      oneWallUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t :=
  (F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht x).trans
    (F.oneWallUpperCollisionKilledLaw_eq_averagedDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd hNullA hPaths hVector V x ht).2.symm

include q₀ huv hEnd in
/-- Canonical upper rows are subprobabilities and their signed density is
nonnegative. The finite Brownian vector is built internally. -/
theorem actualOneWallUpperKernel_properties {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber State (n+1)) :
    let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
    (0 ≤ᵐ[M] determinantKernel (d t) x.val) ∧
      F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t x univ ≤ 1 := by
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  have he := F.oneWallUpperCollisionKilledLaw_eq_averagedDensity G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd hNullA hPaths hVector V x ht
  refine ⟨?_,?_⟩
  · filter_upwards [he.1,ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy hmem
    rw [F.determinantKernel_upperScalarDensity_eq G R D hNull hc hk L hb hρ hNoise u v t x.property.2 hmem.2]
    exact hy
  · have hMap := F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd hNullA hPaths hVector V ht x
    have hu := congrArg (fun μ : Measure (Fin (n+1) → ℝ) => μ univ) hMap
    have hm : Measurable (fun ω i => ((V i).actual ⟨x.val i,x.property.2 i⟩).path t ω) :=
      Measurable.of_eval fun i => ((((V i).actual ⟨x.val i,x.property.2 i⟩).path_adapted t).mono
        (𝒢.le t)).measurable
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      oneWallUpperCollisionKilledLaw,lifetimeCollisionKilledLaw,
      Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hu
    exact hu.trans_le ((Measure.restrict_le_self (μ := Q) _) |>.trans_eq measure_univ)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
