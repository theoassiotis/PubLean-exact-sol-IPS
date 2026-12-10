module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Kernel.DensityComposition

/-! Borel upper transitions on the strict chamber with both physical
reflecting endpoints retained as legitimate starting states. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option Elab.async false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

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
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "OpenInterval" => Ioo l u
local notation "J" => Icc l u
local notation "ScalarRef" => (volume : Measure ℝ).restrict OpenInterval

/-- Zero extension of the physical reflected Lebesgue density in the
terminal coordinate. The start is projected by the ambient scalar law. -/
def twoRegularUpperScalarDensity (t : ℝ≥0) (x : ℝ) : ℝ → ℝ :=
  (Ioo l u).indicator (p t x)

local notation "d" => F.twoRegularUpperScalarDensity hlu hNull L hb R

theorem measurable_twoRegularUpperScalarDensity {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (d t)) := by
  let A := (univ : Set ℝ) ×ˢ OpenInterval
  let q (z : ℝ × ℝ) := p t z.1 z.2
  let e (z : ℝ × ℝ) := ((t : ℝ),z)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hq : ContinuousOn q A := by
    simpa only [e,q,Function.comp_def,Real.toNNReal_coe] using
      (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull L hb R).comp he.continuousOn
        (fun _ hz => ⟨NNReal.coe_pos.mpr ht,hz⟩)
  convert hq.measurable_piecewise continuous_zero.continuousOn
    (MeasurableSet.univ.prod (measurableSet_Ioo : MeasurableSet OpenInterval)) using 1
  funext z
  by_cases hz : z.2 ∈ OpenInterval <;> simp [A,q,Function.uncurry,twoRegularUpperScalarDensity,hz]

theorem twoRegularUpperScalarDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    0 ≤ d t x y :=
  (F.indicator_reflectedLebesgueDensity_properties hlu hNull L hb R ht x).2.1 y

theorem ambientReflectedTimeKernel_eq_withDensity_upperScalarDensity
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    κ t x = (ScalarRef).withDensity (fun y => ENNReal.ofReal (d t x y)) := by
  rw [F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R ht x]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
  rw [twoRegularUpperScalarDensity,indicator_of_mem hy]

variable {m : ℕ}

local notation "Upper" => interiorStrictChamber J m
local notation "Interior" => interiorStrictChamber OpenInterval m
local notation "Ref" => (volume : Measure (Fin m → ℝ)).restrict Interior

/-- Both original reflecting walls are present in the Borel upper state. -/
theorem measurableSet_twoRegularUpperState :
    MeasurableSet (interiorStrictChamber (Icc l u) m) :=
  (measurableSet_strictChamber m).inter (measurableSet_scalarInteriorProduct measurableSet_Icc m)

theorem measurable_determinant_twoRegularUpperScalarDensity {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (determinantKernel (n := m) (d t))) := by
  have h := F.measurable_twoRegularUpperScalarDensity hlu hNull L hb R ht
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

/-- The ambient upper Karlin–McGregor kernel with both scalar laws
reflected and positive-time terminal measure on the strict interior. -/
def actualTwoRegularUpperAmbientKernel (t : ℝ≥0) : Kernel (Fin m → ℝ) (Fin m → ℝ) :=
  densityKernel Ref (fun x y => ENNReal.ofReal (determinantKernel (d t) x y))

/-- Two-wall upper transition on the true closed-boundary strict state,
with the identity at time zero. -/
def actualTwoRegularUpperKernel (t : ℝ≥0) : Kernel Upper Upper :=
  if 0 < t then
    ((F.actualTwoRegularUpperAmbientKernel (m := m) hlu hNull L hb R t).comap
      Subtype.val measurable_subtype_coe).comapRight
      (MeasurableEmbedding.subtype_coe measurableSet_twoRegularUpperState)
  else Kernel.id

local notation "K" => F.actualTwoRegularUpperKernel (m := m) hlu hNull L hb R
local notation "Kₐ" => F.actualTwoRegularUpperAmbientKernel (m := m) hlu hNull L hb R

@[simp] theorem actualTwoRegularUpperKernel_zero : K 0 = Kernel.id := by
  simp only [actualTwoRegularUpperKernel,lt_irrefl,ite_false]

theorem actualTwoRegularUpperAmbientKernel_apply {t : ℝ≥0} (ht : 0 < t) (x : Fin m → ℝ) :
    Kₐ t x = (Ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) x y)) :=
  densityKernel_apply _
    (F.measurable_determinant_twoRegularUpperScalarDensity (m := m) hlu hNull L hb R ht).ennreal_ofReal x

theorem map_actualTwoRegularUpperKernel_eq_ambient {t : ℝ≥0} (ht : 0 < t) (x : Upper) :
    Measure.map Subtype.val (K t x) = Kₐ t x.val := by
  have hMeas : MeasurableSet Upper := measurableSet_twoRegularUpperState
  rw [actualTwoRegularUpperKernel,ite_eq_left ht,Kernel.comapRight_apply,Kernel.comap_apply,
    map_comap_subtype_coe hMeas]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [F.actualTwoRegularUpperAmbientKernel_apply hlu hNull L hb R ht]
  have hT := ae_restrict_mem (μ := (volume : Measure (Fin m → ℝ)))
    (isOpen_interiorStrictChamber (I := OpenInterval) isOpen_Ioo m).measurableSet
  exact (hT.mono (fun _ hy => ⟨hy.1,fun i => Ioo_subset_Icc_self (hy.2 i)⟩)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem determinantKernel_twoRegularUpperScalarDensity_eq (t : ℝ≥0) (x : Fin m → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, y j ∈ OpenInterval) :
    determinantKernel (d t) x y = determinantKernel (p t) x y := by
  unfold determinantKernel
  congr 1
  ext i j
  exact indicator_of_mem (hy j) _

/-- The exact original-coordinate determinant row on the strict
terminal chamber, from any physical upper start. -/
theorem map_actualTwoRegularUpperKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : Upper) :
    Measure.map Subtype.val (K t x) =
      (Ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y)) := by
  rw [F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull L hb R ht,
    F.actualTwoRegularUpperAmbientKernel_apply hlu hNull L hb R ht]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber (I := OpenInterval) isOpen_Ioo m).measurableSet]
    with y hy
  exact congrArg ENNReal.ofReal (F.determinantKernel_twoRegularUpperScalarDensity_eq
    hlu hNull L hb R t x.val hy.2)

/-- Every positive-time row is carried by the strict physical interior
inside the closed-boundary upper state. -/
theorem actualTwoRegularUpperKernel_ae_terminalInterior {t : ℝ≥0} (ht : 0 < t) (x : Upper) :
    ∀ᵐ y ∂K t x, y.val ∈ Interior := by
  have hOpen : IsOpen Interior := isOpen_interiorStrictChamber isOpen_Ioo m
  apply (ae_map_iff measurable_subtype_coe.aemeasurable hOpen.measurableSet).mp
  rw [F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht]
  exact (ae_restrict_mem hOpen.measurableSet).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- The Borel row is the genuine independently reflected and
collision-killed upper law on each supplied Brownian coordinate basis. -/
theorem map_actualTwoRegularUpperKernel_eq_collisionKilledLaw
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω-A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, ScalarTwoRegularSiegmundFamily Q (A i) (hA i) 𝒢 (hAa i) (hindA i) E)
    {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber J (n+1)) :
    Measure.map Subtype.val (F.actualTwoRegularUpperKernel hlu hNull L hb R t x) =
      twoRegularUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t :=
  (F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht x).trans
    (F.twoRegularUpperCollisionKilledLaw_eq_reflectedDensity hlu hNull L hb R
      hNullA hPaths hVector V x ht).2.symm

/-- The signed determinant is nonnegative and gives a subprobability
row at every positive time and every strict closed-boundary start. -/
theorem actualTwoRegularUpperKernel_properties {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber J (n+1)) :
    let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber OpenInterval (n+1))
    (0 ≤ᵐ[M] determinantKernel (d t) x.val) ∧
      F.actualTwoRegularUpperKernel hlu hNull L hb R t x univ ≤ 1 := by
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) : ScalarTwoRegularSiegmundFamily Q (A i) (hA i) 𝒢 (hAa i) (hindA i) E :=
    Classical.choice (exists_scalarTwoRegularSiegmundFamily (hA i) 𝒢 (hAa i) (hindA i)
      (fun N _ hN => hNullA N hN) E hlu)
  have he := F.twoRegularUpperCollisionKilledLaw_eq_reflectedDensity hlu hNull L hb R
    hNullA hPaths hVector V x ht
  refine ⟨?_,?_⟩
  · filter_upwards [he.1,ae_restrict_mem
      (isOpen_interiorStrictChamber (I := OpenInterval) isOpen_Ioo (n+1)).measurableSet] with y hy hmem
    rwa [F.determinantKernel_twoRegularUpperScalarDensity_eq hlu hNull L hb R t x.val hmem.2]
  · have hMap := F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNull L hb R
      hNullA hPaths hVector V ht x
    have hu := congrArg (fun μ : Measure (Fin (n+1) → ℝ) => μ univ) hMap
    have hm : Measurable (twoRegularUpperPath V (fun i => ⟨x.val i,x.property.2 i⟩) t) :=
      Measurable.of_eval fun i =>
        ((((V i).reflected ⟨x.val i,x.property.2 i⟩).path_adapted t).mono (𝒢.le t)).measurable
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      twoRegularUpperCollisionKilledLaw,reflectedCollisionKilledLaw,
      Measure.map_apply hm MeasurableSet.univ,preimage_univ] at hu
    exact hu.trans_le ((Measure.restrict_le_self (μ := Q) _) |>.trans_eq measure_univ)

/-- The upper transition is sub-Markov at every time, including zero. -/
theorem actualTwoRegularUpperKernel_apply_univ_le_one {n : ℕ} (t : ℝ≥0)
    (x : interiorStrictChamber J (n+1)) :
    F.actualTwoRegularUpperKernel hlu hNull L hb R t x univ ≤ 1 := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [F.actualTwoRegularUpperKernel_zero hlu hNull L hb R, Kernel.id_apply, Measure.dirac_apply'
      _ MeasurableSet.univ, indicator_univ, Pi.one_apply, le_rfl]
  · exact (F.actualTwoRegularUpperKernel_properties hlu hNull L hb R ht x).2

theorem actualTwoRegularUpperKernel_isFinite {n : ℕ} (t : ℝ≥0) :
    IsFiniteKernel (F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R t) :=
  ⟨⟨1, ENNReal.one_lt_top, F.actualTwoRegularUpperKernel_apply_univ_le_one hlu hNull L hb R t⟩⟩

/-- Pointwise nonnegativity of the literal determinant for all strict
interior terminal states. -/
theorem actualTwoRegularUpperDensity_nonneg {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber J (n+1)) (y : interiorStrictChamber OpenInterval (n+1)) :
    0 ≤ determinantKernel (p t) x.val y.val := by
  apply F.twoRegularUpperDensity_nonneg_of_ae hlu hNull L hb R ht x.val y
  filter_upwards [(F.actualTwoRegularUpperKernel_properties hlu hNull L hb R ht x).1,
    ae_restrict_mem (isOpen_interiorStrictChamber (I := OpenInterval) isOpen_Ioo (n+1)).measurableSet] with z hz hmem
  simpa only [F.determinantKernel_twoRegularUpperScalarDensity_eq hlu hNull L hb R t x.val hmem.2] using hz

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
