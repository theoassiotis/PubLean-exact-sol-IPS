module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier
public import InterlacingDiffusions.Kernel.ProjectedDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The normalized two-wall intertwining and the actual finite-positive
fibre normalizer on the strict physical upper chamber. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
set_option quotPrecheck false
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
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "Interior" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

variable {n : ℕ}

local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "hw" => isClosed_unequalInterlacing (n+1)
local notation "hJ" => (show MeasurableSet (Icc l u) from isClosed_Icc.measurableSet)
local notation "Xc" => interiorStrictChamber J (n+2)
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "Live" => interlacingLiveSet weak J Interior
local notation "w" => actualPhysicalDualSpeed Interior a b c 1
local notation "Λc" => regularWeightedFibreKernel isOpen_Ioo hJ hw w
local notation "KU" => F.actualTwoRegularUpperKernel (m := n+2) hlu hNull Lb hb R
local notation "Qw" => F.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull Lb hb R G hc
local notation "Khat" => actualFellerKMKernel (n := n+1) G Rd hNull hc hkhat

/-- The strict interior chamber includes measurably into the upper
chamber retaining both regular reflecting walls. -/
def twoRegularInteriorUpperInclusion (x : Xi) : Xc :=
  ⟨x.val, x.property.1, fun i => Ioo_subset_Icc_self (x.property.2 i)⟩

local notation "incl" => twoRegularInteriorUpperInclusion (l := l) (u := u) (n := n)

theorem range_twoRegularInteriorUpperInclusion :
    range incl = (Subtype.val : Xc → (Fin (n+2) → ℝ)) ⁻¹' Xi := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hz
    exact ⟨⟨z.val,hz⟩,rfl⟩

theorem measurableEmbedding_twoRegularInteriorUpperInclusion : MeasurableEmbedding incl := by
  let cp : Xc → (Fin (n+2) → ℝ) := Subtype.val
  have he : MeasurableEmbedding (cp ∘ incl) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber isOpen_Ioo (n+2)).measurableSet
  refine ⟨he.injective.of_comp, measurable_subtype_coe.subtype_mk, fun A hA => ?_⟩
  have hImage : incl '' A = cp ⁻¹' ((cp ∘ incl) '' A) := by
    ext z
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,congrArg cp he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,Subtype.val_injective he⟩⟩
  rw [hImage]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

local notation "hi" => measurableEmbedding_twoRegularInteriorUpperInclusion
  (l := l) (u := u) (n := n)

private theorem actualTwoRegularUpperKernel_supportsInterior (t : ℝ≥0) (x : Xi) :
    ∀ᵐ y ∂KU t (incl x), y ∈ range incl := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualTwoRegularUpperKernel_zero hlu hNull Lb hb R,Kernel.id_apply]
    exact (ae_dirac_iff (hi).measurableSet_range).mpr (mem_range_self x)
  · rw [range_twoRegularInteriorUpperInclusion]
    exact F.actualTwoRegularUpperKernel_ae_terminalInterior hlu hNull Lb hb R ht (incl x)

/-- The actual killed upper transition restricted to strictly interior
upper observations. -/
def actualTwoRegularInteriorUpperKernel (t : ℝ≥0) : Kernel Xi Xi :=
  kernelOnEmbeddedCarrier hi (KU t)

local notation "Ki" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull Lb hb R

theorem actualTwoRegularInteriorUpperKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Ki t) := by
  let _ : IsFiniteKernel (KU t) := F.actualTwoRegularUpperKernel_isFinite (n := n+1) hlu hNull Lb hb R t
  exact kernelOnEmbeddedCarrier_isFinite hi (KU t)

theorem actualTwoRegularInteriorUpperKernel_zero : Ki 0 = Kernel.id := by
  rw [actualTwoRegularInteriorUpperKernel,F.actualTwoRegularUpperKernel_zero hlu hNull Lb hb R,
    kernelOnEmbeddedCarrier_id]

theorem actualTwoRegularInteriorUpperKernel_add (s t : ℝ≥0) : Ki (s+t) = Ki t ∘ₖ Ki s := by
  let hS (d : ℝ≥0) := F.actualTwoRegularUpperKernel_supportsInterior (n := n) hlu hNull Lb hb R d
  unfold actualTwoRegularInteriorUpperKernel
  have hAdd := F.actualTwoRegularUpperKernel_add (n := n+1) hlu hNull Lb hb R s t
  rw [hAdd]
  apply kernelOnEmbeddedCarrier_comp hi _ _ (hS s) (hS t)
  simpa only [← hAdd] using hS (s+t)

/-- The original speed-weighted link with its initial upper argument
restricted to the normalization domain. -/
def actualTwoRegularInteriorWeightedFibreKernel (a₁ b₁ : ℝ → ℝ) (l₁ u₁ c₁ : ℝ) (n₁ : ℕ) :
    Kernel (interiorStrictChamber (Ioo l₁ u₁) (n₁+2))
      (twoRegularUnequalBlockLiveSet l₁ u₁ (n₁+1)) :=
  (regularWeightedFibreKernel isOpen_Ioo (show MeasurableSet (Icc l₁ u₁) from isClosed_Icc.measurableSet)
    (isClosed_unequalInterlacing (n₁+1)) (actualPhysicalDualSpeed (Ioo l₁ u₁) a₁ b₁ c₁ 1)).comap
      twoRegularInteriorUpperInclusion measurableEmbedding_twoRegularInteriorUpperInclusion.measurable

local notation "Li" => actualTwoRegularInteriorWeightedFibreKernel a b l u c n

instance actualTwoRegularInteriorWeightedFibreKernel_isSFinite (a₁ b₁ : ℝ → ℝ) (l₁ u₁ c₁ : ℝ) (n₁ : ℕ) :
    IsSFiniteKernel (actualTwoRegularInteriorWeightedFibreKernel a₁ b₁ l₁ u₁ c₁ n₁) := by
  unfold actualTwoRegularInteriorWeightedFibreKernel
  let _ := regularWeightedFibreKernel_isSFinite
    (show IsOpen (Ioo l₁ u₁) from isOpen_Ioo) (show MeasurableSet (Icc l₁ u₁) from isClosed_Icc.measurableSet)
    (isClosed_unequalInterlacing (n₁+1))
    (actualPhysicalDualSpeed_ne_top (I := Ioo l₁ u₁) (a := a₁) (b := b₁) (c := c₁) (k := 1))
  infer_instance

/-- The actual upper integral defining the paper's normalizer. -/
def actualTwoRegularUnequalNormalizer (a₁ b₁ : ℝ → ℝ) (l₁ u₁ c₁ : ℝ) (n₁ : ℕ)
    (h : interiorStrictChamber (Ioo l₁ u₁) (n₁+1) → ℝ≥0∞) :
    interiorStrictChamber (Ioo l₁ u₁) (n₁+2) → ℝ≥0∞ :=
  kernelNormalizer (actualTwoRegularInteriorWeightedFibreKernel a₁ b₁ l₁ u₁ c₁ n₁)
    (h ∘ liveYProjection)

local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n

/-- Normalize the speed-weighted source link by the actual upper integral. -/
def actualTwoRegularUnequalNormalizedLink (a₁ b₁ : ℝ → ℝ) (l₁ u₁ c₁ : ℝ) (n₁ : ℕ)
    (h : interiorStrictChamber (Ioo l₁ u₁) (n₁+1) → ℝ≥0∞) :
    Kernel (interiorStrictChamber (Ioo l₁ u₁) (n₁+2))
      (twoRegularUnequalBlockLiveSet l₁ u₁ (n₁+1)) :=
  normalizedLink (actualTwoRegularInteriorWeightedFibreKernel a₁ b₁ l₁ u₁ c₁ n₁)
    (h ∘ liveYProjection)

local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n

/-- Restrict (25) to the strict upper normalization domain while
retaining the reflecting walls in the joint state. -/
theorem actualTwoRegularInteriorWeightedFibreKernel_intertwining (t : ℝ≥0) :
    Li ∘ₖ Ki t = Qw t ∘ₖ Li :=
  link_intertwining_kernelOnEmbeddedCarrier hi Λc (KU t) (Qw t)
    (F.actualTwoRegularUpperKernel_supportsInterior hlu hNull Lb hb R t)
    (F.actualTwoRegularUnequalWeightedKernel_intertwining hlu hNull Lb hb R G hc KU
      (F.actualTwoRegularUpperKernel_zero hlu hNull Lb hb R)
      (fun _ ht => F.map_actualTwoRegularUpperKernel_pos hlu hNull Lb hb R ht) t)

/-- Equation (27) for the actual two-wall kernels and fibre link. The
positive finite value of the defining upper integral is an assumption. -/
theorem actualTwoRegularUnequalWeightedDoob_intertwining
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    letI := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull Lb hb R t
    letI := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n+1) hlu hNull Lb hb R G hc t
    let Pdoob := hTransform (Ki t) (fellerDoobEigenvalue rate t) (H h)
    let Qdoob := hTransform (Qw t) (fellerDoobEigenvalue rate t) (h ∘ liveYProjection)
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel Pdoob ∧ IsMarkovKernel Qdoob ∧
      Λ h ∘ₖ Pdoob = Qdoob ∘ₖ Λ h := by
  let _ := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull Lb hb R t
  let _ := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n+1) hlu hNull Lb hb R G hc t
  exact normalizedLink_hTransform (Ki t) (Qw t) Li
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Qw t) (Khat t)
      (F.actualTwoRegularUnequalSemigroupKernel_project_y hlu hNull Lb hb R G hc t) hh (hEigen t))
    (F.actualTwoRegularInteriorWeightedFibreKernel_intertwining hlu hNull Lb hb R G hc t)

/-- The all-time lower eigenrelation induces the eigenrelation for the
actual upper fibre integral on the interior observation carrier. -/
theorem actualTwoRegularUnequalNormalizer_eigen
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Xi) :
    ∫⁻ x', H h x' ∂Ki t x = fellerDoobEigenvalue rate t * H h x := by
  let _ := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull Lb hb R t
  let _ := F.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n+1) hlu hNull Lb hb R G hc t
  exact kernelNormalizer_eigen_of_intertwining (Ki t) (Qw t) Li
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection measurable_liveYProjection
      (Qw t) (Khat t) (F.actualTwoRegularUnequalSemigroupKernel_project_y hlu hNull Lb hb R G hc t)
      hh (hEigen t))
    (F.actualTwoRegularInteriorWeightedFibreKernel_intertwining hlu hNull Lb hb R G hc t) x

/-- The normalized strict interior upper observations form a Markov
semigroup with the original multiplicative eigenvalue. -/
theorem actualTwoRegularUnequalUpperDoobKernel_semigroup
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < H h x ∧ H h x < ∞) :
    letI (t : ℝ≥0) := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull Lb hb R t
    let Pd (t : ℝ≥0) := hTransform (Ki t) (fellerDoobEigenvalue rate t) (H h)
    Pd 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Pd t)) ∧
      ∀ s t, Pd (s+t) = Pd t ∘ₖ Pd s := by
  let _ (t : ℝ≥0) := F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull Lb hb R t
  exact hTransform_semigroup Ki (fellerDoobEigenvalue rate)
    (measurable_kernelNormalizer Li (hh.comp measurable_liveYProjection)) hH
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate)
    (F.actualTwoRegularInteriorUpperKernel_zero hlu hNull Lb hb R)
    (F.actualTwoRegularInteriorUpperKernel_add hlu hNull Lb hb R)
    (F.actualTwoRegularUnequalNormalizer_eigen hlu hNull Lb hb R G hc rate h hh hEigen)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
