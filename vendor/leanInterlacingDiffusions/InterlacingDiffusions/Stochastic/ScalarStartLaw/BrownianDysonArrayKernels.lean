module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelProposition31Source
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport

/-! The literal source compatibilities (33)–(34) for the whole-line
Brownian array. Every row uses the actual Gaussian Dyson semigroup. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open RandomInitialSourceBrownianBasis

/-- A fixed point of each strict chamber for the total observation map. -/
def brownianGTPoint (n : ℕ) : GTInteriorRow (univ : Set ℝ) n :=
  ⟨fun i => i.val,fun i j hij => by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij),
    fun _ => mem_univ _⟩

/-- Each row has zero drift, unit noise and only the moving walls. -/
def brownianGTCoefficients : MultilevelUpperCoefficients where
  σ := fun _ => Real.sqrt (2*fullLineBrownianA 0)
  b := fullLineBrownianB
  domain := univ
  eL := none
  eU := none
  ρ := fun r => r
  modulus := scalarLinearYWModulus
  K := 0
  noise_le := by intros; simp
  L := 0
  drift_lipschitz := (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  wall_order := by simp

def brownianGTRegularity : GTSourceRowRegularity (univ : Set ℝ) brownianGTCoefficients where
  a := fullLineBrownianA
  diffusion_eq := rfl
  regular := fullLineBrownianR
  domain_eq := by ext x; simp [brownianGTCoefficients,gtPhysicalInterval]
  left_wall := by simp [brownianGTCoefficients]
  right_wall := by simp [brownianGTCoefficients]
  left_of_interior := by simp [brownianGTCoefficients]
  right_of_interior := by simp [brownianGTCoefficients]
  c := 0
  c_mem := mem_univ _
  k := 1
  k_pos := one_pos
  v := 0
  v_mem := mem_univ _
  lower_inaccessible := fun _ => fullLineBrownian_lowerSigma
  upper_inaccessible := fun _ => fullLineBrownian_upperSigma

/-- The actual Dyson transition in the physical array carrier. -/
def brownianGTTransitions (n : ℕ) : MarkovTransitionFamily (GTInteriorRow (univ : Set ℝ) n) :=
  (gaussianDysonTransitions (n+1)).transport (fullLineBrownianChamberEquiv (n+1))

theorem brownianGTTransitions_kernel (n : ℕ) (s t : ℝ≥0)
    (x : GTInteriorRow (univ : Set ℝ) n) :
    ((brownianGTTransitions n).kernel s t x).map (fullLineBrownianChamberEquiv (n+1)) =
      gaussianDyson (n+1) (t-s) (fullLineBrownianChamberEquiv (n+1) x) := by
  let e := fullLineBrownianChamberEquiv (n+1)
  change (transportKernelBetween e e (gaussianDyson (n+1) (t-s)) x).map e = _
  rw [transportKernelBetween_apply,Measure.map_map e.measurable e.symm.measurable]
  simp [e]

/-- The original normalized Brownian Gibbs link for adjacent ranks. -/
def brownianGTLink (n : ℕ) :
    Kernel (GTInteriorRow (univ : Set ℝ) (n+1)) (GTInteriorRow (univ : Set ℝ) n) :=
  gtLowerLink fullLineBrownianR 0 1 (fullLineBrownianWeight (n+1))

instance brownianGTLink_markov (n : ℕ) : IsMarkovKernel (brownianGTLink n) :=
  gtLowerLink_isMarkov fullLineBrownianR 0 1 (fullLineBrownianWeight (n+1))
    (measurable_fullLineBrownianWeight (n+1)) fullLineBrownian_fibre_pos_fin

theorem brownianGTLink_apply (n : ℕ) (x : GTInteriorRow (univ : Set ℝ) (n+1)) :
    (brownianGTLink n x).map (fullLineBrownianChamberEquiv (n+1)) =
      brownianLiveKernel (n+1) (fullLineBrownianChamberEquiv (n+2) x) :=
  (fullLineBrownian_fibre x).2

private theorem gaussianDyson_rankOne (t : ℝ≥0) :
    gaussianDyson 1 t = gaussianKM 1 t := by
  have hW : chamberVandermonde 1 = fun _ => 1 := by
    funext x
    unfold chamberVandermonde vandermonde
    rw [Matrix.det_fin_one]
    simp [Matrix.vandermonde]
  rw [gaussianDyson,hW,hTransform,weightedKernel]
  simp

section ActualKernels

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion univ 0} {b : ℝ → ℝ}
  (F : LifetimeScalarKernelFamily fullLineBrownianA b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn fullLineBrownianA b univ)
  (hb : b = fullLineBrownianB)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {k : ℝ} (hk : 0 < k)

include hb in
theorem brownianGTTransitions_eq_actualDoob (n : ℕ) (s t : ℝ≥0)
    (h : GTInteriorRow (univ : Set ℝ) n → ℝ≥0∞) (hm : Measurable h)
    (hRatio : ∀ x y, h y / h x =
      fullLineBrownianWeight (n+1) y / fullLineBrownianWeight (n+1) x) :
    (brownianGTTransitions n).kernel s t =
      actualFellerKMDoobKernel F R hNull (mem_univ 0) hk (t-s) (fellerDoobEigenvalue 0 (t-s)) h := by
  ext1 x
  apply (fullLineBrownianChamberEquiv (n+1)).measurableEmbedding.map_injective
  rw [brownianGTTransitions_kernel]
  exact (fullLineBrownian_actualDoob_map F R hb hNull hk (t-s) h hm hRatio x).symm

include hb hNull hk in
theorem brownianGTTransitions_bottom (s t : ℝ≥0) :
    (brownianGTTransitions 0).kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)) := by
  rw [← actualFellerKMKernel_rankOne F R hNull (mem_univ 0) hk]
  ext1 x
  apply (fullLineBrownianChamberEquiv 1).measurableEmbedding.map_injective
  rw [brownianGTTransitions_kernel,gaussianDyson_rankOne]
  exact (fullLineBrownian_actualKM_map F R hb hNull hk (t-s) x).symm

end ActualKernels

section CanonicalAnalyticBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "hc" => (mem_univ (0 : ℝ))
local notation "sB" => scalarBrownian gaussianSequenceMeasure constructedBrownian
local notation "hSB" => scalar_isBrownian gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "sF" => scalarFiltration gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "hSa" => scalar_adapted gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "hSi" => scalar_indep_past gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "Fs" => canonicalKernelFamilies fullLineBrownianR hc

set_option maxHeartbeats 1800000 in
/-- The whole-line Brownian array satisfies both adjacent source
kernel equations using actual scalar families and the printed link. -/
def brownianGTAdjacentData (n : ℕ) :
    GTNonregularSourceData sB hSB sF hSa hSi (fun _ => brownianGTCoefficients)
      brownianGTTransitions brownianGTLink n brownianGTRegularity where
  left_inaccessible := rfl
  right_inaccessible := rfl
  charts := (Fs).exhaustion
  primal := (Fs).primal
  dual := (Fs).dual
  null_complete := hNull
  dualL := 0
  dual_drift_lipschitz := by
    change LipschitzOnWith 0 (fun r => deriv fullLineBrownianA r-fullLineBrownianB r) univ
    rw [fullLineBrownian_dualDrift]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  rate := 0
  lower_weight := fullLineBrownianWeight (n+1)
  lower_weight_measurable := measurable_fullLineBrownianWeight (n+1)
  lower_weight_pos_fin := fullLineBrownianWeight_pos_fin (n+1)
  lower_eigen := fullLineBrownian_actualKM_eigen (Fs).dual fullLineBrownianR.dual
    fullLineBrownian_dualDrift hNull (by norm_num [brownianGTRegularity,fullLineBrownianA])
  upper_normalizer_pos_fin := fullLineBrownian_fibre_pos_fin
  lower_kernel := fun s t _ => brownianGTTransitions_eq_actualDoob (Fs).dual fullLineBrownianR.dual
    fullLineBrownian_dualDrift hNull (by norm_num [brownianGTRegularity,fullLineBrownianA]) n s t
    (fullLineBrownianWeight (n+1)) (measurable_fullLineBrownianWeight (n+1)) (fun _ _ => rfl)
  upper_kernel := by
    intro s t _
    apply brownianGTTransitions_eq_actualDoob (Fs).primal fullLineBrownianR rfl hNull one_pos
    · change Measurable (gtFibreNormalizer fullLineBrownianR 0 1 (fullLineBrownianWeight (n+1)))
      let _ := physicalWeightedFibreKernel_isSFinite fullLineBrownianR.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed_ne_top (I := univ) (a := fullLineBrownianA) (b := fullLineBrownianB) (c := 0) (k := 1))
      apply measurable_kernelNormalizer
      exact (measurable_fullLineBrownianWeight (n+1)).comp measurable_liveYProjection
    · exact fullLineBrownian_fibre_ratio
  lower_link := rfl

theorem brownianGTAdjacent (n : ℕ) :
    GTLiteralSourceAdjacent (hB₀ := hSB) (hBa₀ := hSa) (hind₀ := hSi)
      brownianGTTransitions brownianGTLink (fun _ => brownianGTCoefficients) n brownianGTRegularity :=
  .nonregular (brownianGTAdjacentData n)

end CanonicalAnalyticBasis

end InterlacingDiffusions.Stochastic.ScalarStartLaw
