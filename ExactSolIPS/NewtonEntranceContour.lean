module

public import ExactSolIPS.NewtonEntranceKernel
public import ExactSolIPS.NewtonContourCorrelation
public import ExactSolIPS.ContourCalculus

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The exact arbitrary-contour residue contract at weak starts. Repeated
locations use the real confluent limits of the scalar Newton rows. -/
def HasConfluentNewtonPrefixResidueIdentities {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} (pC : DensityExtension p) (x : Fin N → ℝ)
    (times : Fin M → ℝ≥0) (γ : Fin M → ℝ → Contour) (F : Fin M → Fin N → ℝ → ℝ) : Prop :=
  ∀ a y, y ∈ I.carrier → ∀ i : Fin N,
    newtonPrefixPoleContour x (γ a y) (fun z => pC.density (times a) z y) i = (F a i y : ℂ)

/-- A common analytic circle realizes the real confluent row. The proof
compares the two limits along the same nontrivial strict-start filter. -/
theorem HasConfluentNewtonRows.positiveCircle_prefixResidue
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) {x : Fin N → ℝ} (hx : Direction.up.chamber I x)
    {times : Fin M → ℝ≥0} {F : Fin M → Fin N → ℝ → ℝ}
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (a : Fin M) (ha : 0 < times a) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hDisc : Metric.closedBall c R ⊆ pC.region (times a) y)
    (hNodes : ∀ j, (x j : ℂ) ∈ Metric.ball c R) (i : Fin N) :
    newtonPrefixPoleContour x (positiveCircleContour c R) (fun z => pC.density (times a) z y) i =
      (F a i y : ℂ) := by
  let l := 𝓝[{z | strictChamber I z}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  have hρ : ∀ᶠ z in l, strictChamber I z := self_mem_nhdsWithin
  have hcont : Continuous (fun z : Fin N → ℝ => newtonPrefixNodes z i) := by
    apply continuous_pi
    intro j
    exact continuous_apply _
  have hPre : Tendsto (fun z : Fin N → ℝ => newtonPrefixNodes z i) l
      (𝓝 (newtonPrefixNodes x i)) := (hcont.tendsto x).mono_left nhdsWithin_le_nhds
  have hT := pC.tendsto_newtonDividedDifferenceDensity (times a) (by exact_mod_cast ha) y hy
    c R hR hDisc (fun z : Fin N → ℝ => newtonPrefixNodes z i) (newtonPrefixNodes x i)
    (fun j => hNodes _) hPre
    (hρ.mono fun _ hz j => hz.1 _) (hρ.mono fun _ hz => hz.2.injective.comp (Fin.castLE_injective _))
  have hReal := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hF a i).2 y hy)
  have hReal' : Tendsto (fun z : Fin N → ℝ =>
      (newtonDividedDifferenceDensity p.density (times a)
        (newtonPrefixNodes z i) (Fin.last i.val) y : ℂ)) l (𝓝 (F a i y : ℂ)) := by
    apply hReal.congr'
    exact Eventually.of_forall fun z => congrArg (fun r : ℝ => (r : ℂ))
      (newtonPrefixEvaluation_eq_truncated z i (fun u => p.density (times a) u y))
  rw [newtonPrefixPoleContour_positiveCircle_eq_confluent]
  exact tendsto_nhds_unique hT hReal'

/-- The contour formula follows from weak-start real correlations
once the actual contour integrability and confluent residues are supplied. -/
theorem HasDeterminantalCorrelations.contourKernel_of_confluentNewton
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} {P : Process Ω N} (pC : DensityExtension p)
    (x : Fin N → ℝ) (times : Fin M → ℝ≥0) (ht : StrictMono times)
    (F : Fin M → Fin N → ℝ → ℝ) (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hInt : ∀ a y, y ∈ I.carrier → ∀ i : Fin N, ContourIntegrable (γ a y)
      (fun z => pC.density (times a) z y / newtonPrefixDenominator x i z))
    (hRes : HasConfluentNewtonPrefixResidueIdentities pC x times γ F)
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  apply hNewton.congr_on_carrier
  intro u v hu hv
  symm
  rw [contourKernel_newton_decomposition_real pC x (γ u.1 u.2)
    (times u.1) u.2 (times v.1) v.2 (pC.region (times u.1) u.2)
    (hγ u.1 u.2 hu) (hInt u.1 u.2 hu)]
  simp_rw [hRes u.1 u.2 hu]
  simp only [newtonSpaceTimeKernelWithRows,
    ite_eq_left (show u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier from ⟨hu,hv⟩)]
  have htime : ((times v.1 : ℝ) < (times u.1 : ℝ)) ↔ v.1 < u.1 := by
    exact_mod_cast ht.lt_iff_lt
  by_cases h : v.1 < u.1
  · simp only [htime.mpr h, ite_true, h, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul]
    ring
  · simp only [show ¬(times v.1 : ℝ) < (times u.1 : ℝ) from fun he => h (htime.mp he),
      ite_false, h, Complex.ofReal_sum, Complex.ofReal_mul, sub_zero, zero_add]

/-- The complete contour-correlation transfer on analytic circles through
all coincidence patterns. Neither a residue assertion nor differentiating
under the circle integral is an extra hypothesis in this instance. -/
theorem HasDeterminantalCorrelations.positiveCircleContour_of_confluentNewton
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} {P : Process Ω N} (pC : DensityExtension p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (F : Fin M → Fin N → ℝ → ℝ)
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (c : Fin M → ℝ → ℂ) (R : Fin M → ℝ → ℝ)
    (hR : ∀ a y, y ∈ I.carrier → 0 < R a y)
    (hDisc : ∀ a y, y ∈ I.carrier → Metric.closedBall (c a y) (R a y) ⊆ pC.region (times a) y)
    (hNodes : ∀ a y, y ∈ I.carrier → ∀ j, (x j : ℂ) ∈ Metric.ball (c a y) (R a y))
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (positiveCircleContour (c u.1 u.2) (R u.1 u.2))
        (times u.1) u.2 (times v.1) v.2) := by
  apply HasDeterminantalCorrelations.contourKernel_of_confluentNewton pC x times ht F
    (fun a y => positiveCircleContour (c a y) (R a y))
  · intro a y hy
    exact admissible_positiveCircleContour x _ _ _ (hR a y hy) (hDisc a y hy) (hNodes a y hy)
  · intro a y hy i
    apply contourIntegrable_prefix_positiveCircle x _ _ (hR a y hy) (hNodes a y hy)
    exact ((pC.analytic (times a) (by exact_mod_cast hpos a) y hy).2.continuousOn.mono
      (hDisc a y hy)).mono Metric.sphere_subset_closedBall
  · intro a y hy i
    exact hF.positiveCircle_prefixResidue pC hx a (hpos a) y hy _ _ (hR a y hy)
      (hDisc a y hy) (hNodes a y hy) i
  · exact hNewton

end
end ExactSolIPS
