module

public import ExactSolIPS.NewtonEntranceContour
public import ExactSolIPS.ContourCauchy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
/-- A fixed contour integral depends continuously on its vector of pole
locations as long as all locations stay off the compact trace. -/
theorem continuousAt_contourIntegral_nodeProduct {n : ℕ} (γ : Contour) (F : ℂ → ℂ)
    (hF : ContinuousOn F (γ.path '' Icc 0 1)) (x : Fin n → ℂ)
    (hx : ∀ i, x i ∉ γ.path '' Icc 0 1) :
    ContinuousAt (fun a : Fin n → ℂ =>
      contourIntegral γ (fun z => F z / ∏ j : Fin n, (z-a j)) / contourNormalization) x := by
  let T := γ.path '' Icc 0 1
  have hT : IsCompact T := isCompact_Icc.image_of_continuousOn γ.continuous
  let U := {a : Fin n → ℂ | ∀ j, a j ∉ T}
  have hU : IsOpen U := by
    change IsOpen {a : Fin n → ℂ | ∀ j, a j ∈ Tᶜ}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => hT.isClosed.isOpen_compl.preimage (continuous_apply j)
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU (show x ∈ U from hx)
  let G (a : Fin n → ℂ) (z : ℂ) := F z / ∏ j : Fin n, (z-a j)
  have hG : ContinuousOn (Function.uncurry G) (K ×ˢ T) := by
    refine (hF.comp continuous_snd.continuousOn (fun _ p => p.2)).div ?_ ?_
    · change ContinuousOn (fun p : (Fin n → ℂ) × ℂ => ∏ j : Fin n, (p.2-p.1 j)) _
      fun_prop
    · intro p hp
      exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr
        fun h => (hKU hp.1 j) (h ▸ hp.2)
  obtain ⟨B,hB⟩ := (hK.prod hT).exists_bound_of_continuousOn hG
  have hd : IntervalIntegrable (deriv γ.path) volume 0 1 := by
    simpa only [ContourIntegrable, mul_one] using
      contourIntegrable_of_continuousOn γ (fun _ => (1 : ℂ)) continuousOn_const
  apply ContinuousAt.div_const
  unfold contourIntegral
  have hK₀ : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
  have hIcc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun u => B * ‖deriv γ.path u‖)
  · filter_upwards [hK₀] with a ha
    have hC : ContinuousOn (G a) T := hG.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨ha,hz⟩)
    simpa only [G, uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      (contourIntegrable_of_continuousOn γ (G a) hC).aestronglyMeasurable
  · filter_upwards [hK₀] with a ha
    exact Eventually.of_forall fun u hu => by
      have hb := hB (a,γ.path u) ⟨ha,mem_image_of_mem _ (hIcc hu)⟩
      change ‖deriv γ.path u * G a (γ.path u)‖ ≤ _
      rw [norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · exact hd.norm.const_mul B
  · refine Eventually.of_forall fun u hu => ?_
    let z := γ.path u
    have hProd : Continuous (fun a : Fin n → ℂ => ∏ j : Fin n, (z-a j)) := by fun_prop
    have hNe : (∏ j : Fin n, (z-x j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun j _ => sub_ne_zero.mpr fun h => hx j (h ▸ mem_image_of_mem _ (hIcc hu))
    exact (continuousAt_const (y := deriv γ.path u)).mul
      ((continuousAt_const (y := F z)).div hProd.continuousAt hNe)

/-- For distinct nodes the contour expression is the barycentric divided
difference whenever the simple-pole Cauchy formula holds at those nodes. -/
theorem contourIntegral_nodeProduct_eq_complexNewtonEvaluation {n : ℕ}
    (γ : Contour) (F : ℂ → ℂ) (hF : ContinuousOn F (γ.path '' Icc 0 1))
    (x : Fin (n+1) → ℂ) (hd : Function.Injective x) (hx : ∀ j, x j ∉ γ.path '' Icc 0 1)
    (hC : ∀ j, contourIntegral γ (fun z => F z / (z-x j)) / contourNormalization = F (x j)) :
    contourIntegral γ (fun z => F z / ∏ j : Fin (n+1), (z-x j)) / contourNormalization =
      complexNewtonEvaluation x F := by
  classical
  let D (j : Fin (n+1)) := ∏ i ∈ Finset.univ.erase j, (x j-x i)
  let G (j : Fin (n+1)) (z : ℂ) := (F z / (z-x j)) * (D j)⁻¹
  have hPt (z : ℂ) (hz : z ∈ γ.path '' Icc 0 1) :
      F z / ∏ j : Fin (n+1), (z-x j) = ∑ j : Fin (n+1), G j z := by
    have hne (i : Fin (n+1)) : z ≠ x i := fun h => hx i (h ▸ hz)
    calc
      _ = F z * (1 / ∏ j : Fin (n+1), (z-x j)) := by ring
      _ = F z * ∑ j : Fin (n+1), (1 / (z-x j)) / D j := by
        rw [newton_simplePole_partialFractions x hd z hne]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold G
        ring
  have hInt (j : Fin (n+1)) : ContourIntegrable γ (G j) := by
    apply contourIntegrable_of_continuousOn γ
    have hDen : Continuous (fun z : ℂ => z-x j) := by fun_prop
    exact (hF.div hDen.continuousOn (fun z hz => sub_ne_zero.mpr
      fun h => hx j (h ▸ hz))).mul continuousOn_const
  have he : contourIntegral γ (fun z => F z / ∏ j : Fin (n+1), (z-x j)) =
      contourIntegral γ (fun z => ∑ j : Fin (n+1), G j z) :=
    contourIntegral_congr_path γ _ _ fun u hu => hPt _ (mem_image_of_mem _ hu)
  rw [he, contourIntegral_finsetSum γ Finset.univ G (fun j _ => hInt j), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change contourIntegral γ (G j) / contourNormalization = F (x j) / D j
  unfold G
  rw [contourIntegral_mul_const]
  calc
    _ = (contourIntegral γ (fun z => F z / (z-x j)) / contourNormalization) / D j := by ring
    _ = _ := by rw [hC j]

set_option maxHeartbeats 750000 in
/-- The confluent residues follow from local simple-pole Cauchy identities
by continuity of the actual parametrized integral and the real Newton limit.
No choices of residue expansions at repeated roots are needed. -/
theorem HasConfluentNewtonRows.prefixResidue_of_eventually_simplePole
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) {x : Fin N → ℝ} (hx : Direction.up.chamber I x)
    {times : Fin M → ℝ≥0} {F : Fin M → Fin N → ℝ → ℝ}
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (a : Fin M) (ha : 0 < times a) (y : ℝ) (hy : y ∈ I.carrier)
    (γ : Contour) (hγ : AdmissibleContour x (pC.region (times a) y) γ)
    (hLocal : ∀ j : Fin N, ∀ᶠ w : ℂ in 𝓝 (x j : ℂ),
      w ∉ γ.path '' Icc 0 1 ∧
      contourIntegral γ (fun z => pC.density (times a) z y / (z-w)) / contourNormalization =
        pC.density (times a) w y) (i : Fin N) :
    newtonPrefixPoleContour x γ (fun z => pC.density (times a) z y) i = (F a i y : ℂ) := by
  let l := 𝓝[{z | strictChamber I z}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  let d := fun z => pC.density (times a) z y
  let W (z : Fin N → ℝ) : Fin (i.val+1) → ℂ := fun j => (newtonPrefixNodes z i j : ℂ)
  let J (w : Fin (i.val+1) → ℂ) :=
    contourIntegral γ (fun z => d z / ∏ j : Fin (i.val+1), (z-w j)) / contourNormalization
  have ht : 0 < (times a : ℝ) := by exact_mod_cast ha
  have hC : ContinuousOn d (γ.path '' Icc 0 1) :=
    (pC.analytic (times a) ht y hy).2.continuousOn.mono (image_subset_iff.mpr hγ.1)
  have hWcont : Continuous W := by
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply _)
  have hW : Tendsto W l (𝓝 (W x)) := (hWcont.tendsto x).mono_left nhdsWithin_le_nhds
  have hJ := continuousAt_contourIntegral_nodeProduct γ d hC (W x)
    (fun j => (hγ.2.2.1 _).1)
  have hT : Tendsto (fun z => J (W z)) l (𝓝 (J (W x))) := hJ.tendsto.comp hW
  have hNear : ∀ᶠ z in l, ∀ j : Fin (i.val+1), W z j ∉ γ.path '' Icc 0 1 ∧
      contourIntegral γ (fun u => d u / (u-W z j)) / contourNormalization = d (W z j) := by
    apply eventually_all.mpr
    intro j
    exact ((continuous_apply j).tendsto (W x) |>.comp hW).eventually (hLocal _)
  have hStrict : ∀ᶠ z in l, strictChamber I z := self_mem_nhdsWithin
  have hMatch : (fun z => J (W z)) =ᶠ[l] fun z =>
      (newtonDividedDifferenceDensity p.density (times a) z i y : ℂ) := by
    filter_upwards [hNear,hStrict] with z hz hZ
    have hInj : Function.Injective (W z) := Complex.ofReal_injective.comp
      (hZ.2.injective.comp (Fin.castLE_injective _))
    have he := contourIntegral_nodeProduct_eq_complexNewtonEvaluation γ d hC (W z)
      hInj (fun j => (hz j).1) (fun j => (hz j).2)
    change J (W z) = _ at he
    rw [he, show W z = fun j => (newtonPrefixNodes z i j : ℂ) from rfl,
      complexNewtonEvaluation_eq_real_prefix]
    · exact (congrArg (fun u : ℝ => (u : ℂ))
        (newtonPrefixEvaluation_eq_truncated z i (fun u => p.density (times a) u y))).symm
    · exact fun j => (pC.restricts (times a) ht y hy _ (hZ.1 _)).2
  have hReal := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hF a i).2 y hy)
  have hP : newtonPrefixPoleContour x γ d i = J (W x) := by
    unfold newtonPrefixPoleContour J W
    simp_rw [newtonPrefixDenominator_eq_truncated]
  rw [hP]
  exact tendsto_nhds_unique (hT.congr' hMatch) hReal

/-- The arbitrary contour transfer needs only the simple-pole local Cauchy
identities. Integrability and all multiplicity limits follow from the
scalar and contour data. -/
theorem HasDeterminantalCorrelations.arbitraryContour_of_localCauchy
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} {P : Process Ω N} (pC : DensityExtension p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (F : Fin M → Fin N → ℝ → ℝ)
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hLocal : ∀ a y, y ∈ I.carrier → ∀ j : Fin N, ∀ᶠ w : ℂ in 𝓝 (x j : ℂ),
      w ∉ (γ a y).path '' Icc 0 1 ∧
      contourIntegral (γ a y) (fun z => pC.density (times a) z y / (z-w)) / contourNormalization =
        pC.density (times a) w y)
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  apply HasDeterminantalCorrelations.contourKernel_of_confluentNewton pC x times ht F γ hγ
    (fun a y hy => contourIntegrable_prefix_of_admissible pC (times a)
      (by exact_mod_cast hpos a) y hy x (γ a y) (hγ a y hy))
  · intro a y hy i
    exact hF.prefixResidue_of_eventually_simplePole pC hx a (hpos a) y hy (γ a y)
      (hγ a y hy) (hLocal a y hy) i
  · exact hNewton

/-- The corrected source formula for every admitted contour. Homological
Cauchy gives the local simple-pole identities, and the strict-to-weak Newton
limit handles all multiplicities simultaneously. -/
theorem HasDeterminantalCorrelations.admissibleContour_of_confluentNewton
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} {P : Process Ω N} (pC : DensityExtension p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (F : Fin M → Fin N → ℝ → ℝ)
    (hF : HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F)
    (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  apply HasDeterminantalCorrelations.arbitraryContour_of_localCauchy pC x hx times ht hpos F hF γ hγ
    ?_ hNewton
  intro a y hy j
  have ha : 0 < (times a : ℝ) := by exact_mod_cast hpos a
  have hA := pC.analytic (times a) ha y hy
  exact eventually_normalized_simplePole_of_admissible hA.1 hA.2 (γ a y) (hγ a y hy) j

end
end ExactSolIPS
