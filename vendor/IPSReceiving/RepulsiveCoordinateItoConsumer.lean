import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion
import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform
import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
import MatrixBougerol.ContinuousLocalItoLocality
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The canonical Brownian integral through an interior C² coordinate
change with a locally integrable Lebesgue drift. The drift may be
singular at the initial configuration, as in (25). -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
open scoped NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (F : Filtration ℝ≥0 mΩ) (hWa : StronglyAdapted F W)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω-W s ω) inferInstance) (F s) μ)
    {Z a K : ℝ≥0 → Ω → ℝ} (hZa : StronglyAdapted F Z)
    (hZc : ∀ᵐ ω ∂μ, Continuous (Z · ω))
    (ha : ∀ᵐ ω ∂μ, ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted F K) (hKc : ∀ᵐ ω ∂μ, Continuous (K · ω))
    (hEq : ∀ t, (fun ω => Z t ω - Z 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ), a r.toNNReal ω) =ᵐ[μ]
      continuousLocalIto hW F hWa hind K hKa hKc t)

include hZa hZc ha hEq in
private theorem unregulated_canonical_ito_C2 (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    let L (t : ℝ≥0) (ω : Ω) := deriv g (Z t ω) * K t ω
    ∃ (hLa : StronglyAdapted F L) (hLc : ∀ᵐ ω ∂μ, Continuous (L · ω)),
      ∀ᵐ ω ∂μ, ∀ T, g (Z T ω) - g (Z 0 ω) =
        continuousLocalIto hW F hWa hind L hLa hLc T ω +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv g (Z r.toNNReal ω) * a r.toNNReal ω) +
          (1/2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 g (Z r.toNNReal ω) * K r.toNNReal ω^2 := by
  intro L
  let k (_ : Ω) : StieltjesFunction ℝ≥0 := 0
  have hk (ω : Ω) (t : ℝ≥0) : k ω t = 0 := rfl
  have hkc : ∀ᵐ ω ∂μ, Continuous (k ω) := Eventually.of_forall fun _ => continuous_const
  have hk0 : ∀ᵐ ω ∂μ, k ω 0 = 0 := Eventually.of_forall fun ω => hk ω 0
  have hka : StronglyAdapted F (fun t ω => k ω t-k ω t) := fun t => by
    simp only [hk,sub_self]
    exact stronglyMeasurable_const
  have hEq' (t : ℝ≥0) : (fun ω => Z t ω - Z 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), a r.toNNReal ω) -
      (k ω t-k ω t)) =ᵐ[μ] continuousLocalIto hW F hWa hind K hKa hKc t := by
    simpa only [hk,sub_self,sub_zero] using hEq t
  obtain ⟨J,hJa,hJc,hJSpec,hIto⟩ := scalar_ito_C2_finiteVariation_continuous hW F hWa hind
    Z a K hZa hZc ha hKa hKc k k hkc hkc hk0 hk0 hka hEq' g hg
  have hDg : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
  have hLa : StronglyAdapted F L := fun t => (hDg.comp_stronglyMeasurable (hZa t)).mul (hKa t)
  have hLc : ∀ᵐ ω ∂μ, Continuous (L · ω) := by
    filter_upwards [hZc,hKc] with ω hZ hK
    exact (hDg.comp hZ).mul hK
  refine ⟨hLa,hLc,?_⟩
  have hJ := scalar_canonicalLocalItoSpec_eq hW F hWa hind L J hLa hLc ⟨hJa,hJc,hJSpec⟩
  filter_upwards [hJ,hIto] with ω he hh T
  simpa only [sub_self,add_zero,he T] using hh T

include hZa hZc ha hEq in
/-- Itô's coordinate formula on the carrier, with the canonical stochastic
integral on each side and ordinary integrable drift. Both identities hold on
one event for all horizons. -/
theorem canonical_ito_C2On_of_interior {I : Set ℝ} (hI : IsOpen I) (hConn : OrdConnected I)
    {c : ℝ} (hc : c ∈ I) (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I)
    (hInside : ∀ᵐ ω ∂μ, ∀ t, Z t ω ∈ I)
    {L d : ℝ≥0 → Ω → ℝ} (hLa : StronglyAdapted F L) (hLc : ∀ᵐ ω ∂μ, Continuous (L · ω))
    (hNoise : ∀ᵐ ω ∂μ, ∀ t, L t ω = deriv g (Z t ω) * K t ω)
    (hDrift : ∀ᵐ ω ∂μ, ∀ t, d t ω = deriv g (Z t ω) * a t ω +
      (1/2 : ℝ) * iteratedDeriv 2 g (Z t ω) * (K t ω)^2) :
    ∀ᵐ ω ∂μ, ∀ T, g (Z T ω)-g (Z 0 ω) = continuousLocalIto hW F hWa hind L hLa hLc T ω +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), d r.toNNReal ω := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion hI hConn hc
  have hExt (n : ℕ) := exists_scalar_C2_segment_extension hI hg
    ((E.lower_initial n).le.trans (E.upper_initial n).le) (E.inside n)
  choose f hf _ _ hExt using hExt
  have hi (n : ℕ) := unregulated_canonical_ito_C2 hW F hWa hind hZa hZc ha hKa hKc hEq (f n) (hf n)
  choose hFnA hFnC hFn using hi
  have hLoc (n : ℕ) := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hW F hWa hind L (fun t ω => deriv (f n) (Z t ω) * K t ω) hLa (hFnA n) hLc (hFnC n)
  filter_upwards [hInside,hZc,ha,hKc,hNoise,hDrift,ae_all_iff.mpr hFn,ae_all_iff.mpr hLoc]
    with ω hIn hZ hA hK hL hD hFormula hLocality
  intro T
  let img := (fun t => Z t ω) '' Icc 0 T
  have hC : IsCompact img := isCompact_Icc.image hZ
  have hNE : img.Nonempty := ⟨Z 0 ω,0,⟨le_rfl,zero_le⟩,rfl⟩
  obtain ⟨l,hl⟩ := hC.exists_isLeast hNE
  obtain ⟨u,hu⟩ := hC.exists_isGreatest hNE
  have hSub : img ⊆ I := by
    rintro _ ⟨t,_,rfl⟩
    exact hIn t
  obtain ⟨m,hm⟩ := E.covers l (hSub hl.1)
  obtain ⟨n,hn⟩ := E.covers u (hSub hu.1)
  let p := max m n
  have hRange (t : ℝ≥0) (ht : t ≤ T) : Z t ω ∈ Icc (E.lower p) (E.upper p) := by
    have hx : Z t ω ∈ img := ⟨t,⟨zero_le,ht⟩,rfl⟩
    exact ⟨(E.lower_antitone (le_max_left m n)).trans (hm.1.le.trans (hl.2 hx)),
      (hu.2 hx).trans (hn.2.le.trans (E.upper_monotone (le_max_right m n)))⟩
  have hJet (t : ℝ≥0) (ht : t ≤ T) := hExt p _ (hRange t ht)
  have hJ := hLocality p T (fun t ht => (hL t).trans (by rw [(hJet t ht).deriv_eq])) T le_rfl
  have f₁ : Continuous (fun r : ℝ => deriv (f p) (Z r.toNNReal ω)) := by
    have hd : Continuous (deriv (f p)) := by
      simpa only [iteratedDeriv_one] using (hf p).continuous_iteratedDeriv 1 (by norm_num)
    exact hd.comp (hZ.comp continuous_real_toNNReal)
  have f₂ : Continuous (fun r : ℝ => iteratedDeriv 2 (f p) (Z r.toNNReal ω) * K r.toNNReal ω^2) :=
    (((hf p).continuous_iteratedDeriv' 2).comp (hZ.comp continuous_real_toNNReal)).mul
      ((hK.comp continuous_real_toNNReal).pow 2)
  have hAint : IntegrableOn (fun r : ℝ => a r.toNNReal ω) (Ioc 0 ↑T) volume := (hA 0 ↑T).1
  have hFirst : IntegrableOn (fun r : ℝ => deriv (f p) (Z r.toNNReal ω) * a r.toNNReal ω) (Ioc 0 ↑T) volume := by
    simpa only [mul_comm] using hAint.mul_continuousOn_of_subset f₁.continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hSecond : IntegrableOn (fun r : ℝ => iteratedDeriv 2 (f p) (Z r.toNNReal ω) * K r.toNNReal ω^2)
      (Ioc 0 ↑T) volume := f₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hSplit :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), d r.toNNReal ω) =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (f p) (Z r.toNNReal ω) * a r.toNNReal ω) +
          (1/2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 (f p) (Z r.toNNReal ω) * K r.toNNReal ω^2 := by
    rw [← integral_const_mul,← integral_add hFirst (hSecond.const_mul (1/2 : ℝ))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hb := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hD,(hJet _ hb).deriv_eq,(hJet _ hb).iteratedDeriv_eq 2]
    ring
  have hF := hFormula p T
  rw [(hJet T le_rfl).self_of_nhds,(hJet 0 zero_le).self_of_nhds,← hJ] at hF
  rw [hSplit]
  linarith only [hF]

end Ito

#print axioms canonical_ito_C2On_of_interior

end ExactSolIPS
