import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks
import InterlacingDiffusions.BrownianLink

                                                                
                                                                           

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal BigOperators

namespace ExactSolIPS.Reuse

variable {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ}

                                                                           
                                                                                  
def section6VandermondeWeight (a b : ℝ → ℝ) (c k : ℝ)
    (y : interiorStrictChamber I n) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde y.val / ∏ i, scalarScaleDensity a b c k (y.val i))

theorem measurable_section6VandermondeWeight
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) :
    Measurable (section6VandermondeWeight (I := I) (n := n) a b c k) := by
  unfold section6VandermondeWeight
  apply ENNReal.measurable_ofReal.comp
  apply (continuous_vandermonde.measurable.comp measurable_subtype_coe).div
  apply Finset.measurable_fun_prod
  intro i _
  exact ((R.scaleDensity_continuousOn hc k).comp_continuous
    ((continuous_apply i).comp continuous_subtype_val) (fun y => y.property.2 i)).measurable

private theorem section6VandermondeFibreNormalizer_and_lowerLink_apply
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (x : interiorStrictChamber I (n + 1)) :
    gtFibreNormalizer R c k (section6VandermondeWeight a b c k) x =
      ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) ∧
    Measure.map Subtype.val (gtLowerLink R c k (section6VandermondeWeight a b c k) x) =
      brownianMeasure x.val := by
  obtain ⟨gbar, _, ha, hInt, hLink⟩ := gtFibreNormalizer_and_lowerLink_eq_density R c k hc hk
    (section6VandermondeWeight (n := n) a b c k) (measurable_section6VandermondeWeight R hc)
  have hCancel :
      (fun y : Fin n → ℝ => ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar y)
        =ᵐ[volume.restrict (fibre x.val)] (fun y => ENNReal.ofReal (vandermonde y)) := by
    rw [← restrict_physicalLiveYFibre_unequal_eq R x]
    filter_upwards [ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen
      (isClosed_unequalInterlacing n) x)] with y hy
    have hyI : y ∈ interiorStrictChamber I n := ⟨hy.2.1, hy.2.2.2⟩
    let Y : interiorStrictChamber I n := ⟨y, hyI⟩
    have hprod : 0 < ∏ i : Fin n, scalarScaleDensity a b c k (y i) :=
      Finset.prod_pos (fun i _ => scalarScaleDensity_pos a b c hk (y i))
    change ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar Y.val = _
    rw [ha Y]
    change ENNReal.ofReal _ * ENNReal.ofReal (vandermonde y / _) = _
    rw [← ENNReal.ofReal_mul hprod.le, mul_div_cancel₀ _ hprod.ne']
  have hx : StrictMono x.val := x.property.1
  have hNorm : gtFibreNormalizer R c k (section6VandermondeWeight a b c k) x =
      ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) := by
    rw [hInt x, lintegral_congr_ae hCancel, ← weightedNormalizer_brownian x.val hx]
    simp only [weightedNormalizer, Finset.prod_const_one, one_mul]
  refine ⟨hNorm, ?_⟩
  rw [hLink x, hNorm, brownianMeasure]
  apply withDensity_congr_ae
  filter_upwards [hCancel] with y hy
  rw [show ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar y =
    ENNReal.ofReal (vandermonde y) from hy]
  rw [← ENNReal.ofReal_div_of_pos (div_pos (vandermonde_pos hx) (by positivity))]
  congr 1
  simp [brownianDensity, div_div_eq_mul_div, mul_comm]

theorem section6VandermondeFibreNormalizer
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (x : interiorStrictChamber I (n + 1)) :
    gtFibreNormalizer R c k (section6VandermondeWeight a b c k) x =
      ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) :=
  (section6VandermondeFibreNormalizer_and_lowerLink_apply R hc hk x).1

/-- The physical lower measure has the universal Vandermonde ratio on the
weak interlacing box. Colliding terminal rows are Lebesgue null. -/
theorem section6VandermondeLowerLink_apply
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (x : interiorStrictChamber I (n + 1)) :
    Measure.map Subtype.val (gtLowerLink R c k (section6VandermondeWeight a b c k) x) =
      brownianMeasure x.val :=
  (section6VandermondeFibreNormalizer_and_lowerLink_apply R hc hk x).2

theorem section6VandermondeLowerLink_isMarkov
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    IsMarkovKernel (gtLowerLink (n := n) R c k (section6VandermondeWeight a b c k)) := by
  apply gtLowerLink_isMarkov R c k _ (measurable_section6VandermondeWeight R hc)
  intro x
  rw [section6VandermondeFibreNormalizer R hc hk]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos (vandermonde_pos x.property.1) (by positivity)),
    ENNReal.ofReal_lt_top⟩

end ExactSolIPS.Reuse
