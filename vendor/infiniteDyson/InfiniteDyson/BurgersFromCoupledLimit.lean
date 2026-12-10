module

public import InfiniteDyson.BurgersLocalMartingale
public import InfiniteDyson.StieltjesCommonStops
public import InfiniteDyson.StieltjesStoppedMoments

/-! The original-filtration passage in Proposition 8.24 of Assiotis–Li,
arXiv:2609.26386v1, from the supplied regular particle solution and coupled limit. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β γ : ℝ}
  {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω}

/-- The same original-filtration stopping sequence localizes all the finite
noises and both finite compensators for each spectral pair. The finite
numerical caps are produced from the coupled limit. -/
theorem commonBurgersLocalization_of_coupledLimit (hB : BrownianFamily P F B)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ) : CommonBurgersLocalization P F β a XN := by
  intro z hz w hw
  let η := min z.im w.im
  have hη : 0 < η := lt_min hz hw
  have hzη : η ≤ z.im := min_le_left _ _
  have hwη : η ≤ w.im := min_le_right _ _
  let τ := stieltjesCommonStop (fun N => (a N).labels) XN z w
  have hτ (k : ℕ) : IsStoppingTime F (τ k) := stieltjesCommonStop_isStoppingTime hXN hz hw k
  have htop : ∀ᵐ ω ∂P, Tendsto (fun k => τ k ω) atTop (𝓝 ⊤) :=
    ae_stieltjesCommonStop_tendsto_top hXN hlim hz hw
  refine ⟨τ, hτ, htop.mono (fun ω hω => ⟨stieltjesCommonStop_mono _ _ _ _ ω, hω⟩), ?_⟩
  intro k t
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let Cext := stieltjesMomentCap η R t Complex.reCLM + stieltjesMomentCap η R t Complex.imCLM
  have hfinite : Cext ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨stieltjesMomentCap_ne_top _ _ _ _, stieltjesMomentCap_ne_top _ _ _ _⟩
  let C := Cext.toNNReal
  have hC : (C : ℝ≥0∞) = Cext := ENNReal.coe_toNNReal hfinite
  let D : ℝ≥0 := ⟨η⁻¹ ^ 3 * R * (t : ℝ), by positivity⟩
  have hb := ae_finiteStieltjes_le_commonStop_level hXN hlim hz hw
  have hD := ae_stopped_finiteIntegratedCovariance_le_commonStop hXN hlim hη hzη hwη
  refine ⟨C, C, D, D, ?_, ?_, ?_, ?_⟩
  · intro N
    rw [hC]
    exact (hXN N).stopped_finiteProgressiveBurgersNoise_eLpNorm_four_le hB hη hR hzη
      (τ k) (hτ k) t (hb.mono fun ω hω s hs _ hτs => (hω k N s hs hτs).1) t le_rfl
  · intro N
    rw [hC]
    exact (hXN N).stopped_finiteProgressiveBurgersNoise_eLpNorm_four_le hB hη hR hwη
      (τ k) (hτ k) t (hb.mono fun ω hω s hs _ hτs => (hω k N s hs hτs).2) t le_rfl
  · exact fun N => hD.mono fun ω hω => (hω k N t).1
  · exact fun N => hD.mono fun ω hω => (hω k N t).2

/-- Exact `BurgersEquation` on a version of the supplied regular solution
under the coupled limit. The common stops, moment bounds, and both
brackets are derived. No additional localization hypothesis is required. -/
theorem RegularDysonSolution.exists_burgersEquation_of_coupledLimit
    {κ ρ p : ℝ} {x₀ : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X)
    (hStrong : StrongFor P B X) (hp : 0 ≤ p)
    (h₀ : RegularGaps κ ρ p (realGaps x₀))
    (hB : BrownianFamily P F B)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ Y : Particles Ω, ∃ U : Time → Ω → ℂ → ℂ,
      RegularDysonSolution P F B β κ ρ p γ x₀ Y ∧ StrongFor P B Y ∧
      (∀ᵐ ω ∂P, ∀ i t, Y i t ω = X i t ω) ∧
      CoupledLimit P a XN Y γ ∧ BurgersEquation P F β γ Y U :=
  hX.exists_burgersEquation_of_common_stopped_fourth_moments hStrong hp h₀ hB hXN hlim hκ hρ
    (commonBurgersLocalization_of_coupledLimit hB hXN hlim)

end
end InfiniteDyson
