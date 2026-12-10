module

public import InfiniteDyson.FiniteDysonChamberProcess
public import InfiniteDyson.FiniteDysonGaussianTerminal

/-! The finite strong solution at `β = 2` has the Gaussian Vandermonde
transitions. The backward test uses the actual kernel, in the filtration of
the given solution. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions InterlacingDiffusions.Analysis
open scoped NNReal Topology BigOperators CompactlySupported

namespace InfiniteDyson

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω}
    {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

theorem FiniteDysonSolution.condExp_gaussianDyson_of_boundary_trace
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {s T : Time} (hsT : s < T)
    (f : C_c((Fin n → ℝ), ℝ))
    (htrace : ∀ y ∈ strictChamber n, Tendsto (uncurry (finiteGaussianBackward f))
      (𝓝[finiteDysonPositiveDomain n] (0, y)) (𝓝 (f y))) :
    P[(fun ω => f (finiteChamberProcess X e T ω).val) | ℱ s] =ᵐ[P]
      fun ω => ∫ y, f y.val ∂gaussianDyson n (T - s) (finiteChamberProcess X e s ω) := by
  let U := Iio (T : ℝ) ×ˢ strictChamber n
  let f₀ (r : ℝ) (y : Fin n → ℝ) := finiteGaussianBackward f ((T : ℝ) - r) y
  let F := extendBackwardTest U f₀
  let K := finiteGaussianBackwardJets f
  let J₀ := reverseChamberTimeJets K (T : ℝ)
  have hU : IsOpen U := isOpen_Iio.prod (isOpen_strictChamber n)
  have hF := extendBackwardTest_eqOn (U := U) f₀
  let J := J₀.congr hU hF
  have hgen : ∀ r y, (r, y) ∈ U → finiteDysonBackwardGenerator J 2 r y = 0 := by
    intro r y hy
    change finiteDysonBackwardGenerator J₀ 2 r y = 0
    apply reverseChamberTimeJets_generator K _ _ ?_ hy
    intro v z hz
    have ht := finiteGaussianBackwardJets_generator f hz.1 hz.2
    change K.time v z = (∑ i, (∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) *
      K.partial i v z) + (1 / 2 : ℝ) * ∑ i, K.secondPartial i i v z at ht
    rw [ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hsum : (∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) =
        finiteVectorDrift z i := by
      rw [finiteVectorDrift, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    rw [hsum, show (2 : ℝ) / 2 = 1 by norm_num, one_mul]
    exact mul_comm _ _
  let D : ℝ≥0 := ‖f.toBoundedContinuousFunction‖₊
  have hbound : ∀ p ∈ U, ‖uncurry F p‖ ≤ (D : ℝ) := by
    intro p hp
    rw [← hF hp, Real.norm_eq_abs]
    exact finiteGaussianBackward_abs_le f (sub_pos.mpr hp.1) hp.2
  have hgbound : ∀ y ∈ strictChamber n, ‖f y‖ ≤ (D : ℝ) := by
    intro y _
    exact f.toBoundedContinuousFunction.norm_coe_le_norm y
  have hterminal (y : Fin n → ℝ) (hy : y ∈ strictChamber n) :
      Tendsto (uncurry F) (𝓝[U] ((T : ℝ), y)) (𝓝 (f y)) := by
    let R : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => ((T : ℝ) - p.1, p.2)
    have hR : Continuous R := (continuous_const.sub continuous_fst).prodMk continuous_snd
    have hRval : R ((T : ℝ), y) = (0, y) := by simp [R]
    have hRlimit : Tendsto R (𝓝[U] ((T : ℝ), y)) (𝓝[finiteDysonPositiveDomain n] (0,y)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hRval ▸ hR.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := U) (a := ((T : ℝ),y))] with p hp
      exact ⟨sub_pos.mpr hp.1, hp.2⟩
    exact ((htrace y hy).comp hRlimit).congr' (hF.eventuallyEq_nhdsWithin)
  have hcond := hX.condExp_chamber_backward_terminal hB e hsT J
    (measurable_extendBackwardTest hU J₀.continuous_value) f.continuous.measurable
    hgen D hbound hgbound hterminal
  have hstate := hX.ae_finiteChamberProcess_val e
  refine (condExp_congr_ae (hstate.mono fun ω hω => congrArg f (hω T))).trans ?_
  filter_upwards [hcond, hstate] with ω hω hyω
  refine hω.trans ?_
  have hs : (s : ℝ) < (T : ℝ) := by exact_mod_cast hsT
  have hy : (fun i => X (e i) s ω) ∈ strictChamber n := hyω s ▸ (finiteChamberProcess X e s ω).2
  have hp : ((s : ℝ), fun i => X (e i) s ω) ∈ U := ⟨hs, hy⟩
  have he := finiteGaussianBackward_eq_integral_gaussianDyson f
    (tsub_pos_of_lt hsT).ne' (finiteChamberProcess X e s ω)
  rw [NNReal.coe_sub hsT.le, hyω s] at he
  exact (hF hp).symm.trans he

/-- At `β = 2`, the actual finite strong dynamics have the Gaussian
Vandermonde transition measures in the original Brownian filtration. -/
theorem FiniteDysonSolution.hasGaussianDysonTransitions
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) : HasGaussianDysonTransitions P ℱ (finiteChamberProcess X e) := by
  apply hasGaussianDysonTransitions_of_compact_tests (hX.adapted_finiteChamberProcess e)
  intro s T hsT f
  exact hX.condExp_gaussianDyson_of_boundary_trace hB e hsT f fun y hy =>
    tendsto_finiteGaussianBackward_zero f hy

end InfiniteDyson
