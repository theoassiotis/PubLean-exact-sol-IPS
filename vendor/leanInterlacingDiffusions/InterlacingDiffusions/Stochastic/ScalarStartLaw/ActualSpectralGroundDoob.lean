module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralGroundState
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
import InterlacingDiffusions.Kernel.IndependentTilt
import Mathlib.Tactic

/-! The conservative Doob semigroup from the actual ground function
has the Lebesgue transition density displayed after equation (41). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "L" => actualFellerKMKernel F R hNull hc hk
local notation "Doob" => actualFellerKMDoobKernel F R hNull hc hk

/-- A positive real weight gives the literal Lebesgue density of the
physical Karlin–McGregor Doob row via the original transition law. -/
theorem actualFellerKMDoobKernel_map_weighted_density {n : ℕ}
    (H : (Fin n → ℝ) → ℝ) (hHM : Measurable H)
    (hH : ∀ x ∈ interiorStrictChamber I n, 0 < H x)
    (rate : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (x : interiorStrictChamber I n) :
    let h (y : interiorStrictChamber I n) := ENNReal.ofReal (H y.val)
    Measure.map Subtype.val (Doob t (fellerDoobEigenvalue rate t) h x) =
      (volume.restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-rate*(t : ℝ)) * H y/H x.val *
          determinantKernel (p t) x.val y)) := by
  let h (y : interiorStrictChamber I n) := ENNReal.ofReal (H y.val)
  let v (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-rate*(t : ℝ)) * H y/H x.val)
  have hh : Measurable h := hHM.ennreal_ofReal.comp measurable_subtype_coe
  have hv : Measurable v := ((measurable_const.mul hHM).div_const _).ennreal_ofReal
  have hEq : (fun y : interiorStrictChamber I n =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h y / h x) = v ∘ Subtype.val := by
    funext y
    change ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * ENNReal.ofReal (H y.val) /
      ENNReal.ofReal (H x.val) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_div_of_pos (hH x.val x.property)]
    rfl
  obtain ⟨hD,hPhysical⟩ := actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x
  change Measure.map Subtype.val (Doob t (fellerDoobEigenvalue rate t) h x) = _
  rw [actualFellerKMDoobKernel_apply F R hNull hc hk t rate h hh,
    hEq,map_withDensity_observable _ _ _ measurable_subtype_coe hv,hPhysical,
    ← withDensity_mul _ hD hv]
  apply withDensity_congr_ae
  have hSupport : ∀ᵐ y ∂(volume.restrict (interiorStrictChamber I n)),
      y ∈ interiorStrictChamber I n :=
    ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  filter_upwards [hSupport] with y hy
  let w := Real.exp (-rate*(t : ℝ)) * H y/H x.val
  have hw : 0 ≤ w := (div_pos (mul_pos (Real.exp_pos _) (hH y hy)) (hH x.val x.property)).le
  change ENNReal.ofReal (determinantKernel (p t) x.val y) * ENNReal.ofReal w =
    ENNReal.ofReal (w*determinantKernel (p t) x.val y)
  rw [mul_comm,← ENNReal.ofReal_mul hw]

set_option maxHeartbeats 1200000 in
/-- The actual first spectral determinant yields a conservative Doob
semigroup. Its density is the original Karlin–McGregor determinant
times the exponential and determinant ratio from the paper. -/
theorem actualFellerKMDoobKernel_spectral_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let D := interiorStrictChamber I n
      let H := spectralDeterminant (fun i : Fin n => φ i.val)
      let S := ∑ i : Fin n, lam i.val
      let h (y : D) := ENNReal.ofReal (s*H y.val)
      let Dh (t : ℝ≥0) := Doob t (fellerDoobEigenvalue (-S) t) h
      Measurable h ∧ (∀ x : D, 0 < h x ∧ h x < ∞) ∧
      Dh 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Dh t)) ∧
      (∀ u v, Dh (u+v) = Dh v ∘ₖ Dh u) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ x : D,
        Measure.map Subtype.val (Dh t x) =
          (volume.restrict D).withDensity (fun y => ENNReal.ofReal
            (Real.exp (S*(t : ℝ)) * (H y/H x.val)*determinantKernel (p t) x.val y)) := by
  let D := interiorStrictChamber I n
  let H := spectralDeterminant (fun i : Fin n => φ i.val)
  let S := ∑ i : Fin n, lam i.val
  obtain ⟨s,hs,hL2,hPos,_,hTyped,_⟩ := actualLifetimeSpectralDeterminant_is_ground_state F R
    hNull hc hk e φ lam hlam hφ hRep hEigen (n := n)
  let h (y : D) := ENNReal.ofReal (s*H y.val)
  let ψ (j : ℕ) := I.indicator (φ j)
  let H' (y : Fin n → ℝ) := s*spectralDeterminant (fun i : Fin n => ψ i.val) y
  obtain ⟨hψM,_,_⟩ := scalarSpectralRepresentatives_indicator_contract R e φ hφ hRep
  have hM : Measurable H' := measurable_const.mul
    (measurable_spectralDeterminant (fun i : Fin n => ψ i.val) (fun i => hψM i.val))
  have hEq (y : Fin n → ℝ) (hy : y ∈ D) : H' y = s*H y := by
    change s*spectralDeterminant (fun i : Fin n => ψ i.val) y = s*H y
    congr 1
    unfold H spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  have hh : Measurable h := by
    have he : h = fun y : D => ENNReal.ofReal (H' y.val) := by
      funext y
      rw [hEq y.val y.property]
    rw [he]
    exact hM.ennreal_ofReal.comp measurable_subtype_coe
  have hPosFin (y : D) : 0 < h y ∧ h y < ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (hPos y.val y.property),ENNReal.ofReal_lt_top⟩
  let η := fellerDoobEigenvalue (-S)
  have hE (t : ℝ≥0) (y : D) : ∫⁻ z : D, h z ∂L t y = η t*h y := by
    have hT := hTyped t y
    change (∫⁻ z : D, ENNReal.ofReal (s*H z.val) ∂L t y) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hT.1 (ae_of_all _ (fun z : D => (hPos z.val z.property).le)),
      hT.2]
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  obtain ⟨h0,hMarkov,hAdd⟩ := actualFellerKMDoobKernel_semigroup F R hNull hc hk η h hh hPosFin
    (fellerDoobEigenvalue_pos_finite (-S)) (fellerDoobEigenvalue_zero (-S))
    (fellerDoobEigenvalue_add (-S)) hE
  refine ⟨s,hs,hh,hPosFin,h0,hMarkov,hAdd,?_⟩
  intro t ht x
  have hpos' (y : Fin n → ℝ) (hy : y ∈ D) : 0 < H' y := by
    rw [hEq y hy]
    exact hPos y hy
  have hDens := actualFellerKMDoobKernel_map_weighted_density F R hNull hc hk H' hM hpos' (-S) t ht x
  have hWeights : (fun y : D => ENNReal.ofReal (H' y.val)) = h := by
    funext y
    rw [hEq y.val y.property]
  rw [hWeights] at hDens
  rw [hDens]
  apply withDensity_congr_ae
  have hSupport : ∀ᵐ y ∂(volume.restrict D), y ∈ D :=
    ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  filter_upwards [hSupport] with y hy
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  simp only [neg_neg,hEq _ hy,hEq _ x.property]
  congr 1
  change Real.exp (S*(t : ℝ)) * (s*H y)/(s*H x.val) * determinantKernel (p t) x.val y =
    Real.exp (S*(t : ℝ)) * (H y/H x.val) * determinantKernel (p t) x.val y
  rw [mul_div_assoc,mul_div_mul_left _ _ hs0]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
