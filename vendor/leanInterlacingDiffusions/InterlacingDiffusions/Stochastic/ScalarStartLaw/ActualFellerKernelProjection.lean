module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerBlockKernel
public import InterlacingDiffusions.Kernel.Doob

/-! The literal unequal and equal block kernels project to the actual
dual collision-killed kernel and have subprobability rows. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "mhat" => scalarScaleDensity a b c k

section Unequal
variable {n : ℕ}

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "rank" => (fun (i : Fin (n+1)) (j : Fin n) => if i.val ≤ j.val then 1 else 0)

/-- The unequal block kernel with the source indicator and reference volume. -/
def actualUnequalFellerBlockKernel (t : ℝ≥0) : Kernel S S :=
  actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_unequalInterlacing n) t

local notation "Q" => actualUnequalFellerBlockKernel F G R hNull hc hk

theorem actualUnequalFellerBlockKernel_map_snd {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    Measure.map (fun u : S => u.val.2) (Q t z) = actualLifetimeRegularKMMeasure G R.dual hNull hc kd t z.val.2 := by
  rw [actualUnequalFellerBlockKernel, actualFellerBlockKernel_map_snd
    F G R hNull hc hk weak rank (isClosed_unequalInterlacing n) hv (Or.inl hl) hu ht z]
  have h := (actual_absorbedUnequalDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hl hu
    ht z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1).1
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using h

theorem actualUnequalFellerBlockKernel_subprobability {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (z : S) : Q t z univ ≤ 1 := by
  by_cases ht : 0 < t
  · have h := actualUnequalFellerBlockKernel_map_snd F G R hNull hc hk hv hl hu ht z
    have hm : Measurable (fun u : S => u.val.2) := measurable_snd.comp measurable_subtype_coe
    have hEq : (Measure.map (fun u : S => u.val.2) (Q t z)) univ = Q t z univ := by
      rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]
    rw [← hEq,h]
    exact (actualLifetimeRegularKMMeasure_properties G R.dual hNull hc kd z.val.2 z.property.2.2.2
      z.property.2.1.monotone t ht).1
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    have hz : actualUnequalFellerBlockKernel (n := n) F G R hNull hc hk 0 = Kernel.id :=
      actualFellerBlockKernel_zero F G R hNull hc hk weak rank (isClosed_unequalInterlacing n)
    rw [ht₀,hz,Kernel.id_apply]
    simp

theorem actualUnequalFellerBlockKernel_isFinite {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) : IsFiniteKernel (actualUnequalFellerBlockKernel (n := n) F G R hNull hc hk t) :=
  ⟨⟨1,ENNReal.one_lt_top,actualUnequalFellerBlockKernel_subprobability F G R hNull hc hk hv hl hu t⟩⟩

end Unequal

section Equal
variable {n : ℕ}

local notation "weak" => {z : (Fin n → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "rank" => (fun (i : Fin n) (j : Fin n) => if i.val < j.val then 1 else 0)

/-- The equal block kernel with the source indicator and reference volume. -/
def actualEqualFellerBlockKernel (t : ℝ≥0) : Kernel S S :=
  actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_equalInterlacing n) t

local notation "Q" => actualEqualFellerBlockKernel F G R hNull hc hk

theorem actualEqualFellerBlockKernel_map_snd {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    Measure.map (fun u : S => u.val.2) (Q t z) = actualLifetimeRegularKMMeasure G R.dual hNull hc kd t z.val.2 := by
  rw [actualEqualFellerBlockKernel, actualFellerBlockKernel_map_snd
    F G R hNull hc hk weak rank (isClosed_equalInterlacing n) hv (Or.inr hl) hu ht z]
  have h := (actual_absorbedEqualDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hl hu
    ht z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1).1
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using h

theorem actualEqualFellerBlockKernel_subprobability {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (z : S) : Q t z univ ≤ 1 := by
  by_cases ht : 0 < t
  · have h := actualEqualFellerBlockKernel_map_snd F G R hNull hc hk hv hl hu ht z
    have hm : Measurable (fun u : S => u.val.2) := measurable_snd.comp measurable_subtype_coe
    have hEq : (Measure.map (fun u : S => u.val.2) (Q t z)) univ = Q t z univ := by
      rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]
    rw [← hEq,h]
    exact (actualLifetimeRegularKMMeasure_properties G R.dual hNull hc kd z.val.2 z.property.2.2.2
      z.property.2.1.monotone t ht).1
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    have hz : actualEqualFellerBlockKernel (n := n) F G R hNull hc hk 0 = Kernel.id :=
      actualFellerBlockKernel_zero F G R hNull hc hk weak rank (isClosed_equalInterlacing n)
    rw [ht₀,hz,Kernel.id_apply]
    simp

theorem actualEqualFellerBlockKernel_isFinite {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤) (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) : IsFiniteKernel (actualEqualFellerBlockKernel (n := n) F G R hNull hc hk t) :=
  ⟨⟨1,ENNReal.one_lt_top,actualEqualFellerBlockKernel_subprobability F G R hNull hc hk hv hl hu t⟩⟩

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
