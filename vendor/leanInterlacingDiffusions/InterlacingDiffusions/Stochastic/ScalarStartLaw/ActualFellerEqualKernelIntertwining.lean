module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningMeasure

/-! The exact equal-size nonregular kernel identity of Proposition 2.16. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- The exact equal live fibre has the same Lebesgue reference as the
literal physical fibre in (24). -/
theorem restrict_physicalLiveYFibre_equal_eq {n : ℕ} (x : interiorStrictChamber I n) :
    (volume : Measure (Fin n → ℝ)).restrict (physicalLiveYFibre
      (weak := {z | equalInterlaces z.1 z.2}) x) = volume.restrict (equalInitialFibre I x.val) := by
  apply Measure.restrict_congr_set
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), Function.Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume n
  filter_upwards [hInj] with y hy
  apply propext
  exact ⟨fun h => ⟨h.1,h.2.2.2⟩,
    fun h => ⟨h.1,(monotone_equalInterlaces_Y h.1).strictMono_of_injective hy,x.property.2,h.2⟩⟩

set_option maxHeartbeats 700000 in
/-- Genuine positive-kernel Eq. (25) on the equal live carrier under
the nonregular endpoint cases of (8)–(9). -/
theorem actualFellerEqualWeightedKernel_intertwining {n : ℕ}
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    let weak : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := {z | equalInterlaces z.1 z.2}
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => if i.val < j.val then 1 else 0
    let Q := actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_equalInterlacing (n+1)) t
    let K := actualFellerKMKernel (n := n+1) F R hNull hc hk t
    let L := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed I a b c k)
    L ∘ₖ K = Q ∘ₖ L := by
  intro weak rank Q K L
  by_cases ht : t = 0
  · subst t
    simp only [Q,K,actualFellerBlockKernel_zero,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  apply actualFellerWeightedKernel_intertwining_of_projection F G R hNull hc hk weak
    (isClosed_equalInterlacing (n+1)) rank hv (Or.inr hL) hU (pos_iff_ne_zero.mpr ht)
  · intro z hz
    exact Fin.monotone_iff_le_succ.mpr (fun i =>
      (hz.2 i.castSucc i.succ rfl).trans (hz.1 i.succ))
  · intro x
    rw [restrict_physicalLiveYFibre_equal_eq x]
    simpa only [weak,rank,BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      map_snd_actual_weightedEqualDensity_terminalInterlacing F G R hNull hc hk hv hL hU
        (pos_iff_ne_zero.mpr ht) x.val x.property.2 x.property.1.monotone

end InterlacingDiffusions.Stochastic.ScalarStartLaw
