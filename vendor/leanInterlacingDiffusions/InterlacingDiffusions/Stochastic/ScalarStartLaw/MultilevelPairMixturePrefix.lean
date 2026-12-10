module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureIto
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction

/-! Disintegrate a supplied vector of moving-wall equations while
retaining its paths and ranked regulator supports. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Ranked

variable {A Ω ι κ : Type*} [MeasurableSpace A] [Fintype ι] [LT κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
  {r : Ω → ℝ≥0}

/-- Keep all upper coordinates and their actual ranked Stieltjes supports
when changing to almost every conditional starting-row fibre. -/
theorem SuppliedRankedReflectedPrefix.exists_on_initialMixture_fibre
    (S : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y r)
    (ν : Measure A) [IsProbabilityMeasure ν] (C : Kernel A Ω) [IsMarkovKernel C]
    (hMix : P = C ∘ₘ ν) :
    ∀ᵐ x ∂ν, ∀ (hBx : ∀ i, IsBrownianReal (B i) (C x))
      (hxInd : ∀ i s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (C x)),
      ∃ T : SuppliedRankedReflectedPrefix (C x) B hBx ℱ hBa hxInd σ b w X Y r,
        ∀ i, (T.equation i).path = (S.equation i).path ∧
          (T.equation i).lowerPush = (S.equation i).lowerPush ∧
          (T.equation i).upperPush = (S.equation i).upperPush := by
  have lift {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ x ∂ν, ∀ᵐ ω ∂C x, p ω :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  have hEq := ae_all_iff.mpr (fun i : ι => (S.equation i).exists_on_initialMixture_fibre ν C hMix)
  filter_upwards [hEq,lift S.path_eq,ae_all_iff.mpr (fun i : ι => lift (S.lower_rank i)),
    ae_all_iff.mpr (fun i : ι => lift (S.upper_rank i))]
    with x hEqx hp hL hU hBx hxInd
  choose V hV using fun i => hEqx i (hBx i) (hxInd i)
  let T : SuppliedRankedReflectedPrefix (C x) B hBx ℱ hBa hxInd σ b w X Y r := {
    lower := S.lower
    upper := S.upper
    equation := V
    path_eq := hp.mono fun _ h t ht i => by rw [(hV i).1]; exact h t ht i
    lower_rank := fun i => by rw [(hV i).2.1]; exact hL i
    upper_rank := fun i => by rw [(hV i).2.2.1]; exact hU i }
  exact ⟨T,fun i => ⟨(hV i).1,(hV i).2.1,(hV i).2.2.1⟩⟩

variable {T T' : ℝ≥0}

/-- A supplied ranked equation includes its exact shorter deterministic
caps with the same two individual push functions. -/
def SuppliedRankedReflectedPrefix.restrictCap
    (S : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T))
    (hCap : T' ≤ T) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T') where
  lower := S.lower
  upper := S.upper
  equation i := (S.equation i).restrictPrefix (fun _ => T') (Eventually.of_forall fun _ => hCap)
    (S.lower i) (S.upper i) (Eventually.of_forall fun _ _ _ => rfl)
    (Eventually.of_forall fun _ _ _ => rfl)
  path_eq := S.path_eq.mono fun _ h t ht => h t (ht.trans hCap)
  lower_rank i := (S.lower_rank i).mono fun _ h =>
    ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hCap) le_rfl) h
  upper_rank i := (S.upper_rank i).mono fun _ h =>
    ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hCap) le_rfl) h

/-- A single full set of starting rows supports every deterministic upper
prefix. Combining the fibre readout only over integer horizons suffices. -/
theorem exists_rankedReflectedPrefix_all_caps_of_initialMixture
    (ν : Measure A) [IsProbabilityMeasure ν] (C : Kernel A Ω) [IsMarkovKernel C]
    (hMix : P = C ∘ₘ ν)
    (S : ∀ j : ℕ, SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y
      (fun _ => (j : ℝ≥0))) :
    ∀ᵐ x ∂ν, ∀ (hBx : ∀ i, IsBrownianReal (B i) (C x))
      (hxInd : ∀ i s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (C x)),
      ∀ T : ℝ≥0, Nonempty
        (SuppliedRankedReflectedPrefix (C x) B hBx ℱ hBa hxInd σ b w X Y (fun _ => T)) := by
  filter_upwards [ae_all_iff.mpr fun j : ℕ => (S j).exists_on_initialMixture_fibre ν C hMix]
    with x hx hBx hxInd T
  obtain ⟨j,hj⟩ := exists_nat_ge T
  obtain ⟨Sx,_⟩ := hx j hBx hxInd
  exact ⟨Sx.restrictCap hj⟩

end Ranked

end InterlacingDiffusions.Stochastic
