module

public import InterlacingDiffusions.Kernel.TerminalFibreTonelli
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalCutoffProjection
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The nonnegative terminal block projects to the actual collision-killed
Y law when its literal inverse-fibre integrals are the dual determinant. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace InterlacingDiffusions

/-- Product Lebesgue measure on a live terminal interlacing chamber. -/
def terminalInterlacingVolume {nx ny : ℕ}
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (I : Set ℝ) :
    Measure ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
  ((Measure.pi (fun _ : Fin nx => volume)).prod (Measure.pi (fun _ : Fin ny => volume))).restrict
    (interlacingLiveSet weak I I)

/-- The ranked determinant projects to the collision-killed lower law
when each terminal fibre has its literal lower determinant integral. -/
theorem terminal_block_projects_collisionKilled {nx ny : ℕ}
    (I : Set ℝ) (hI : IsOpen I)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (fibre : (Fin ny → ℝ) → Set (Fin nx → ℝ)) (hfibre : ∀ z, MeasurableSet (fibre z))
    (hSections : ∀ xp zp, (xp,zp) ∈ weak ↔ xp ∈ fibre zp)
    (q : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ) (phat : ℝ → ℝ → ℝ) (y : Fin ny → ℝ)
    (law : Measure (Fin ny → ℝ))
    (hKM : ((Measure.pi (fun _ : Fin ny => volume)).restrict (strictChamber ny)).withDensity
      (fun z => ENNReal.ofReal (determinantKernel phat y z)) = law)
    (hSupport : ∀ᵐ z ∂law, z ∈ scalarInteriorProduct I ny) (hMass : law univ ≤ 1)
    (hMeas : Measurable ((interlacingLiveSet weak I I).indicator q))
    (hNonneg : ∀ z ∈ interiorStrictChamber I ny,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin nx => volume.restrict I)).restrict (fibre z)), 0 ≤ q (xp,z))
    (hProj : ∀ z ∈ interiorStrictChamber I ny,
      IntegrableOn (fun xp => q (xp,z)) (fibre z) (Measure.pi (fun _ : Fin nx => volume.restrict I)) ∧
      (∫ xp in fibre z, q (xp,z) ∂Measure.pi (fun _ : Fin nx => volume.restrict I)) =
        determinantKernel phat y z) :
    let μ := terminalInterlacingVolume weak I
    Measure.map Prod.snd (μ.withDensity (fun p => ENNReal.ofReal (q p))) = law ∧
      Integrable q μ ∧ (∫ p, q p ∂μ) = law.real univ ∧ (∫ p, q p ∂μ) ≤ 1 := by
  let μx : Measure (Fin nx → ℝ) := Measure.pi (fun _ : Fin nx => volume)
  let μy : Measure (Fin ny → ℝ) := Measure.pi (fun _ : Fin ny => volume)
  let μI := Measure.pi (fun _ : Fin nx => volume.restrict I)
  let S := interlacingLiveSet weak I I
  let W := interiorStrictChamber I ny
  let D (z : Fin ny → ℝ) := fibre z ∩ scalarInteriorProduct I nx
  let d := determinantKernel phat y
  have hS : MeasurableSet S :=
    interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  have hW : MeasurableSet W := (isOpen_interiorStrictChamber hI ny).measurableSet
  have hD (z : Fin ny → ℝ) (_ : z ∈ W) : MeasurableSet (D z) :=
    (hfibre z).inter (measurableSet_scalarInteriorProduct hI.measurableSet nx)
  have hSW (xp : Fin nx → ℝ) (zp : Fin ny → ℝ) : (xp,zp) ∈ S ↔ xp ∈ D zp ∧ zp ∈ W := by
    simp only [S, W, D, interlacingLiveSet, interiorStrictChamber, strictChamber,
      scalarInteriorProduct, mem_ofPred_eq, mem_inter_iff, hSections]
    tauto
  have hR (z : Fin ny → ℝ) : μx.restrict (D z) = μI.restrict (fibre z) := by
    change μx.restrict (fibre z ∩ scalarInteriorProduct I nx) = _
    rw [scalarInteriorProduct_eq_pi, ← Measure.restrict_restrict (hfibre z)]
    unfold μx
    rw [Measure.restrict_pi_pi]
  have hN (z : Fin ny → ℝ) (hz : z ∈ W) : ∀ᵐ xp ∂μx.restrict (D z), 0 ≤ q (xp,z) := by
    rw [hR z]
    exact hNonneg z hz
  have hP (z : Fin ny → ℝ) (hz : z ∈ W) :
      IntegrableOn (fun xp => q (xp,z)) (D z) μx ∧ (∫ xp in D z, q (xp,z) ∂μx) = d z := by
    simpa only [IntegrableOn, hR z] using hProj z hz
  have hMarg := map_snd_withDensity_restrict_of_terminal_fibres
    μx μy S W D hS hW hD hSW q d hMeas hN hP
  have hNJoint := ae_nonnegative_on_terminal_fibres μx μy S W D hS hD hSW q hMeas hN
  have hMeasJoint : AEStronglyMeasurable q ((μx.prod μy).restrict S) :=
    hMeas.aestronglyMeasurable.congr ((ae_restrict_mem hS).mono fun _ hp => indicator_of_mem hp _)
  have hLaw : (μy.restrict W).withDensity (fun z => ENNReal.ofReal (d z)) = law := by
    have hY := measurableSet_scalarInteriorProduct hI.measurableSet ny
    rw [show W = scalarInteriorProduct I ny ∩ strictChamber ny by
      exact inter_comm _ _, ← Measure.restrict_restrict hY, ← restrict_withDensity hY]
    change (((Measure.pi (fun _ : Fin ny => volume)).restrict (strictChamber ny)).withDensity
      (fun z => ENNReal.ofReal (determinantKernel phat y z))).restrict _ = _
    rw [hKM, Measure.restrict_eq_self_of_ae_mem hSupport]
  rw [hLaw] at hMarg
  let μ := terminalInterlacingVolume weak I
  let Q := μ.withDensity (fun p => ENNReal.ofReal (q p))
  have hMarg' : Measure.map Prod.snd Q = law := hMarg
  have hMassEq : Q univ = law univ := by
    rw [← hMarg', Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have hInt := integrable_and_integral_eq_withDensity_mass_of_nonneg_ae μ q hMeasJoint hNJoint
    ((hMassEq.trans_le hMass).trans_lt ENNReal.one_lt_top)
  have hIntegral : (∫ p, q p ∂μ) = law.real univ :=
    hInt.2.trans (congrArg ENNReal.toReal hMassEq)
  refine ⟨hMarg', hInt.1, hIntegral, ?_⟩
  rw [hIntegral, measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hMass

/-- The unequal block has the genuine dual collision-killed terminal
marginal, finite Lebesgue integral and mass at most one. -/
theorem diffusionUnequalDensity_terminal_marginal_of_collisionKilled {n : ℕ}
    (I : Set ℝ) (hI : IsOpen I) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)
    (law : Measure (Fin n → ℝ))
    (hKM : ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
      (fun z => ENNReal.ofReal (determinantKernel phat y z)) = law)
    (hSupport : ∀ᵐ z ∂law, z ∈ scalarInteriorProduct I n) (hMass : law univ ≤ 1)
    (hMeas : Measurable ((interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I).indicator
      (fun z => BlockFormula.unequalDensity p F phat mhat x z.1 y z.2)))
    (hNonneg : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)).restrict (inverseFibre z)),
        0 ≤ BlockFormula.unequalDensity p F phat mhat x xp y z)
    (hProj : ∀ z ∈ interiorStrictChamber I n,
      IntegrableOn (fun xp => BlockFormula.unequalDensity p F phat mhat x xp y z)
        (inverseFibre z) (Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) ∧
      (∫ xp in inverseFibre z, BlockFormula.unequalDensity p F phat mhat x xp y z
        ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) = determinantKernel phat y z) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity p F phat mhat x z.1 y z.2
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 :=
  terminal_block_projects_collisionKilled I hI _ (isClosed_unequalInterlacing n)
    inverseFibre measurableSet_inverseFibre (fun _ _ => Iff.rfl)
    (fun z => BlockFormula.unequalDensity p F phat mhat x z.1 y z.2) phat y
    law hKM hSupport hMass hMeas hNonneg hProj

/-- The equal block has the genuine dual collision-killed terminal
marginal, finite Lebesgue integral and mass at most one. -/
theorem diffusionEqualDensity_terminal_marginal_of_collisionKilled {n : ℕ}
    (I : Set ℝ) (hI : IsOpen I) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x y : Fin n → ℝ)
    (law : Measure (Fin n → ℝ))
    (hKM : ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
      (fun z => ENNReal.ofReal (determinantKernel phat y z)) = law)
    (hSupport : ∀ᵐ z ∂law, z ∈ scalarInteriorProduct I n) (hMass : law univ ≤ 1)
    (hMeas : Measurable ((interlacingLiveSet {z | equalInterlaces z.1 z.2} I I).indicator
      (fun z => BlockFormula.equalDensity p F phat mhat x z.1 y z.2)))
    (hNonneg : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
        0 ≤ BlockFormula.equalDensity p F phat mhat x xp y z)
    (hProj : ∀ z ∈ interiorStrictChamber I n,
      IntegrableOn (fun xp => BlockFormula.equalDensity p F phat mhat x xp y z)
        (equalInverseFibre z) (Measure.pi (fun _ : Fin n => volume.restrict I)) ∧
      (∫ xp in equalInverseFibre z, BlockFormula.equalDensity p F phat mhat x xp y z
        ∂Measure.pi (fun _ : Fin n => volume.restrict I)) = determinantKernel phat y z) :
    let μ := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.equalDensity p F phat mhat x z.1 y z.2
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 :=
  terminal_block_projects_collisionKilled I hI _ (isClosed_equalInterlacing n)
    equalInverseFibre measurableSet_equalInverseFibre (fun _ _ => Iff.rfl)
    (fun z => BlockFormula.equalDensity p F phat mhat x z.1 y z.2) phat y
    law hKM hSupport hMass hMeas hNonneg hProj

end InterlacingDiffusions
