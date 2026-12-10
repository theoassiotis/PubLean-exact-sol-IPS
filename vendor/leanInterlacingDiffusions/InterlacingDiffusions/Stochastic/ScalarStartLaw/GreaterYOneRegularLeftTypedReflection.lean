module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftKernelConjugation
public import InterlacingDiffusions.Kernel.HTransform
public import InterlacingDiffusions.Kernel.LiveYProjection

/-! Typed spatial reflection for the two chamber observations, with
the same change of variables in link kernels and at the Doob weights. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Reverse a row's coordinate order and negate its real positions. -/
def greaterYRowReflection (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toEquiv := ⟨reverseNegateCoordinates Fin.revPerm,reverseNegateCoordinates Fin.revPerm,
    reverseNegateCoordinates_involutive _ Fin.rev_involutive,
    reverseNegateCoordinates_involutive _ Fin.rev_involutive⟩
  measurable_toFun := (measurePreserving_reverseNegateCoordinates (Fin.revPerm (n := n))).measurable
  measurable_invFun := (measurePreserving_reverseNegateCoordinates (Fin.revPerm (n := n))).measurable

@[simp] theorem greaterYRowReflection_symm (n : ℕ) :
    (greaterYRowReflection n).symm = greaterYRowReflection n := rfl

/-- Restrict a measurable isomorphism to corresponding subspaces. -/
def restrict_measurableEquiv_of_mem_iff {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) {L : Set A} {R : Set B} (h : ∀ x, e x ∈ R ↔ x ∈ L) : L ≃ᵐ R where
  toEquiv :=
    { toFun := fun x => ⟨e x.val,(h x.val).mpr x.property⟩
      invFun := fun x => ⟨e.symm x.val,(h _).mp ((e.apply_symm_apply x.val).symm ▸ x.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

local notation "mirror" => fun (I : Set ℝ) => (fun r : ℝ => -r) ⁻¹' I

theorem greaterYRowReflection_interior_iff {I : Set ℝ} {n : ℕ} (w : Fin n → ℝ) :
    (∀ i, greaterYRowReflection n w i ∈ mirror I) ↔ ∀ i, w i ∈ I := by
  have h (i : Fin n) : greaterYRowReflection n w i ∈ mirror I ↔ w i.rev ∈ I := by
    change -(-w i.rev) ∈ I ↔ w i.rev ∈ I
    rw [neg_neg]
  exact ⟨fun hw i => by simpa only [Fin.rev_rev] using (h i.rev).mp (hw i.rev),fun hw i => (h i).mpr (hw i.rev)⟩

/-- The source strict chambers on the reflected scalar intervals have
the same Borel geometry, including the reversed rank convention. -/
def greaterYInteriorChamberReflection (I : Set ℝ) (n : ℕ) :
    interiorStrictChamber I n ≃ᵐ interiorStrictChamber (mirror I) n :=
  restrict_measurableEquiv_of_mem_iff (greaterYRowReflection n) fun w =>
    and_congr (strictMono_reverseNegate_iff w) (greaterYRowReflection_interior_iff w)

/-- The measurable isomorphism of the source interior pair spaces. -/
def greaterYInteriorPairReflection (I : Set ℝ) (n : ℕ) :
    GreaterYInitialLive I n ≃ᵐ GreaterYInitialLive (mirror I) n :=
  restrict_measurableEquiv_of_mem_iff ((greaterYRowReflection n).prodCongr (greaterYRowReflection (n+1))) fun w =>
    and_congr (greaterYInterlaces_reverseNegate_iff w.1 w.2)
      (and_congr (strictMono_reverseNegate_iff w.2)
        (and_congr (greaterYRowReflection_interior_iff w.1) (greaterYRowReflection_interior_iff w.2)))

@[simp] theorem greaterYInteriorPairReflection_lower (I : Set ℝ) (n : ℕ) (w : GreaterYInitialLive I n) :
    liveYProjection (greaterYInteriorPairReflection I n w) =
      greaterYInteriorChamberReflection I (n+1) (liveYProjection w) := rfl

section Kernels

variable {A A' B B' C C' : Type*}
  [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B] [MeasurableSpace B']
  [MeasurableSpace C] [MeasurableSpace C']

/-- Read a kernel between two different source carriers through their
measurable spatial isomorphisms. -/
def transportKernelBetween (e : A ≃ᵐ A') (f : B ≃ᵐ B') (K : Kernel A' B') : Kernel A B :=
  (K.comap e e.measurable).map f.symm

@[simp] theorem transportKernelBetween_apply (e : A ≃ᵐ A') (f : B ≃ᵐ B') (K : Kernel A' B') (x : A) :
    transportKernelBetween e f K x = (K (e x)).map f.symm := by
  rw [transportKernelBetween,Kernel.map_apply _ f.symm.measurable,Kernel.comap_apply]

theorem transportKernelBetween_comp (e : A ≃ᵐ A') (f : B ≃ᵐ B') (g : C ≃ᵐ C')
    (L : Kernel B' C') (K : Kernel A' B') :
    transportKernelBetween e g (L ∘ₖ K) = transportKernelBetween f g L ∘ₖ transportKernelBetween e f K := by
  ext1 x
  rw [transportKernelBetween_apply,Kernel.comp_apply,Kernel.comp_apply,transportKernelBetween_apply,
    Measure.map_bind L.measurable.aemeasurable g.symm.measurable.aemeasurable,
    Measure.bind_map f.symm.measurable.aemeasurable (transportKernelBetween f g L).measurable.aemeasurable]
  congr 1
  funext z
  rw [transportKernelBetween_apply,f.apply_symm_apply]

theorem transportKernelBetween_deterministic (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    {g : A → B} {g' : A' → B'} (hg : Measurable g) (hg' : Measurable g')
    (h : ∀ x, f (g x) = g' (e x)) :
    transportKernelBetween e f (Kernel.deterministic g' hg') = Kernel.deterministic g hg := by
  ext1 x
  rw [transportKernelBetween_apply,Kernel.deterministic_apply,Kernel.deterministic_apply,
    Measure.map_dirac' f.symm.measurable,← h x,f.symm_apply_apply]

theorem transportKernelBetween_isFinite (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') [IsFiniteKernel K] : IsFiniteKernel (transportKernelBetween e f K) := by
  unfold transportKernelBetween
  infer_instance

theorem transportKernelBetween_isSFinite (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') [IsSFiniteKernel K] : IsSFiniteKernel (transportKernelBetween e f K) := by
  unfold transportKernelBetween
  infer_instance

theorem transportKernelBetween_isMarkov (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') [IsMarkovKernel K] : IsMarkovKernel (transportKernelBetween e f K) := by
  unfold transportKernelBetween
  exact Kernel.IsMarkovKernel.map _ f.symm.measurable

theorem kernelNormalizer_transportKernelBetween (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') (h : B → ℝ≥0∞) (hh : Measurable h) :
    kernelNormalizer (transportKernelBetween e f K) h = (kernelNormalizer K (h ∘ f.symm)) ∘ e := by
  funext x
  rw [kernelNormalizer,transportKernelBetween_apply,lintegral_map hh f.symm.measurable]
  rfl

/-- Transport of the literal scalar likelihood defining an h-transform. -/
theorem transportKernelBetween_weightedKernel (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') [IsSFiniteKernel K] (c : ℝ≥0∞) {h : A → ℝ≥0∞} {g : B → ℝ≥0∞}
    (hh : Measurable h) (hg : Measurable g) :
    let _ := transportKernelBetween_isSFinite e f K
    weightedKernel (transportKernelBetween e f K) c h g =
      transportKernelBetween e f (weightedKernel K c (h ∘ e.symm) (g ∘ f.symm)) := by
  let _ := transportKernelBetween_isSFinite e f K
  ext1 x
  unfold weightedKernel
  rw [Kernel.withDensity_apply _ (measurable_weight hh hg c),transportKernelBetween_apply,
    transportKernelBetween_apply,Kernel.withDensity_apply _
      (measurable_weight (hh.comp e.symm.measurable) (hg.comp f.symm.measurable) c),
    map_withDensity_measurableEquiv_of_inverse]
  refine congrArg (Measure.withDensity ((K (e x)).map f.symm)) ?_
  funext z
  simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply,MeasurableEquiv.apply_symm_apply]

theorem hTransform_transportKernelBetween (e : A ≃ᵐ A') (K : Kernel A' A') [IsSFiniteKernel K]
    (c : ℝ≥0∞) (h : A → ℝ≥0∞) (hh : Measurable h) :
    let _ := transportKernelBetween_isSFinite e e K
    hTransform (transportKernelBetween e e K) c h =
      transportKernelBetween e e (hTransform K c (h ∘ e.symm)) :=
  transportKernelBetween_weightedKernel e e K c⁻¹ hh hh

theorem hTransform_of_eq_transportKernelBetween (e : A ≃ᵐ A')
    (K : Kernel A A) (K' : Kernel A' A') [IsSFiniteKernel K] [IsSFiniteKernel K']
    (hK : K = transportKernelBetween e e K') (c : ℝ≥0∞) (h : A → ℝ≥0∞) (hh : Measurable h) :
    hTransform K c h = transportKernelBetween e e (hTransform K' c (h ∘ e.symm)) := by
  subst K
  exact hTransform_transportKernelBetween e K' c h hh

theorem normalizedLink_transportKernelBetween (e : A ≃ᵐ A') (f : B ≃ᵐ B')
    (K : Kernel A' B') [IsSFiniteKernel K] (h : B → ℝ≥0∞) (hh : Measurable h) :
    let _ := transportKernelBetween_isSFinite e f K
    normalizedLink (transportKernelBetween e f K) h =
      transportKernelBetween e f (normalizedLink K (h ∘ f.symm)) := by
  let _ := transportKernelBetween_isSFinite e f K
  dsimp only
  rw [normalizedLink_eq_weightedKernel,normalizedLink_eq_weightedKernel,
    transportKernelBetween_weightedKernel e f K 1 (measurable_kernelNormalizer _ hh) hh]
  have he : (kernelNormalizer (transportKernelBetween e f K) h) ∘ e.symm =
      kernelNormalizer K (h ∘ f.symm) := by
    funext x
    rw [kernelNormalizer_transportKernelBetween e f K h hh]
    simp only [Function.comp_apply,e.apply_symm_apply]
  rw [he]

end Kernels
end InterlacingDiffusions.Stochastic.ScalarStartLaw
