module

public import ExactSolIPS.ReflectedArrayMirror
public import ExactSolIPS.ContinuousAndreief
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev ReflectedRowPermutations (N : ℕ) :=
  (r : Fin N) → Equiv.Perm (Fin (r.val+1))

/-- A permutation in each separate physical row. -/
def reflectedArrayPermute {N : ℕ} (σ : ReflectedRowPermutations N) (A : ReflectedArray N) :
    ReflectedArray N :=
  fun a => A ⟨a.1, σ a.1 a.2⟩

private def reflectedSitePermute {N : ℕ} (σ : ReflectedRowPermutations N) :
    Equiv.Perm (ReflectedArraySite N) :=
  Equiv.sigmaCongrRight σ

private def reflectedArrayPermuteEquiv {N : ℕ} (σ : ReflectedRowPermutations N) :
    ReflectedArray N ≃ᵐ ReflectedArray N :=
  MeasurableEquiv.piCongrLeft (fun _ : ReflectedArraySite N => ℝ) (reflectedSitePermute σ).symm

private theorem reflectedArrayPermuteEquiv_apply {N : ℕ} (σ : ReflectedRowPermutations N)
    (A : ReflectedArray N) : reflectedArrayPermuteEquiv σ A = reflectedArrayPermute σ A := by
  funext a
  cases a
  simp [reflectedArrayPermuteEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    reflectedSitePermute, reflectedArrayPermute]

private theorem measurePreserving_reflectedArrayPermute {N : ℕ}
    (σ : ReflectedRowPermutations N) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (reflectedArrayPermuteEquiv σ)
      (Measure.pi fun _ : ReflectedArraySite N => μ)
      (Measure.pi fun _ : ReflectedArraySite N => μ) :=
  measurePreserving_piCongrLeft (fun _ : ReflectedArraySite N => μ) (reflectedSitePermute σ).symm

/-- Chamber in which the physical row coordinates themselves are strict. -/
def reflectedArrayStrictRows (N : ℕ) : Set (ReflectedArray N) :=
  {A | ∀ (r : Fin N), StrictMono (fun i : Fin (r.val+1) => A ⟨r,i⟩)}

theorem measurable_reflectedArrayStrictRows (N : ℕ) :
    MeasurableSet (reflectedArrayStrictRows N) := by
  simp only [reflectedArrayStrictRows, ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  have h : Measurable (fun (A : ReflectedArray N) (i : Fin (r.val+1)) => A ⟨r,i⟩) :=
    Measurable.of_eval fun i => measurable_pi_apply (⟨r,i⟩ : ReflectedArraySite N)
  exact (measurableSet_permutationChamber (Equiv.refl (Fin (r.val+1)))).preimage
    h

private def arrayPermutationChamber {N : ℕ} (σ : ReflectedRowPermutations N) :
    Set (ReflectedArray N) :=
  reflectedArrayPermuteEquiv σ ⁻¹' reflectedArrayStrictRows N

private theorem pairwise_disjoint_arrayPermutationChamber (N : ℕ) :
    Pairwise (fun σ τ : ReflectedRowPermutations N =>
      Disjoint (arrayPermutationChamber σ) (arrayPermutationChamber τ)) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro A hσ hτ
  apply hne
  funext r
  by_contra hr
  have h₁ : (fun j : Fin (r.val+1) => A ⟨r,j⟩) ∈ permutationChamber (σ r) := by
    change reflectedArrayPermuteEquiv σ A ∈ reflectedArrayStrictRows N at hσ
    rw [reflectedArrayPermuteEquiv_apply] at hσ
    exact hσ r
  have h₂ : (fun j : Fin (r.val+1) => A ⟨r,j⟩) ∈ permutationChamber (τ r) := by
    change reflectedArrayPermuteEquiv τ A ∈ reflectedArrayStrictRows N at hτ
    rw [reflectedArrayPermuteEquiv_apply] at hτ
    exact hτ r
  exact Set.disjoint_left.mp (pairwise_disjoint_permutationChambers _ hr) h₁ h₂

/-- Symmetrization of a triangular array with varying row sizes. Full-product
integrability follows from the ordered integral and the collision-null
set. The normalization is the product of the physical row factorials. -/
theorem integrable_integral_reflectedArray_symmetric_of_ordered
    {N : ℕ} (I : Interval) (F : ReflectedArray N → ℝ)
    (hSym : ∀ σ A, F (reflectedArrayPermute σ A) = F A)
    (hOrd : IntegrableOn F (reflectedArrayStrictRows N) (reflectedArrayReference I N)) :
    Integrable F (reflectedArrayReference I N) ∧
    (∫ A, F A ∂reflectedArrayReference I N) =
      (∏ r : Fin N, ((r.val+1).factorial : ℝ)) *
        ∫ A in reflectedArrayStrictRows N, F A ∂reflectedArrayReference I N := by
  classical
  let μ := reflectedArrayReference I N
  let S := reflectedArrayStrictRows N
  let P := arrayPermutationChamber (N := N)
  have hm (σ : ReflectedRowPermutations N) :=
    measurePreserving_reflectedArrayPermute σ (volume.restrict I.carrier)
  have hS := measurable_reflectedArrayStrictRows N
  have hSi (σ : ReflectedRowPermutations N) : MeasurableSet (P σ) :=
    hS.preimage (reflectedArrayPermuteEquiv σ).measurable
  have hEq (σ : ReflectedRowPermutations N) :
      F ∘ reflectedArrayPermuteEquiv σ = F := by
    funext A
    rw [Function.comp_apply, reflectedArrayPermuteEquiv_apply, hSym]
  have hInt (σ : ReflectedRowPermutations N) : IntegrableOn F (P σ) μ := by
    have h := (hm σ).integrableOn_comp_preimage
      (reflectedArrayPermuteEquiv σ).measurableEmbedding |>.mpr hOrd
    change IntegrableOn F (reflectedArrayPermuteEquiv σ ⁻¹' reflectedArrayStrictRows N)
      (Measure.pi fun _ : ReflectedArraySite N => volume.restrict I.carrier)
    simpa only [hEq] using h
  have hCover : ∀ᵐ A ∂μ, A ∈ ⋃ σ, P σ := by
    filter_upwards [reflectedArray_ae_injective I N] with A hA
    let σ (r : Fin N) := Tuple.sort (fun j : Fin (r.val+1) => A ⟨r,j⟩)
    refine mem_iUnion.mpr ⟨σ,?_⟩
    change reflectedArrayPermuteEquiv σ A ∈ S
    rw [reflectedArrayPermuteEquiv_apply]
    intro r
    refine (Tuple.monotone_sort (fun j : Fin (r.val+1) => A ⟨r,j⟩)).strictMono_of_injective ?_
    intro i j hij
    exact (σ r).injective (by
      have he := hA hij
      simpa only [Sigma.mk.injEq, true_and, heq_eq_eq] using he)
  have hFull : Integrable F μ := by
    have hU := integrableOn_finite_iUnion.mpr hInt
    have hV : IntegrableOn F Set.univ μ := hU.mono_set_ae (hCover.mono fun _ h _ => h)
    simpa only [integrableOn_univ] using hV
  have hPiece (σ : ReflectedRowPermutations N) :
      (∫ A in P σ, F A ∂μ) = ∫ A in S, F A ∂μ := by
    have h := (hm σ).setIntegral_preimage_emb
      (reflectedArrayPermuteEquiv σ).measurableEmbedding F S
    change (∫ A in P σ, (F ∘ reflectedArrayPermuteEquiv σ) A ∂μ) = _ at h
    rwa [hEq] at h
  refine ⟨hFull,?_⟩
  calc
    _ = ∫ A in ⋃ σ, P σ, F A ∂μ := integral_eq_setIntegral hCover F
    _ = ∑ σ : ReflectedRowPermutations N, ∫ A in P σ, F A ∂μ :=
      integral_iUnion_fintype hSi (pairwise_disjoint_arrayPermutationChamber N) hInt
    _ = _ := by
      simp_rw [hPiece]
      simp [ReflectedRowPermutations, Fintype.card_pi, Fintype.card_perm, S, μ]

end
end ExactSolIPS
