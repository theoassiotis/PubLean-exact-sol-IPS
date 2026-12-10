module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion

/-! Coordinate geometry of closed product boxes inside the strict terminal
chamber. -/

@[expose] public section

open Set
open scoped Topology

namespace InterlacingDiffusions

/-- The strict terminal chamber written in block-row coordinate order. -/
def rankedInteriorTerminal {ι : Type*} {m : ℕ}
    (e : Fin m ≃ ι) (I : Set ℝ) : Set (ι → ℝ) :=
  (fun z => z ∘ e) ⁻¹' interiorStrictChamber I m

theorem isOpen_rankedInteriorTerminal {ι : Type*} {m : ℕ}
    (e : Fin m ≃ ι) {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (rankedInteriorTerminal e I) :=
  (isOpen_interiorStrictChamber hI m).preimage (continuous_pi fun i => continuous_apply (e i))

theorem rankedInteriorTerminal_mem_coordinates {ι : Type*} {m : ℕ} (e : Fin m ≃ ι)
    {I : Set ℝ} {z : ι → ℝ} (hz : z ∈ rankedInteriorTerminal e I) (i : ι) : z i ∈ I := by
  have h := hz.2 (e.symm i)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h

/-- A box in the strict terminal chamber has separated coordinate
intervals and a common compact enclosing interval in the scalar interior. -/
theorem rankedInteriorTerminal_box_geometry
    {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (e : Fin m ≃ ι)
    {I : Set ℝ} (hI : IsOpen I) (hOrd : OrdConnected I)
    {lo hi : ι → ℝ} (hLH : lo ≤ hi) (hSafe : Icc lo hi ⊆ rankedInteriorTerminal e I) :
    (∀ i j : Fin m, i < j → hi (e i) < lo (e j)) ∧
      ∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ I ∧ ∀ j, Icc (lo j) (hi j) ⊆ Ioo l r := by
  classical
  constructor
  · intro i j hij
    let z := Function.update lo (e i) (hi (e i))
    have hz : z ∈ Icc lo hi := by
      constructor <;> intro k <;> by_cases hk : k = e i <;> simp [z,hk] <;> exact hLH _
    have h := (hSafe hz).1 hij
    change z (e i) < z (e j) at h
    have hj : e j ≠ e i := fun he => (ne_of_gt hij) (e.injective he)
    simpa only [z,Function.update_self,Function.update_of_ne hj] using h
  · let K := ⋃ j, Icc (lo j) (hi j)
    have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
    have hKI : K ⊆ I := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      let w := Function.update lo j z
      have hw : w ∈ Icc lo hi := by
        constructor <;> intro k <;> by_cases hk : k = j <;> simp [w,hk,hj.1,hj.2] <;> exact hLH _
      simpa only [w,Function.update_self] using rankedInteriorTerminal_mem_coordinates e (hSafe hw) j
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hK₀ : K.Nonempty := ⟨lo j,mem_iUnion.mpr ⟨j,le_rfl,hLH j⟩⟩
    have hmin : sInf K ∈ I := hKI (hK.sInf_mem hK₀)
    have hmax : sSup K ∈ I := hKI (hK.sSup_mem hK₀)
    obtain ⟨l,l',hL,hL',hLI⟩ := scalar_open_interval_margin hI hmin
    obtain ⟨r',r,hR',hR,hRI⟩ := scalar_open_interval_margin hI hmax
    have hl : l ∈ I := hLI ⟨le_rfl,(hL.trans hL').le⟩
    have hr : r ∈ I := hRI ⟨(hR'.trans hR).le,le_rfl⟩
    have hle : l ≤ r := hL.le.trans
      ((csInf_le hK.bddBelow (hK.sSup_mem hK₀)).trans hR.le)
    exact ⟨l,r,hle,hOrd.out hl hr,fun j z hz =>
      ⟨hL.trans_le (csInf_le hK.bddBelow (mem_iUnion.mpr ⟨j,hz⟩)),
        (le_csSup hK.bddAbove (mem_iUnion.mpr ⟨j,hz⟩)).trans_lt hR⟩⟩

end InterlacingDiffusions
