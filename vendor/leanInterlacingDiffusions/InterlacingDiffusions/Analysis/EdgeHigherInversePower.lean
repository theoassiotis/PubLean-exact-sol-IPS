module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Algebra of uniform inverse-power envelopes on compact spatial sets.
The parameter type can carry any fixed compact set of starting points. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped NNReal
namespace InterlacingDiffusions.Analysis

def EdgeHigherInvPowerBound {X : Type*} (K : Set ℝ) (f : ℝ≥0 → X → ℝ → ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ d : ℕ,∀ t : ℝ≥0,0<t → t≤1 → ∀ x z,z∈K → ‖f t x z‖≤C/(t:ℝ)^d

lemma edgeHigher_div_pow_mono {t C : ℝ} (ht : 0<t) (ht1 : t≤1) (hC : 0≤C)
    {m n : ℕ} (hmn : m≤n) : C/t^m≤C/t^n :=
  div_le_div_of_nonneg_left hC (pow_pos ht _) (pow_le_pow_of_le_one ht.le ht1 hmn)

namespace EdgeHigherInvPowerBound

variable {X : Type*} {K : Set ℝ} {f g : ℝ≥0 → X → ℝ → ℝ}

lemma zero : EdgeHigherInvPowerBound (X := X) K (fun _ _ _ => 0) := by
  refine ⟨0,le_rfl,0,?_⟩
  intro t _ _ x z hz
  simp

lemma congr (hf : EdgeHigherInvPowerBound K f)
    (he : ∀ t : ℝ≥0,0<t → t≤1 → ∀ x z,z∈K → g t x z=f t x z) : EdgeHigherInvPowerBound K g := by
  obtain ⟨C,hC,d,hb⟩ := hf
  exact ⟨C,hC,d,fun t ht ht1 x z hz => he t ht ht1 x z hz ▸ hb t ht ht1 x z hz⟩

lemma add (hf : EdgeHigherInvPowerBound K f) (hg : EdgeHigherInvPowerBound K g) :
    EdgeHigherInvPowerBound K (fun t x z => f t x z+g t x z) := by
  obtain ⟨A,hA,a,hfa⟩ := hf
  obtain ⟨B,hB,b,hgb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,a+b,?_⟩
  intro t ht ht1 x z hz
  have htR : 0<(t:ℝ) := NNReal.coe_pos.mpr ht
  have ht1R : (t:ℝ)≤1 := by exact_mod_cast ht1
  calc
    _ ≤ ‖f t x z‖+‖g t x z‖ := norm_add_le _ _
    _ ≤ A/(t:ℝ)^a+B/(t:ℝ)^b := add_le_add (hfa t ht ht1 x z hz) (hgb t ht ht1 x z hz)
    _ ≤ A/(t:ℝ)^(a+b)+B/(t:ℝ)^(a+b) := add_le_add
      (edgeHigher_div_pow_mono htR ht1R hA (Nat.le_add_right _ _))
      (edgeHigher_div_pow_mono htR ht1R hB (Nat.le_add_left _ _))
    _ = _ := by ring

lemma mul (hf : EdgeHigherInvPowerBound K f) (hg : EdgeHigherInvPowerBound K g) :
    EdgeHigherInvPowerBound K (fun t x z => f t x z*g t x z) := by
  obtain ⟨A,hA,a,hfa⟩ := hf
  obtain ⟨B,hB,b,hgb⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,a+b,?_⟩
  intro t ht ht1 x z hz
  rw [norm_mul]
  calc
    _ ≤ (A/(t:ℝ)^a)*(B/(t:ℝ)^b) := mul_le_mul (hfa t ht ht1 x z hz)
      (hgb t ht ht1 x z hz) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma of_continuousOn (hK : IsCompact K) (v : ℝ → ℝ) (hv : ContinuousOn v K) :
    EdgeHigherInvPowerBound (X := X) K (fun _ _ z => v z) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hv
  refine ⟨max C 0,le_max_right _ _,0,?_⟩
  intro t _ _ x z hz
  simpa only [pow_zero,div_one] using (hC z hz).trans (le_max_left _ _)

lemma finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0 → X → ℝ → ℝ)
    (hu : ∀i∈s,EdgeHigherInvPowerBound K (u i)) :
    EdgeHigherInvPowerBound K (fun t x z => ∑i∈s,u i t x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (X := X) (K := K))
  | @insert i s hi ih =>
      have hs := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      exact ((hu i (Finset.mem_insert_self _ _)).add hs).congr
        (fun t _ _ x z _ => Finset.sum_insert hi)

end EdgeHigherInvPowerBound
end InterlacingDiffusions.Analysis
