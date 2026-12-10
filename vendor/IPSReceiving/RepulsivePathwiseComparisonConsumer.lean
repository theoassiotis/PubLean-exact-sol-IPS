import InfiniteDyson.FiniteDysonUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Deterministic comparison for the common-noise difference equation in
Lamperti coordinates. The singular reciprocal-gap sum is dissipative on a
fixed strict chamber. A local one-sided bound for the regular correction
then gives equality from weakly ordered initial data. -/

open Set
open scoped BigOperators

noncomputable section

namespace ExactSolIPS

def reciprocalGapDrift {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, (x i - x j)⁻¹

/-- On the strict increasing chamber, reciprocal-gap drift has a
nonpositive scalar product against the displacement of two configurations.
The ordered finite labels are identified with their integer readout. -/
theorem reciprocalGapDrift_displacement_nonpos {N : ℕ} {x y : Fin N → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    (∑ i, (x i - y i) * (reciprocalGapDrift x i - reciprocalGapDrift y i)) ≤ 0 := by
  let e : Fin N ↪ ℤ := ⟨fun i => (i.val : ℤ), fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩
  let labels := Finset.univ.map e
  let position (w : Fin N → ℝ) (z : ℤ) : ℝ := if h : z.toNat < N then w ⟨z.toNat,h⟩ else 0
  have hRead (w : Fin N → ℝ) (i : Fin N) : position w (e i) = w i := by
    change position w (i.val : ℤ) = w i
    simp [position,i.isLt]
  have hOrder (w : Fin N → ℝ) (hw : StrictMono w) :
      StrictMonoOn (position w) (↑labels : Set ℤ) := by
    intro p hp q hq hpq
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hq
    rw [hRead,hRead]
    apply hw
    change (i.val : ℤ) < (j.val : ℤ) at hpq
    exact_mod_cast hpq
  have h := InfiniteDyson.finiteDrift_dissipative labels (position x) (position y)
    (hOrder x hx) (hOrder y hy)
  simpa only [InfiniteDyson.finiteDrift_eq_sum,labels,Finset.sum_map,hRead,reciprocalGapDrift] using h

/-- The deterministic comparison applies to the difference of two paths
driven by the same additive signal. The derivative is required only at
strictly positive times, so the starting configurations can have ties. -/
theorem reciprocalGapDrift_difference_energy_le {N : ℕ} {T K : ℝ}
    (hT : 0 < T) {X Y : ℝ → Fin N → ℝ} {β : ℝ → Fin N → ℝ}
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Icc 0 T))
    (hY : ∀ i, ContinuousOn (fun t => Y t i) (Icc 0 T))
    (hStrict : ∀ t ∈ Ioo 0 T, StrictMono (X t) ∧ StrictMono (Y t))
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun r => X r i-Y r i)
        (β t i+(reciprocalGapDrift (X t) i-reciprocalGapDrift (Y t) i)) t)
    (hβ : ∀ t ∈ Ioo 0 T, (∑ i, (X t i-Y t i)*β t i) ≤ K * ∑ i, (X t i-Y t i)^2) :
    ∀ t ∈ Icc 0 T, (∑ i, (X t i-Y t i)^2) ≤ Real.exp (2*K*t) * ∑ i, (X 0 i-Y 0 i)^2 := by
  let e (t : ℝ) : ℝ := ∑ i, (X t i-Y t i)^2
  let damped (t : ℝ) : ℝ := Real.exp (-(2*K)*t) * e t
  have heCont : ContinuousOn e (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => ((hX i).sub (hY i)).pow 2
  have hLocal (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : ∃ d, HasDerivAt damped d t ∧ d ≤ 0 := by
    rw [interior_Icc] at ht
    let v : ℝ := ∑ i, 2 * (X t i-Y t i) *
      (β t i+(reciprocalGapDrift (X t) i-reciprocalGapDrift (Y t) i))
    have hde : HasDerivAt e v t := by
      apply HasDerivAt.fun_sum
      intro i _
      have hsquare : ((fun r => X r i - Y r i) ^ 2) = (fun r => (X r i - Y r i)^2) := by
        funext r
        exact Pi.pow_apply _ _ _
      simpa only [hsquare, Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hDeriv t ht i).pow 2
    have hExp : HasDerivAt (fun t : ℝ => Real.exp (-(2*K)*t))
        (Real.exp (-(2*K)*t) * (-(2*K))) t := by
      exact (((hasDerivAt_id t).const_mul (-(2*K))).exp).congr_deriv (by simp)
    refine ⟨_,hExp.mul hde,?_⟩
    have hv : v ≤ 2*K*e t := by
      have hD := reciprocalGapDrift_displacement_nonpos (hStrict t ht).1 (hStrict t ht).2
      have hSplit : v = 2 * ((∑ i, (X t i-Y t i)*β t i) +
          ∑ i, (X t i-Y t i)*(reciprocalGapDrift (X t) i-reciprocalGapDrift (Y t) i)) := by
        dsimp [v]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← mul_assoc]
      rw [hSplit]
      linarith only [hD,hβ t ht]
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(2*K)*t)).le
      (sub_nonpos.mpr hv)
    linarith only [h]
  have hAntitone : AntitoneOn damped (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul heCont)
      (fun t ht => (hLocal t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hLocal t ht).choose_spec.1.deriv ▸ (hLocal t ht).choose_spec.2)
  have hAtZero : damped 0 = e 0 := by simp [damped]
  intro t ht
  have hdt := hAntitone (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) ht ht.1
  rw [hAtZero] at hdt
  have hCancel : Real.exp (2*K*t) * Real.exp (-(2*K)*t) = 1 := by
    rw [← Real.exp_add,show 2*K*t + -(2*K)*t = 0 by ring,Real.exp_zero]
  change e t ≤ Real.exp (2*K*t) * e 0
  calc
    e t = Real.exp (2*K*t) * damped t := by
      change e t = Real.exp (2*K*t) * (Real.exp (-(2*K)*t) * e t)
      rw [← mul_assoc,hCancel,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le

/-- The compact path comparison gives equality for a shared starting row. -/
theorem eq_of_reciprocalGapDrift_difference {N : ℕ} {T K : ℝ}
    (hT : 0 < T) {X Y : ℝ → Fin N → ℝ} {β : ℝ → Fin N → ℝ}
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Icc 0 T))
    (hY : ∀ i, ContinuousOn (fun t => Y t i) (Icc 0 T)) (h₀ : X 0 = Y 0)
    (hStrict : ∀ t ∈ Ioo 0 T, StrictMono (X t) ∧ StrictMono (Y t))
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun r => X r i-Y r i)
        (β t i+(reciprocalGapDrift (X t) i-reciprocalGapDrift (Y t) i)) t)
    (hβ : ∀ t ∈ Ioo 0 T, (∑ i, (X t i-Y t i)*β t i) ≤ K * ∑ i, (X t i-Y t i)^2) :
    EqOn X Y (Icc 0 T) := by
  intro t ht
  have hz : (∑ i, (X t i-Y t i)^2) ≤ 0 := by
    simpa only [h₀,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,mul_zero] using
      reciprocalGapDrift_difference_energy_le hT hX hY hStrict hDeriv hβ t ht
  funext i
  have hi : (X t i-Y t i)^2 ≤ ∑ j, (X t j-Y t j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X t j-Y t j)) (Finset.mem_univ i)
  nlinarith only [hi.trans hz]

#print axioms reciprocalGapDrift_displacement_nonpos
#print axioms reciprocalGapDrift_difference_energy_le
#print axioms eq_of_reciprocalGapDrift_difference

end ExactSolIPS
