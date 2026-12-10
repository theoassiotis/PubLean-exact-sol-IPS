module

public import InterlacingDiffusions.Analysis.EdgeDeterminantContact
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Finite-horizon edge moments can be estimated with powers of the
first coordinate and the adjacent gaps. At contact the reflecting
direction has a nonpositive derivative of this energy. -/

@[expose] public section
noncomputable section

open Function
open scoped BigOperators

namespace InterlacingDiffusions.Analysis

def edgeReflectionSign (side : Bool) : ℝ := if side then -1 else 1

def edgeGapEnergy {n : ℕ} (m : ℕ) (x : Fin (n+1) → ℝ) : ℝ :=
  x 0^(2*m+2) + ∑ j : Fin n, (x j.succ-x j.castSucc)^(2*m+2)

theorem edgeGapEnergy_nonneg {n : ℕ} (m : ℕ) (x : Fin (n+1) → ℝ) :
    0 ≤ edgeGapEnergy m x := by
  have he : Even (2*m+2) := ⟨m+1,by omega⟩
  exact add_nonneg (he.pow_nonneg _) (Finset.sum_nonneg fun _ _ => he.pow_nonneg _)

/-- At an adjacent contact the own-gap contribution to the regulator
derivative vanishes. The next-gap contribution is nonpositive. -/
theorem edgeGapEnergy_reflection_deriv_nonpos {n : ℕ} (m : ℕ) (side : Bool)
    (x : Fin (n+1) → ℝ) (i : Fin n) (hcontact : x i.succ = x i.castSucc)
    (horder : ∀ j : Fin n, 0 ≤ edgeReflectionSign side * (x j.succ-x j.castSucc)) :
    ∃ v ≤ 0, HasDerivAt (fun r : ℝ => edgeGapEnergy m
      (update x i.succ (x i.succ+edgeReflectionSign side*r))) v 0 := by
  classical
  let s := edgeReflectionSign side
  let Y (r : ℝ) := update x i.succ (x i.succ+s*r)
  let u (j : Fin (n+1)) : ℝ := if j = i.succ then s else 0
  let Δ (j : Fin n) := x j.succ - x j.castSucc
  let v (j : Fin n) := ((2*m+2 : ℕ) : ℝ) * Δ j^(2*m+2-1) * (u j.succ-u j.castSucc)
  have hY0 : Y 0 = x := by simp [Y]
  have hDer (j : Fin (n+1)) : HasDerivAt (fun r => Y r j) (u j) 0 := by
    by_cases hj : j = i.succ
    · subst j
      simpa [Y,u] using (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add (x i.succ))
    · simpa [Y,u,hj,update_of_ne hj] using (hasDerivAt_const (0 : ℝ) (x j))
  have hFirst : HasDerivAt (fun r => Y r 0^(2*m+2)) 0 0 := by
    have hh := (hDer 0).fun_pow (2*m+2)
    simpa [u,Fin.succ_ne_zero i,Ne.symm (Fin.succ_ne_zero i)] using hh
  have hEach (j : Fin n) :
      HasDerivAt (fun r => (Y r j.succ-Y r j.castSucc)^(2*m+2)) (v j) 0 := by
    simpa only [hY0,Δ,v] using ((hDer j.succ).fun_sub (hDer j.castSucc)).fun_pow (2*m+2)
  have hv (j : Fin n) : v j ≤ 0 := by
    by_cases hSelf : j = i
    · subst j
      simp [v,Δ,hcontact]
    · have hSucc : j.succ ≠ i.succ := fun h => hSelf (Fin.succ_injective _ h)
      by_cases hNext : j.castSucc = i.succ
      · have hN : (0 : ℝ) ≤ ((2*m+2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hPow : 0 ≤ Δ j^(2*m+2-1) * s := by
          have hs : 0 ≤ s * Δ j := horder j
          cases side
          · have hd : 0 ≤ Δ j := by simpa [s,edgeReflectionSign] using hs
            simpa [s,edgeReflectionSign] using pow_nonneg hd (2*m+2-1)
          · have hd : Δ j ≤ 0 := by simpa [s,edgeReflectionSign] using hs
            have he : Odd (2*m+2-1) := ⟨m,by omega⟩
            have hQ : Δ j^(2*m+2-1) ≤ 0 := he.pow_nonpos hd
            simpa [s,edgeReflectionSign] using neg_nonneg.mpr hQ
        change ((2*m+2 : ℕ) : ℝ) * Δ j^(2*m+2-1) * (u j.succ-u j.castSucc) ≤ 0
        rw [show u j.succ = 0 by simp [u,hSucc],show u j.castSucc = s by simp [u,hNext],zero_sub]
        have he := mul_nonneg hN hPow
        linarith only [show ((2*m+2 : ℕ) : ℝ) * Δ j^(2*m+2-1) * (-s) =
          -(((2*m+2 : ℕ) : ℝ) * (Δ j^(2*m+2-1) * s)) by ring,he]
      · simp [v,u,hSelf,hNext]
  refine ⟨∑ j, v j,Finset.sum_nonpos fun j _ => hv j,?_⟩
  have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    (fun j _ => hEach j)
  simpa only [edgeGapEnergy,Y,zero_add] using hFirst.fun_add hSum

end InterlacingDiffusions.Analysis
