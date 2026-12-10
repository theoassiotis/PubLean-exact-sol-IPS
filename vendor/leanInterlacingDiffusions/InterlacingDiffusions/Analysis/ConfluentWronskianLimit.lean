module

public import InterlacingDiffusions.Analysis.ConfluentDeterminant
public import InterlacingDiffusions.Analysis.ConfluentDividedDifference
public import Mathlib.Topology.Instances.Matrix

/-! Coalescence limits of evaluation determinants in Appendix 6 of
*Interlacing Diffusions* (arXiv:1607.07182v3). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The filter of ordered starting configurations approaching a common point. -/
def coalescingStarts (n : ℕ) (x : ℝ) : Filter (Fin n → ℝ) :=
  𝓝[{z | StrictMono z}] (fun _ => x)

/-- The rows correspond to starting coordinates and the columns to functions. -/
def evaluationDeterminant {n : ℕ} (g : Fin n → ℝ → ℝ) (z : Fin n → ℝ) : ℝ :=
  (of fun i j => g j (z i)).det

/-- The Wronskian with the derivative orders indexing its rows. -/
def derivativeDeterminant {n : ℕ} (g : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  (of fun i j : Fin n => iteratedDeriv i.val (g j) x).det

def coalescenceFactorials (n : ℕ) : ℝ :=
  ∏ i : Fin n, (i.val.factorial : ℝ)

theorem coalescenceFactorials_pos (n : ℕ) : 0 < coalescenceFactorials n :=
  Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos i.val)

/-- Individual coordinates converge to the common starting point. -/
theorem tendsto_coalescingStarts_apply {n : ℕ} (x : ℝ) (i : Fin n) :
    Tendsto (fun z : Fin n → ℝ => z i) (coalescingStarts n x) (𝓝 x) :=
  ((continuous_apply i).continuousAt (x := (fun _ : Fin n => x))).tendsto.mono_left
    nhdsWithin_le_nhds

theorem eventually_coalescingStarts_strictMono {n : ℕ} (x : ℝ) :
    ∀ᶠ z in coalescingStarts n x, StrictMono z :=
  self_mem_nhdsWithin

/-- Every real starting point can be approached from the strict chamber. -/
theorem coalescingStarts_neBot (n : ℕ) (x : ℝ) : (coalescingStarts n x).NeBot := by
  let z (s : ℝ) (i : Fin n) := x + s * (i.val : ℝ)
  have hz : Tendsto z (𝓝[Set.Ioi (0 : ℝ)] 0) (coalescingStarts n x) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_pi_nhds.mpr
      intro i
      have h : Continuous (fun s : ℝ => x + s * (i.val : ℝ)) := by fun_prop
      simpa [z] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · apply eventually_nhdsWithin_of_forall
      intro s hs i j hij
      exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hs) x
  exact hz.neBot

/-- After dividing by the starting Vandermonde, the determinant converges to
the determinant of the normalized scalar jets. -/
theorem tendsto_evaluationDeterminant_div_vandermonde_jet {n : ℕ}
    {g : Fin n → ℝ → ℝ} {x : ℝ} (hg : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (g j) x) :
    Tendsto (fun z => evaluationDeterminant g z / vandermonde z) (coalescingStarts n x)
      (𝓝 (of fun i j : Fin n => iteratedDeriv i.val (g j) x / (i.val.factorial : ℝ)).det) := by
  have ht : Tendsto (fun z : Fin n → ℝ => confluentRowTransform z *
      of (fun a b => g b (z a))) (coalescingStarts n x)
      (𝓝 (of fun i j : Fin n => iteratedDeriv i.val (g j) x / (i.val.factorial : ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hi : i.val ≤ n - 1 := by omega
    have hnode : Tendsto (fun z : Fin n → ℝ => z ∘ confluentPrefix i) (coalescingStarts n x)
        (𝓝 (fun _ => x)) :=
      tendsto_pi_nhds.mpr fun a => tendsto_coalescingStarts_apply x (confluentPrefix i a)
    have hstrict : ∀ᶠ z in coalescingStarts n x, StrictMono (z ∘ confluentPrefix i) :=
      (eventually_coalescingStarts_strictMono x).mono fun _ hz => hz.comp
        (fun a b hab => show (confluentPrefix i a : Fin n) < confluentPrefix i b from hab)
    simpa only [Matrix.of_apply, confluentRowTransform_mul_apply,
      barycentricDividedDifference, Function.comp_apply] using
      tendsto_barycentricDividedDifference_of_tendsto ((hg j).of_le (by exact_mod_cast hi))
        (fun z => z ∘ confluentPrefix i) hnode hstrict
  have hdet := (show Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) from
    continuous_id.matrix_det).continuousAt.tendsto.comp ht
  change Tendsto (fun z => (confluentRowTransform z * of (fun a b => g b (z a))).det)
    _ _ at hdet
  simpa only [Function.comp_apply, id_eq, det_confluentRowTransform_mul, evaluationDeterminant]
    using hdet

/-- The normalized starting determinant converges to the Wronskian divided
by the product of the factorials. -/
theorem tendsto_evaluationDeterminant_div_vandermonde {n : ℕ} {g : Fin n → ℝ → ℝ}
    {x : ℝ} (hg : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (g j) x) :
    Tendsto (fun z => evaluationDeterminant g z / vandermonde z) (coalescingStarts n x)
      (𝓝 (derivativeDeterminant g x / coalescenceFactorials n)) := by
  have h := tendsto_evaluationDeterminant_div_vandermonde_jet hg
  rw [show (of fun i j : Fin n => iteratedDeriv i.val (g j) x /
      (i.val.factorial : ℝ)).det = derivativeDeterminant g x / coalescenceFactorials n by
    change (of fun i j : Fin n => iteratedDeriv i.val (g j) x /
      (i.val.factorial : ℝ)).det = (Matrix.of fun i j : Fin n =>
        iteratedDeriv i.val (g j) x).det / ∏ i : Fin n, (i.val.factorial : ℝ)
    rw [show (of fun i j : Fin n => iteratedDeriv i.val (g j) x /
        (i.val.factorial : ℝ)) = of (fun i j => (i.val.factorial : ℝ)⁻¹ *
          (of fun a b : Fin n => iteratedDeriv a.val (g b) x) i j) by
      ext i j
      simp only [Matrix.of_apply, div_eq_inv_mul]]
    rw [Matrix.det_mul_column, Finset.prod_inv_distrib, inv_mul_eq_div]] at h
  exact h

end InterlacingDiffusions
