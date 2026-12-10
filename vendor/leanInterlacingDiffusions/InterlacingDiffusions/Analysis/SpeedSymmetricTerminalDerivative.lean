module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale

/-! Starting-point derivatives of a speed-symmetric Lebesgue density give
its terminal-point derivatives, with the actual continuous speed weight. -/

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

/-- Pointwise weighted symmetry gives jointly continuous terminal
derivatives from the reversed-start derivative. The starting point may
vary continuously with the parameter. -/
theorem continuousOn_terminal_derivative_of_speed_symmetry_parameter
    {α : Type*} [TopologicalSpace α] {D : Set α}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {z : α → ℝ}
    (hz : ContinuousOn z D) (hzI : MapsTo z D I)
    {p : α → ℝ → ℝ → ℝ} {d : α → ℝ → ℝ}
    (hp : ContinuousOn (fun v : α × ℝ => p v.1 v.2 (z v.1)) (D ×ˢ I))
    (hd : ContinuousOn (uncurry d) (D ×ˢ I))
    (hD : ∀ t ∈ D, ∀ x ∈ I, HasDerivAt (fun y => p t y (z t)) (d t x) x)
    (hSym : ∀ t ∈ D, ∀ x ∈ I,
      scalarSpeedDensity a b c k x * p t x (z t) =
        scalarSpeedDensity a b c k (z t) * p t (z t) x) :
    let m := scalarSpeedDensity a b c k
    let e (t : α) (x : ℝ) :=
      (d t x * m x + p t x (z t) * (-((deriv a x-b x) / a x) * m x)) / m (z t)
    ContinuousOn (fun v : α × ℝ => p v.1 (z v.1) v.2) (D ×ˢ I) ∧
      ContinuousOn (uncurry e) (D ×ˢ I) ∧
      ∀ t ∈ D, ∀ x ∈ I, HasDerivAt (p t (z t)) (e t x) x := by
  let m := scalarSpeedDensity a b c k
  let mx (x : ℝ) := -((deriv a x-b x) / a x) * m x
  have hm : ContinuousOn m I := R.speedDensity_continuousOn hc hk
  have hmz (t : α) (ht : t ∈ D) : m (z t) ≠ 0 := (R.speedDensity_pos hk (hzI ht)).ne'
  have hax : ContinuousOn (deriv a) I :=
    R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hmx : ContinuousOn mx I :=
    (((hax.sub R.drift).div R.diffusion.continuousOn (fun x hx => (R.positive x hx).ne')).neg).mul hm
  have hmc : ContinuousOn (fun v : α × ℝ => m v.2) (D ×ˢ I) :=
    hm.comp continuous_snd.continuousOn (fun _ v => v.2)
  have hmxc : ContinuousOn (fun v : α × ℝ => mx v.2) (D ×ˢ I) :=
    hmx.comp continuous_snd.continuousOn (fun _ v => v.2)
  have hzC : ContinuousOn (fun v : α × ℝ => m (z v.1)) (D ×ˢ I) :=
    (hm.comp hz hzI).comp continuous_fst.continuousOn (fun _ v => v.1)
  have hEq (t : α) (ht : t ∈ D) (y : ℝ) (hy : y ∈ I) :
      p t (z t) y = p t y (z t) * m y / m (z t) := by
    apply (eq_div_iff (hmz t ht)).mpr
    simpa only [m,mul_comm] using (hSym t ht y hy).symm
  refine ⟨((hp.mul hmc).div hzC (fun v hv => hmz v.1 hv.1)).congr
    (fun v hv => hEq v.1 hv.1 v.2 hv.2),
    ((hd.mul hmc).add (hp.mul hmxc)).div hzC (fun v hv => hmz v.1 hv.1),?_⟩
  intro t ht x hx
  have hM : HasDerivAt m (mx x) x := R.hasDerivAt_speedDensity hc hx hk
  have h := ((hD t ht x hx).mul hM).div_const (m (z t))
  apply h.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds hx] with y hy using hEq t ht y hy

/-- Fixed-start specialization of the terminal derivative transfer. -/
theorem continuousOn_terminal_derivative_of_speed_symmetry
    {α : Type*} [TopologicalSpace α] {D : Set α}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {z : ℝ} (hz : z ∈ I)
    {p : α → ℝ → ℝ → ℝ} {d : α → ℝ → ℝ}
    (hp : ContinuousOn (fun v : α × ℝ => p v.1 v.2 z) (D ×ˢ I))
    (hd : ContinuousOn (uncurry d) (D ×ˢ I))
    (hD : ∀ t ∈ D, ∀ x ∈ I, HasDerivAt (fun y => p t y z) (d t x) x)
    (hSym : ∀ t ∈ D, ∀ x ∈ I,
      scalarSpeedDensity a b c k x * p t x z = scalarSpeedDensity a b c k z * p t z x) :
    let m := scalarSpeedDensity a b c k
    let e (t : α) (x : ℝ) :=
      (d t x * m x + p t x z * (-((deriv a x-b x) / a x) * m x)) / m z
    ContinuousOn (uncurry e) (D ×ˢ I) ∧
      ∀ t ∈ D, ∀ x ∈ I, HasDerivAt (p t z) (e t x) x :=
  (R.continuousOn_terminal_derivative_of_speed_symmetry_parameter hc hk
    (z := fun _ => z) continuousOn_const (fun _ _ => hz) hp hd hD hSym).2

end InterlacingDiffusions.ScalarDiffusionRegularOn
