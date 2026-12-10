import SpectralHeatAnalyticConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityBackward

/-! The actual scalar heat row has a spatial hierarchy obtained by
applying the same reversible speed-L² action to logarithmic multipliers.
The comparison and estimates hold at every interior start. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))
local notation "A" => actualKernelL2Action F R hNull hc hk
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "D" => logarithmicOperator (S 1)

include F R hNull hc hk in
private theorem actualL2_logarithmicOperator_zero {t : ℝ} (ht : 0 < t) :
    D t 0 = T t := by
  change D t 0 = S t.toNNReal
  rw [logarithmicOperator_zero_order _ (actualLifetimeL2Operator_nonneg F R
    (fun N _ hN => hNull N hN) hc hk 1),
    actualLifetimeL2Operator_rpow F R (fun N _ hN => hNull N hN) hc hk (Real.toNNReal_pos.mpr ht),
    Real.coe_toNNReal _ ht.le]

include F R hNull hc hk in
private theorem actualL2_logarithmicOperator_one {t : ℝ} (ht : 0 < t) :
    D t 1 = deriv T t := by
  rw [logarithmicOperator_first_order]
  exact (actualLifetimeL2Operator_cfc_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk ht).deriv.symm

include F R hNull hc hk in
private theorem actualKernelL2Action_logarithmic_hierarchy {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (f : H) (n : ℕ) (x : ℝ) :
    deriv (fun r => A r x (D δ n f)) s = A s x (D δ (n+1) f) := by
  let w := (s/2).toNNReal
  have hw : 0 < w := Real.toNNReal_pos.mpr (by positivity)
  have hwR : (w : ℝ) = s/2 := Real.coe_toNNReal _ (by positivity)
  have hws : (w : ℝ) < s := by rw [hwR]; linarith
  have hp : 0 < s-(w : ℝ) := sub_pos.mpr hws
  rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hw hws,
    actualKernelL2Action_eq_fixed_anchor F R hNull hc hk hw hws.le,
    ← actualL2_logarithmicOperator_one F R hNull hc hk hp,
    ← actualL2_logarithmicOperator_zero F R hNull hc hk hp]
  change A w x ((D (s-(w:ℝ)) 1 * D δ n) f) =
    A w x ((D (s-(w:ℝ)) 0 * D δ (n+1)) f)
  have hnonneg := actualLifetimeL2Operator_nonneg F R (fun N _ hN => hNull N hN) hc hk 1
  rw [logarithmicOperator_mul _ hnonneg hp hδ, logarithmicOperator_mul _ hnonneg hp hδ,
    Nat.zero_add, Nat.add_comm 1 n]

include F R hNull hc hk in
private theorem actualKernelL2Action_logarithmic_norm_bounds
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (f : H)
    {l p q₀ r : ℝ} (hlp : l < p) (hpq : p < q₀) (hqr : q₀ < r) (hJ : Icc l r ⊆ I) :
    let g (n : ℕ) (x : ℝ) := (A s x (D δ n f)).re
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ Ioo l r →
      ‖g n x‖ ≤ M * (δ⁻¹)^n * (n.factorial : ℝ) := by
  intro g
  let v (n : ℕ) := D δ n f
  have h' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
  obtain ⟨C₀,C₁,hC₀,hC₁,hEval⟩ :=
    actualKernelL2Evaluation_local_envelope F R hNull hc hk hlp hpq hqr hJ
  let C := C₀+C₁/(s.toNNReal : ℝ)
  have hC : 0 ≤ C := add_nonneg hC₀ (div_nonneg hC₁ s.toNNReal.coe_nonneg)
  have hOp := actualLifetimeL2Operator_nonneg F R (fun N _ hN => hNull N hN) hc hk 1
  have hNorm := actualLifetimeL2Operator_opNorm_le F R (fun N _ hN => hNull N hN) hc hk 1
  have hV (n : ℕ) : C*‖v n‖ ≤ (C*‖f‖)*(δ⁻¹)^n*(n.factorial : ℝ) := by
    calc
      C*‖v n‖ ≤ C*(‖D δ n‖*‖f‖) :=
        mul_le_mul_of_nonneg_left ((D δ n).le_opNorm f) hC
      _ ≤ C*((n.factorial : ℝ)/δ^n*‖f‖) := by
        gcongr
        exact logarithmicOperator_norm_le _ hOp hNorm hδ n
      _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring
  let L (z : I) := actualKernelL2Evaluation F R hNull hc hk z h'
  have he (n : ℕ) (x : ℝ) (hx : x ∈ Icc l r) : g n x = (L ⟨x,hJ hx⟩ (v n)).re :=
    congrArg Complex.re (actualKernelL2Action_eq_evaluation F R hNull hc hk hs (hJ hx) (v n))
  refine ⟨C*‖f‖,mul_nonneg hC (norm_nonneg _),fun n x hx => ?_⟩
  have hi : x ∈ Icc l r := Ioo_subset_Icc_self hx
  rw [he n x hi, Real.norm_eq_abs]
  calc
    _ ≤ ‖L ⟨x,hJ hi⟩ (v n)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖L ⟨x,hJ hi⟩‖*‖v n‖ := (L _).le_opNorm _
    _ ≤ C*‖v n‖ := mul_le_mul_of_nonneg_right ((hEval _ h').1 ⟨x,hJ hi⟩ hi) (norm_nonneg _)
    _ ≤ _ := hV n

include F R hNull hc hk in
/-- Actual positive-time scalar density profiles. The zeroth profile is the
literal canonical Lebesgue density, and higher profiles are iterates of
its backward generator with compact-uniform factorial estimates. -/
theorem actualLifetimeDensity_heatProfiles {t : ℝ} (ht : 0 < t) (y : I) :
    ∃ g : ℕ → ℝ → ℝ,
      EqOn (g 0) (fun x => actualLifetimeRegularDensityReal F R hNull hc hk t x y.val) I ∧
      (∀ n, ContDiffOn ℝ 2 (g n) I) ∧
      (∀ n, EqOn (scalarDiffusionGenerator a b (g n)) (g (n+1)) I) ∧
      ∀ {l r : ℝ}, l < r → Icc l r ⊆ I →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ Ioo l r →
          ‖g n x‖ ≤ M*((t/2)⁻¹)^n*(n.factorial : ℝ) := by
  let s := (t/4).toNNReal
  let δ := t-2*(s : ℝ)
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/4 := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < δ := by dsimp [δ]; rw [hsR]; linarith
  let m := scalarSpeedDensity a b c k y.val
  let f : H := (m : ℂ) • q s y
  let g (n : ℕ) (x : ℝ) := (A s x (D δ n f)).re
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hg (n : ℕ) := actualKernelL2Action_backward F R hNull hc hk (D δ n f) hs'
  have hL (n : ℕ) : EqOn (scalarDiffusionGenerator a b (g n)) (g (n+1)) I := by
    intro x hx
    have he := (hg n).2 hx
    change scalarDiffusionGenerator a b (g n) x =
      (deriv (fun r => A r x (D δ n f)) (s : ℝ)).re at he
    rw [actualKernelL2Action_logarithmic_hierarchy F R hNull hc hk hs' hδ f n x] at he
    exact he
  refine ⟨g,?_,fun n => (hg n).1,hL,?_⟩
  · intro x hx
    have hT : 2*(s : ℝ) ≤ t := sub_nonneg.mp hδ.le
    have hRow := actualLifetimeRegularDensityReal_eq_anchor F R hNull hc hk hs hT ⟨x,hx⟩ y
    change (A s x (D δ 0 f)).re = actualLifetimeRegularDensityReal F R hNull hc hk t x y.val
    rw [hRow,
      actualL2_logarithmicOperator_zero F R hNull hc hk hδ,
      actualKernelL2Action, dite_eq_left hx, Real.toNNReal_coe]
    change (inner ℂ (q s ⟨x,hx⟩) (T δ ((m : ℂ) • q s y))).re = _
    rw [map_smul, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  · intro l r hlr hJ
    let p := (2*l+r)/3
    let q₀ := (l+2*r)/3
    have hTime : δ = t/2 := by dsimp [δ]; rw [hsR]; ring
    rw [← hTime]
    exact actualKernelL2Action_logarithmic_norm_bounds F R hNull hc hk hs' hδ f
      (p := p) (q₀ := q₀) (by dsimp [p]; linarith) (by dsimp [p,q₀]; linarith)
      (by dsimp [q₀]; linarith) hJ

#print axioms actualLifetimeDensity_heatProfiles

end ExactSolIPS
