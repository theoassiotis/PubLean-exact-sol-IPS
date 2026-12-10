module

public import ExactSolIPS.BesselIntegratedJets
public import ExactSolIPS.BesselDiagonalPrimitives

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The Borel representative of the stopped-walk flow given by (70), after
backward polynomial evolution. The exceptional first crossing point is null. -/
def besselHitRepresentative {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (v : Fin N × ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (v.1.val+1),
    leftIntegralKernel (v.1.val+1-k) z (particle x (v.1.val+1-k)) *
      realPolynomialFlow (bessel (θ+2*(N:ℝ)-2*((v.1.val:ℝ)+1))) (-t)
        (qPolynomial (particle x) (v.1.val+1) k) v.2

theorem measurable_besselHitRepresentative {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (v : Fin N × ℝ) : Measurable (besselHitRepresentative θ t x v) := by
  unfold besselHitRepresentative
  exact Finset.measurable_sum _ fun k hk =>
    (((measurable_leftIntegralKernel _).comp (measurable_id.prodMk measurable_const)).mul_const _)

private theorem norm_leftIntegralKernel_le_growth (m d : ℕ) (hm : m-1 ≤ d) (a z : ℝ) :
    ‖leftIntegralKernel m z a‖ ≤ (1+|a|)^(m-1) * (1+z^2)^d := by
  have hbase : 1 ≤ 1+z^2 := by nlinarith [sq_nonneg z]
  have hza : |z-a| ≤ (1+|a|)*(1+z^2) := by
    have hz : |z| ≤ 1+z^2 := by nlinarith [sq_nonneg (|z|-1),sq_abs z]
    calc
      |z-a| ≤ |z|+|a| := abs_sub _ _
      _ ≤ (1+|a|)*(1+z^2) := by nlinarith [sq_nonneg z,abs_nonneg a]
  by_cases ha : a < z
  · rw [leftIntegralKernel, ite_eq_left ha, norm_div, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      |z-a|^(m-1) / ((m-1).factorial:ℝ) ≤ |z-a|^(m-1) :=
        div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m-1)))
      _ ≤ ((1+|a|)*(1+z^2))^(m-1) := pow_le_pow_left₀ (abs_nonneg _) hza _
      _ = (1+|a|)^(m-1)*(1+z^2)^(m-1) := mul_pow ..
      _ ≤ (1+|a|)^(m-1)*(1+z^2)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hm) (by positivity)
  · simp only [leftIntegralKernel,ite_eq_right ha,norm_zero]
    positivity

/-- The finite primitive sum is polynomially bounded, with no strict-spacing
assumption on the descending initial particles. -/
theorem besselHitRepresentative_growth {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (v : Fin N × ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ioi (0:ℝ),
      ‖besselHitRepresentative θ t x v z‖ ≤ C*(1+z^2)^(v.1.val+1) := by
  let a := fun k => particle x (v.1.val+1-k)
  let c := fun k => realPolynomialFlow (bessel (θ+2*(N:ℝ)-2*((v.1.val:ℝ)+1))) (-t)
        (qPolynomial (particle x) (v.1.val+1) k) v.2
  let C := ∑ k ∈ Finset.range (v.1.val+1), (1+|a k|)^(v.1.val+1-k-1)*‖c k‖
  refine ⟨C,Finset.sum_nonneg (fun k hk => by positivity),fun z hz => ?_⟩
  calc
    ‖besselHitRepresentative θ t x v z‖ ≤
        ∑ k ∈ Finset.range (v.1.val+1), ‖leftIntegralKernel (v.1.val+1-k) z (a k)*c k‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ Finset.range (v.1.val+1),
        ((1+|a k|)^(v.1.val+1-k-1)*‖c k‖)*(1+z^2)^(v.1.val+1) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      have h := mul_le_mul_of_nonneg_right
        (norm_leftIntegralKernel_le_growth (v.1.val+1-k) (v.1.val+1) (by omega) (a k) z) (norm_nonneg (c k))
      convert h using 1; ring
    _ = C*(1+z^2)^(v.1.val+1) := (Finset.sum_mul ..).symm

theorem besselHitFlow_ae_representative {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (hx : Antitone x) (v : Fin N × ℝ) :
    (fun z => besselHitFlow θ t x v.1 z v.2) =ᵐ[volume] besselHitRepresentative θ t x v := by
  filter_upwards [volume.ae_ne (particle x 1)] with z hz
  exact besselHitFlow_eq_sum_of_ne θ t x hx v.1 z v.2 hz

/-- Pointwise positive-interior transposition identifies the actual stopped
observable potential with the checked gamma-series integral. -/
theorem besselHitPotential_eq_integratedJet_of_transposedSeries {N : ℕ} {ν θ t : ℝ}
    (q : KilledBesselTransitions (4-θ-2*(N:ℝ))) (x : Fin N → ℝ) (hx : Antitone x)
    (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y) :
    EqOn (besselHitPotential θ q x t v)
      (besselIntegratedJet (besselHitRepresentative θ t x v) ν t 0) (Ioi 0) := by
  intro y hy
  rw [besselHitPotential_eq_integral_sum θ q x hx t v y]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  dsimp only
  rw [hTranspose y hy z hz]
  simp only [iteratedDeriv_zero]
  exact mul_comm _ _

/-- All arrival-series jets become actual starting-coordinate derivatives of
(21); no integrability or derivative interchange remains as an assumption. -/
theorem iteratedDeriv_besselHitPotential_of_transposedSeries {N : ℕ} {ν θ t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y) (m : ℕ) (hm : (m:ℝ) ≤ ν) :
    iteratedDeriv m (besselHitPotential θ q x t v) y =
      besselIntegratedJet (besselHitRepresentative θ t x v) ν t m y := by
  rw [(besselHitPotential_eq_integratedJet_of_transposedSeries q x hx v hTranspose).iteratedDeriv_of_isOpen isOpen_Ioi m hy]
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth θ t x v
  exact iteratedDeriv_besselIntegratedJet_zero ht hy m hm _
    (measurable_besselHitRepresentative θ t x v) _ hC hBound

/-- Actual stopped-walk weights are admissible in every dominated series jet;
measurability at the one exceptional crossing point is immaterial. -/
theorem integrable_besselHitFlow_seriesJet {N : ℕ} {ν θ t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (x : Fin N → ℝ) (hx : Antitone x)
    (v : Fin N × ℝ) (m : ℕ) (hm : (m:ℝ) ≤ ν) :
    IntegrableOn (fun z => besselHitFlow θ t x v.1 z v.2 *
      iteratedDeriv m (besselDensitySeries ν t z) y) (Ioi 0) := by
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth θ t x v
  apply (integrable_besselIntegratedJet ht hy m hm _
    (measurable_besselHitRepresentative θ t x v) _ hC hBound).congr
  filter_upwards [(besselHitFlow_ae_representative θ t x hx v).filter_mono
    ae_restrict_le] with z hz
  rw [hz]

/-- The derivative formula with the original stopped expectation, rather than
its Borel representative, is the exact input used in (21) and (23). -/
theorem iteratedDeriv_besselHitPotential_eq_integral_seriesJet {N : ℕ} {ν θ t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y) (m : ℕ) (hm : (m:ℝ) ≤ ν) :
    iteratedDeriv m (besselHitPotential θ q x t v) y =
      ∫ z in Ioi (0:ℝ), besselHitFlow θ t x v.1 z v.2 *
        iteratedDeriv m (besselDensitySeries ν t z) y := by
  rw [iteratedDeriv_besselHitPotential_of_transposedSeries ht hy q x hx v hTranspose m hm]
  apply setIntegral_congr_ae measurableSet_Ioi
  filter_upwards [besselHitFlow_ae_representative θ t x hx v] with z hz
  intro _
  rw [hz]

theorem hasDerivAt_besselHitPotential_jet_of_transposedSeries {N : ℕ} {ν θ t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y)
    (m : ℕ) (hm : ((m+1:ℕ):ℝ) ≤ ν) :
    HasDerivAt (iteratedDeriv m (besselHitPotential θ q x t v))
      (iteratedDeriv (m+1) (besselHitPotential θ q x t v) y) y := by
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth θ t x v
  have he : iteratedDeriv m (besselHitPotential θ q x t v) =ᶠ[𝓝 y]
      besselIntegratedJet (besselHitRepresentative θ t x v) ν t m := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    exact iteratedDeriv_besselHitPotential_of_transposedSeries ht hu q x hx v hTranspose m
      (by push_cast at hm; linarith)
  rw [iteratedDeriv_besselHitPotential_of_transposedSeries ht hy q x hx v hTranspose (m+1) hm]
  exact (hasDerivAt_besselIntegratedJet ht hy m hm _
    (measurable_besselHitRepresentative θ t x v) _ hC hBound).congr_of_eventuallyEq he

theorem integrableOn_besselHitPotential_jet_of_transposedSeries {N : ℕ} {ν θ t A : ℝ}
    (ht : 0 < t) (hA : 0 < A) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y) (m : ℕ) (hm : (m:ℝ) ≤ ν) :
    IntegrableOn (iteratedDeriv m (besselHitPotential θ q x t v)) (Ioc 0 A) := by
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth θ t x v
  apply (integrableOn_besselIntegratedJet_Ioc ht hA m hm _
    (measurable_besselHitRepresentative θ t x v) _ hC hBound).congr_fun
  · intro y hy
    exact (iteratedDeriv_besselHitPotential_of_transposedSeries ht hy.1 q x hx v hTranspose m hm).symm
  · exact measurableSet_Ioc

theorem besselHitPotential_jet_tendsto_zero_of_transposedSeries {N : ℕ} {ν θ t : ℝ}
    (ht : 0 < t) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries ν t z y) (m : ℕ) (hm : (m:ℝ) < ν) :
    Tendsto (iteratedDeriv m (besselHitPotential θ q x t v)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth θ t x v
  have he : iteratedDeriv m (besselHitPotential θ q x t v) =ᶠ[𝓝[>] (0:ℝ)]
      besselIntegratedJet (besselHitRepresentative θ t x v) ν t m := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with y hy
    exact iteratedDeriv_besselHitPotential_of_transposedSeries ht hy q x hx v hTranspose m hm.le
  exact (besselIntegratedJet_tendsto_zero ht m hm _
    (measurable_besselHitRepresentative θ t x v) _ hC hBound).congr' he.symm

/-- The θ=2 critical top jet retains the nonzero exponential boundary term
in (71), integrated against the actual weak-start stopped-walk observable. -/
theorem besselHitPotential_critical_jet_of_transposedSeries {N : ℕ} {t : ℝ}
    (ht : 0 < t) (q : KilledBesselTransitions (4-2-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries (N:ℝ) t z y) :
    Tendsto (iteratedDeriv N (besselHitPotential 2 q x t v)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in Ioi (0:ℝ), besselHitFlow 2 t x v.1 z v.2 *
        (Real.exp (-z/(2*t))/(2*t)^(N+1)))) := by
  obtain ⟨C,hC,hBound⟩ := besselHitRepresentative_growth 2 t x v
  have he : iteratedDeriv N (besselHitPotential 2 q x t v) =ᶠ[𝓝[>] (0:ℝ)]
      besselIntegratedJet (besselHitRepresentative 2 t x v) (N:ℝ) t N := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with y hy
    exact iteratedDeriv_besselHitPotential_of_transposedSeries ht hy q x hx v hTranspose N le_rfl
  have hInt : (∫ z in Ioi (0:ℝ), besselHitRepresentative 2 t x v z *
      (Real.exp (-z/(2*t))/(2*t)^(N+1))) = ∫ z in Ioi (0:ℝ),
      besselHitFlow 2 t x v.1 z v.2 * (Real.exp (-z/(2*t))/(2*t)^(N+1)) := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [besselHitFlow_ae_representative 2 t x hx v] with z hz
    intro _
    rw [hz]
  rw [← hInt]
  exact (besselIntegratedJet_critical_tendsto ht N _
    (measurable_besselHitRepresentative 2 t x v) _ hC hBound).congr' he.symm

/-- Equation (22), including its primitive branch and θ=2 entrance endpoint,
from the exact positive-interior killed/transpose-series identification. -/
theorem besselKernel_eq_viaDiagonal_of_transposedSeries {N : ℕ} {θ t : ℝ}
    (hθ : 2 ≤ θ) (ht : 0 < t) (q : KilledBesselTransitions (4-θ-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (u v : Fin N × ℝ) (hy : 0 < u.2)
    (hTranspose : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ),
      q.density t y z = besselDensitySeries (θ/2+(N:ℝ)-1) t z y) :
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  have hν : (N:ℝ) ≤ θ/2+(N:ℝ)-1 := by linarith
  apply besselKernel_eq_viaDiagonal_of_integrated_jets θ q x t u v hy
  · intro k hk z hz
    apply hasDerivAt_besselHitPotential_jet_of_transposedSeries ht hz.1 q x hx v hTranspose k
    have hn : k+1 ≤ N := by have := v.1.isLt; omega
    exact (by exact_mod_cast hn : ((k+1:ℕ):ℝ) ≤ (N:ℝ)).trans hν
  · intro k hk
    apply integrableOn_besselHitPotential_jet_of_transposedSeries ht hy q x hx v hTranspose k
    have hn : k ≤ N := by have := v.1.isLt; omega
    exact (by exact_mod_cast hn : (k:ℝ) ≤ (N:ℝ)).trans hν
  · intro k hk
    apply besselHitPotential_jet_tendsto_zero_of_transposedSeries ht q x hx v hTranspose k
    have hn : k < N := by have := v.1.isLt; omega
    exact (by exact_mod_cast hn : (k:ℝ) < (N:ℝ)).trans_le hν

end
end ExactSolIPS
