import VandermondeZeroDynamicsCofinalConsumer

open Filter MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- The exact Lebesgue primitive over a positive deterministic elapsed window. -/
def vandermondeElapsedPrimitive {Ω : Type*} (g : ℝ≥0 → Ω → ℝ)
    (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (s : ℝ)..((s+t : ℝ≥0) : ℝ), g r.toNNReal ω

def vandermondeElapsedCoordinateResidual {Ω : Type*} {N : ℕ}
    (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X (s+t) ω i - X s ω i -
    vandermondeElapsedPrimitive (fun r ξ => repulsiveDrift C i (X r ξ)) s t ω

theorem vandermondeElapsedPrimitive_stopped_eq
    {Ω E : Type*} (X : ℝ≥0 → Ω → E) (g : E → ℝ) (s t : ℝ≥0) (η : Ω → ℝ≥0) (ω : Ω) :
    vandermondeElapsedPrimitive (fun r ξ => g (X r ξ)) s (min t (η ω-s)) ω =
      vandermondeTimePrimitive (vandermondeStoppedRate X g s η) t ω := by
  rw [vandermondeTimePrimitive_stoppedRate_eq,vandermondeElapsedPrimitive]
  by_cases hη : s ≤ η ω
  · have hd : s + min t (η ω-s) = min (s+t) (η ω) := by rw [add_min,add_tsub_cancel_of_le hη]
    rw [hd,intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (le_min (le_add_of_nonneg_right bot_le) hη))]
  · have he : η ω ≤ s := le_of_not_ge hη
    have hf : η ω ≤ s+t := he.trans (le_add_of_nonneg_right bot_le)
    rw [tsub_eq_zero_of_le he,min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le),add_zero,
      intervalIntegral.integral_same,min_eq_right hf,
      Ioc_eq_empty (not_lt_of_ge (NNReal.coe_le_coe.mpr he)),setIntegral_empty]

theorem vandermondeElapsedCoordinateResidual_stopped_eq
    {Ω : Type*} {N : ℕ} (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (s t : ℝ≥0) (η : Ω → ℝ≥0) (i : Fin N) (ω : Ω) :
    stoppedProcess (vandermondeElapsedCoordinateResidual C X s i)
      (fun ξ => ((η ξ - s : ℝ≥0) : WithTop ℝ≥0)) t ω =
      vandermondeCoordinateResidual (vandermondeShiftedStoppedPath X s η)
        (fun k => vandermondeStoppedRate X (repulsiveDrift C k) s η) i t ω := by
  simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe,vandermondeElapsedCoordinateResidual,
    vandermondeElapsedPrimitive_stopped_eq,vandermondeCoordinateResidual,vandermondeShiftedStoppedPath,add_zero]
  by_cases hη : s ≤ η ω
  · rw [add_min,add_tsub_cancel_of_le hη,min_eq_left hη]
  · have he : η ω ≤ s := le_of_not_ge hη
    have hf : η ω ≤ s+t := he.trans (le_add_of_nonneg_right bot_le)
    rw [tsub_eq_zero_of_le he,min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le),add_zero,
      min_eq_right he,min_eq_right hf,sub_self,sub_self]

/-- Removal of the compact and positive-gap clocks at a positive starting
time. The residuals and brackets are the actual coefficients of (25). -/
theorem vandermonde_shifted_local_dynamics_of_chart_dynkin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (C : Coefficients) {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hI : ∀ ω t i, X t ω i ∈ I)
    (hStrict : ∀ ω t, 0 < t → StrictMono (X t ω))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I) (hInit : ∀ ω, X 0 ω = x)
    (hDynkin : ∀ {l u : ℝ}, l < u → Icc l u ⊆ I → (∀ i, x i ∈ Ioo l u) →
      ∀ T : ℝ≥0, HasVandermondeShiftedChartDynkin μ F C X l u T)
    (s : ℝ≥0) (hs : 0 < s) :
    let M := vandermondeElapsedCoordinateResidual C X s
    (∀ i, IsLocalMartingale μ (shiftedFiltration F s) (M i)) ∧
      ∀ i j, IsLocalMartingale μ (shiftedFiltration F s) (fun t ω =>
        M i t ω * M j t ω -
          vandermondeElapsedPrimitive (fun r ξ => vandermondeVarianceRate C i j (X r ξ)) s t ω) := by
  intro M
  obtain ⟨n₀,hInitSeg,hMono,hCofinal⟩ := vandermonde_exists_cofinal_occupationClocks E X hXc hI hStrict x hx s hs
  let l (n : ℕ) := E.lower (n₀+n)
  let u (n : ℕ) := E.upper (n₀+n)
  let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0)+1
  let τ (n : ℕ) := vandermondeChartClock X (l n) (u n) (T n)
  let η (n : ℕ) := vandermondeStrictOccupationClock X (τ n) (T n) s n
  let σ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := ((η n ω-s : ℝ≥0) : WithTop ℝ≥0)
  have hlu (n : ℕ) : l n < u n := (E.lower_initial _).trans (E.upper_initial _)
  have hσ (n : ℕ) : IsStoppingTime (shiftedFiltration F s) (σ n) :=
    vandermonde_finite_clock_sub_isStoppingTime
      (vandermondeStrictOccupationClock_isStoppingTime hXa hXc
        (vandermondeChartClock_isStoppingTime hXa hXc (l n) (u n) (T n)) (T n) s n) s
  have hEx : ∀ᵐ ω ∂μ, Monotone (fun n => σ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < σ n ω := Eventually.of_forall fun ω =>
    ⟨fun m n hmn => WithTop.coe_le_coe.mpr (tsub_le_tsub_right (hMono ω hmn) _),
      fun t => (hCofinal ω t).imp fun n hn => WithTop.coe_lt_coe.mpr
        (lt_tsub_iff_right.mpr (by simpa only [add_comm] using hn))⟩
  have hD (n : ℕ) :=
    vandermonde_stopped_dynamics_of_shifted_chart_dynkin μ C X hXa hXc (hlu n)
      (fun ω k => by rw [hInit ω]; exact hInitSeg n k) (T n) s hs n
      (hDynkin (hlu n) (E.inside _) (hInitSeg n) (T n))
  constructor
  · intro i
    refine ⟨σ,hσ,hEx,fun n => ?_⟩
    have hEq : stoppedProcess (M i) (σ n) = vandermondeCoordinateResidual
        (vandermondeShiftedStoppedPath X s (η n))
        (fun k => vandermondeStoppedRate X (repulsiveDrift C k) s (η n)) i :=
      funext fun t => funext fun ω =>
        vandermondeElapsedCoordinateResidual_stopped_eq C X s t (η n) i ω
    exact hEq ▸ (hD n).1 i
  · intro i j
    refine ⟨σ,hσ,hEx,fun n => ?_⟩
    let R := vandermondeCoordinateResidual (vandermondeShiftedStoppedPath X s (η n))
      (fun k => vandermondeStoppedRate X (repulsiveDrift C k) s (η n))
    have hEq : stoppedProcess (fun t ω => M i t ω * M j t ω -
          vandermondeElapsedPrimitive (fun r ξ => vandermondeVarianceRate C i j (X r ξ)) s t ω) (σ n) =
        fun t ω => R i t ω * R j t ω -
          vandermondeTimePrimitive (vandermondeStoppedRate X (vandermondeVarianceRate C i j) s (η n)) t ω := by
      funext t ω
      have hi := vandermondeElapsedCoordinateResidual_stopped_eq C X s t (η n) i ω
      have hj := vandermondeElapsedCoordinateResidual_stopped_eq C X s t (η n) j ω
      have ha := vandermondeElapsedPrimitive_stopped_eq X (vandermondeVarianceRate C i j) s t (η n) ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe] at hi hj
      change _ = R i t ω * R j t ω - _
      simp only [σ,stoppedProcess,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe,M]
      rw [hi,hj,ha]
    exact hEq ▸ (hD n).2 i j

#print axioms vandermonde_shifted_local_dynamics_of_chart_dynkin

end ExactSolIPS
