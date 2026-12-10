import RepulsiveWeakLampertiDriftConsumer
import IntrinsicReflectedClocksConsumer

/-! Cofinal physical interior clocks controlled by accumulated absolute
drift. The construction includes initially coinciding coordinates. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- The continuous nondecreasing primitive of the absolute drift. -/
def absoluteDriftStieltjes (b : ℝ → ℝ)
    (hi : ∀ u v, IntervalIntegrable b volume u v) : StieltjesFunction ℝ≥0 where
  toFun := timeIntegralPrimitive (fun r => |b r|)
  mono' := by
    intro s t hst
    apply sub_nonneg.mp
    rw [timeIntegralPrimitive_increment _ (fun u v => (hi u v).abs) s t hst]
    exact setIntegral_nonneg measurableSet_Ioc (fun r _ => abs_nonneg (b r))
  right_continuous' := fun _ => (timeIntegralPrimitive_continuous _ (fun u v => (hi u v).abs)).continuousAt.continuousWithinAt

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ}

/-- The reflected-clock construction applied to the absolute drift
primitive gives cofinal physical and accumulated-drift stops. -/
theorem exists_intrinsicAbsoluteDrift_commonClocks
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I) {c : ℝ} (hc : c ∈ I)
    (X b : ι → ℝ≥0 → Ω → ℝ) (x : ι → ℝ)
    (hXa : ∀ i, StronglyAdapted F (X i)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hX0 : ∀ i ω, X i 0 ω = x i) (hXI : ∀ i ω t, X i t ω ∈ I)
    (hx : ∀ i, x i ∈ I)
    (hbp : ∀ i, IsStronglyProgressive F (b i))
    (hbi : ∀ i ω v w, IntervalIntegrable (fun r => b i r.toNNReal ω) volume v w) :
    ∃ (l u : ℕ → ℝ) (τ : ℕ → Ω → ℝ≥0),
      (∀ n, l n ≤ u n ∧ Icc (l n) (u n) ⊆ I) ∧
      (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => τ n ω)) ∧ (∀ ω t, ∃ n, t < τ n ω) ∧
      (∀ n ω, τ n ω ≤ scalarInteriorHorizon n) ∧
      (∀ n i ω t, t ≤ τ n ω → X i t ω ∈ Icc (l n) (u n)) ∧
      ∀ n i ω t, t ≤ τ n ω →
        (∫ r in Ioc (0 : ℝ) (t : ℝ), |b i r.toNNReal ω|) ≤ (scalarInteriorHorizon n : ℝ) := by
  let kL (i : ι) (ω : Ω) := absoluteDriftStieltjes (fun r => b i r.toNNReal ω) (hbi i ω)
  let kU (_ : ι) (_ : Ω) : StieltjesFunction ℝ≥0 := 0
  have hkA (i : ι) : StronglyAdapted F (fun t ω => kL i ω t) := by
    have hAbs : IsStronglyProgressive F (fun t ω => |b i t ω|) := by
      intro t
      simpa only [Real.norm_eq_abs] using (hbp i t).norm
    have h := vandermondeTimePrimitive_adapted hAbs
    intro t
    have he : (fun ω => kL i ω t) = vandermondeTimePrimitive (fun t ω => |b i t ω|) t := by
      funext ω
      exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
    change StronglyMeasurable[F t] (fun ω => kL i ω t)
    rw [he]
    exact h t
  have hkC (i : ι) (ω : Ω) : Continuous (kL i ω) ∧ Continuous (kU i ω) := by
    exact ⟨timeIntegralPrimitive_continuous _ (fun v w => (hbi i ω v w).abs),continuous_const⟩
  have hk0 (i : ι) (ω : Ω) : kL i ω 0 = 0 ∧ kU i ω 0 = 0 := by
    simp [kL,kU,absoluteDriftStieltjes,timeIntegralPrimitive]
  obtain ⟨l,u,τ,hChart,hτ,hMono,hCof,hCap,hRange,hBounds⟩ :=
    exists_intrinsicReflected_commonClocks hI hIC hc X x kL kU hXa hXc hX0 hXI hx hkA
      (fun _ _ => stronglyMeasurable_const) hkC hk0
  exact ⟨l,u,τ,hChart,hτ,hMono,hCof,hCap,hRange,fun n i ω t ht => (hBounds n i ω t ht).1⟩

#print axioms exists_intrinsicAbsoluteDrift_commonClocks
end ExactSolIPS
