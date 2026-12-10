import IntrinsicLevyDynkinConsumer

/-! A deterministic time shift of an intrinsic bracket retains the exact
clock increment and the original earlier filtration. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {M N A : ℝ≥0 → Ω → ℝ}

def intrinsicShiftedFiltration (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    Filtration ℝ≥0 mΩ :=
  ⟨fun r => F (s+r),fun _ _ h => F.mono (add_le_add_right h s),fun r => F.le (s+r)⟩

@[simp] theorem intrinsicShiftedFiltration_zero (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    intrinsicShiftedFiltration F s 0 = F s := by
  change F (s+0) = F s
  rw [add_zero]

theorem martingale_shift_intrinsic (hM : Martingale M F μ) (s : ℝ≥0) :
    Martingale (fun t => M (s+t)) (intrinsicShiftedFiltration F s) μ :=
  ⟨fun t => hM.stronglyMeasurable (s+t),fun _ _ h => hM.condExp_ae_eq (add_le_add_right h s)⟩

theorem martingale_compensatedProduct_shift_intrinsic
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hA : Martingale (fun t => M t*N t-A t) F μ) (s : ℝ≥0) :
    Martingale (fun t => M (s+t)*N (s+t)-(A (s+t)-A s))
      (intrinsicShiftedFiltration F s) μ := by
  let G := intrinsicShiftedFiltration F s
  have he : A s = M s*N s-(M s*N s-A s) := by funext ω; simp
  have hAs : StronglyMeasurable[G 0] (A s) := by
    rw [intrinsicShiftedFiltration_zero,he]
    exact ((hM.stronglyMeasurable s).mul (hN.stronglyMeasurable s)).sub (hA.stronglyMeasurable s)
  have hAi : Integrable (A s) μ := by
    rw [he]
    exact ((hM₂ s).integrable_mul (hN₂ s)).sub (hA.integrable s)
  have hConst : Martingale (fun _ : ℝ≥0 => A s) G μ := martingale_const_fun G μ hAs hAi
  have h := (martingale_shift_intrinsic hA s).add hConst
  convert h using 1
  funext t ω
  change M (s+t) ω*N (s+t) ω-(A (s+t) ω-A s ω) =
    M (s+t) ω*N (s+t) ω-A (s+t) ω+A s ω
  ring

theorem timeIntegralPrimitive_comp_sub
    (A : ℝ≥0 → Ω → ℝ) (q : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (q ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (q ω) volume u v) (s : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t, A (s+t) ω-A s ω = timeIntegralPrimitive (fun r => q ω (r+(s:ℝ))) t := by
  filter_upwards [hA,hi] with ω ha hi t
  rw [ha,ha]
  exact timeIntegralPrimitive_shift _ hi s t

theorem intervalIntegrable_rate_translate
    (q : Ω → ℝ → ℝ) (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (q ω) volume u v) (s : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (fun r => q ω (r+(s:ℝ))) volume u v :=
  hi.mono fun ω h u v => (IntervalIntegrable.comp_add_right_iff (c := (s:ℝ))).2 (h _ _)

end ExactSolIPS
