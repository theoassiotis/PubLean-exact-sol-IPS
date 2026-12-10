import IntrinsicItoDriftMeshConsumer

/-! Polarization of the intrinsic meshes. Continuous finite variation
changes neither diagonal nor mixed quadratic variation in first mean. -/

open Filter Function MeasureTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Increment on the uniform mesh used by the intrinsic Taylor expansions. -/
def uniformMeshIncrement (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n j : ℕ) (ω : Ω) : ℝ :=
  X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω

/-- Squared increments on that same mesh. -/
def uniformMeshSquare (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  brownianQuadraticSum X (uniformItoTime T n) (n+1) ω

omit [MeasurableSpace Ω] in
theorem uniformMeshSquare_nonneg (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ uniformMeshSquare X T n ω :=
  by
    unfold uniformMeshSquare brownianQuadraticSum
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
theorem uniformMeshSquare_add_le (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    uniformMeshSquare (X+Y) T n ω ≤ 2*uniformMeshSquare X T n ω + 2*uniformMeshSquare Y T n ω := by
  unfold uniformMeshSquare brownianQuadraticSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.add_apply]
  let x := uniformMeshIncrement X T n j ω
  let y := uniformMeshIncrement Y T n j ω
  change (_ : ℝ)^2 ≤ 2*x^2+2*y^2
  have he : X (uniformItoTime T n (j+1)) ω + Y (uniformItoTime T n (j+1)) ω -
      (X (uniformItoTime T n j) ω + Y (uniformItoTime T n j) ω) = x+y := by
    unfold x y uniformMeshIncrement
    ring
  rw [he]
  nlinarith only [sq_nonneg (x-y)]

omit [MeasurableSpace Ω] in
theorem uniformMeshSquare_neg (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    uniformMeshSquare (-X) T n ω = uniformMeshSquare X T n ω := by
  unfold uniformMeshSquare brownianQuadraticSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.neg_apply]
  ring

theorem memLp_uniformMeshSquare_of_bounded
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (B : ℝ≥0) (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (B : ℝ)) (T : ℝ≥0) (n : ℕ) :
    MemLp (uniformMeshSquare X T n) 2 μ :=
  memLp_two_boundedUniformQuadraticSum X hXm B hXb T n

omit [IsProbabilityMeasure μ] in
theorem integral_sq_uniformMeshSquare_add_le (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ)
    (K L : ℝ≥0) (hQX : MemLp (uniformMeshSquare X T n) 2 μ)
    (hQY : MemLp (uniformMeshSquare Y T n) 2 μ)
    (hK : (∫ ω, (uniformMeshSquare X T n ω)^2 ∂μ) ≤ K)
    (hL : (∫ ω, (uniformMeshSquare Y T n ω)^2 ∂μ) ≤ L) :
    (∫ ω, (uniformMeshSquare (X+Y) T n ω)^2 ∂μ) ≤ ((8*K+8*L : ℝ≥0):ℝ) := by
  have hi :
      ∀ Z : ℝ≥0 → Ω → ℝ, MemLp (uniformMeshSquare Z T n) 2 μ →
        Integrable (fun ω => 8*(uniformMeshSquare Z T n ω)^2) μ := by
    intro Z h
    have hh : Integrable (fun ω => (uniformMeshSquare Z T n ω)^2) μ := by
      simpa only [pow_two,Pi.mul_def] using h.integrable_mul h
    exact hh.const_mul 8
  calc
    _ ≤ ∫ ω, 8*(uniformMeshSquare X T n ω)^2 + 8*(uniformMeshSquare Y T n ω)^2 ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hi X hQX).add (hi Y hQY))
      exact ae_of_all _ fun ω => by
        change _ ≤ 8*(uniformMeshSquare X T n ω)^2 + 8*(uniformMeshSquare Y T n ω)^2
        have h := pow_le_pow_left₀ (uniformMeshSquare_nonneg (X+Y) T n ω)
          (uniformMeshSquare_add_le X Y T n ω) 2
        nlinarith only [h,sq_nonneg (uniformMeshSquare X T n ω-uniformMeshSquare Y T n ω)]
    _ = 8*(∫ ω, (uniformMeshSquare X T n ω)^2 ∂μ) +
        8*(∫ ω, (uniformMeshSquare Y T n ω)^2 ∂μ) := by
      rw [integral_add (hi X hQX) (hi Y hQY),integral_const_mul,integral_const_mul]
    _ ≤ _ := by push_cast; gcongr

omit [IsProbabilityMeasure μ] in
theorem memLp_uniformMeshSquare_add (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) μ)
    (hQX : MemLp (uniformMeshSquare X T n) 2 μ)
    (hQY : MemLp (uniformMeshSquare Y T n) 2 μ) :
    MemLp (uniformMeshSquare (X+Y) T n) 2 μ := by
  have hm : AEStronglyMeasurable (uniformMeshSquare (X+Y) T n) μ := by
    unfold uniformMeshSquare brownianQuadraticSum
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (((hXm _).add (hYm _)).sub ((hXm _).add (hYm _))).pow 2
  apply MemLp.mono' ((hQX.const_mul 2).add (hQY.const_mul 2)) hm
  exact ae_of_all _ fun ω => by
    change ‖uniformMeshSquare (X+Y) T n ω‖ ≤
      2*uniformMeshSquare X T n ω + 2*uniformMeshSquare Y T n ω
    rw [Real.norm_of_nonneg (uniformMeshSquare_nonneg (X+Y) T n ω)]
    exact uniformMeshSquare_add_le X Y T n ω

/-- Polarization gives invariance of all boundedly weighted mixed mesh
increments under two continuous finite-variation changes. -/
theorem setIntegral_uniformMixedPerturbation_tendsto_zero
    (X Y M N V D W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (C K κ L K₂ : ℝ≥0)
    {x₀ y₀ : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, ∀ t, X t ω = x₀ ω + (V t ω + M t ω))
    (hY : ∀ᵐ ω ∂μ, ∀ t, Y t ω = y₀ ω + (D t ω + N t ω))
    (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) μ)
    (hMm : ∀ t, AEStronglyMeasurable (M t) μ)
    (hNm : ∀ t, AEStronglyMeasurable (N t) μ)
    (hX₂ : ∀ t, MemLp (X t) 2 μ) (hY₂ : ∀ t, MemLp (Y t) 2 μ)
    (hMt₂ : ∀ t, MemLp (M t) 2 μ) (hNt₂ : ∀ t, MemLp (N t) 2 μ)
    (hVm : ∀ t, AEStronglyMeasurable (V t) μ)
    (hDm : ∀ t, AEStronglyMeasurable (D t) μ)
    (hWm : ∀ t, AEStronglyMeasurable (W t) μ)
    (hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (C : ℝ))
    (hVb : ∀ n, ∀ᵐ ω ∂μ, uniformMeshSquare V T n ω ≤ K)
    (hDb : ∀ n, ∀ᵐ ω ∂μ, uniformMeshSquare D T n ω ≤ κ)
    (hVc : ∀ᵐ ω ∂μ, Tendsto (fun n => uniformMeshSquare V T n ω) atTop (𝓝 0))
    (hDc : ∀ᵐ ω ∂μ, Tendsto (fun n => uniformMeshSquare D T n ω) atTop (𝓝 0))
    (hM₂ : ∀ n, MemLp (uniformMeshSquare M T n) 2 μ)
    (hN₂ : ∀ n, MemLp (uniformMeshSquare N T n) 2 μ)
    (hK : ∀ n, (∫ ω, (uniformMeshSquare M T n ω)^2 ∂μ) ≤ L)
    (hL : ∀ n, (∫ ω, (uniformMeshSquare N T n ω)^2 ∂μ) ≤ K₂)
    (U : Set Ω) :
    Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
      (uniformMeshIncrement X T n j ω * uniformMeshIncrement Y T n j ω -
       uniformMeshIncrement M T n j ω * uniformMeshIncrement N T n j ω) ∂μ) atTop (𝓝 0) := by
  let S (σ : Bool) (Z : ℝ≥0 → Ω → ℝ) := if σ then Z else -Z
  have hSm (σ : Bool) (Z : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (Z t) μ) (t : ℝ≥0) :
      AEStronglyMeasurable (S σ Z t) μ := by
    cases σ
    · exact (hm t).neg
    · exact hm t
  have hSS (σ : Bool) (Z : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
      uniformMeshSquare (S σ Z) T n ω = uniformMeshSquare Z T n ω := by
    cases σ
    · exact uniformMeshSquare_neg Z T n ω
    · rfl
  have hS₂ (σ : Bool) (n : ℕ) : MemLp (uniformMeshSquare (S σ N) T n) 2 μ := by
    rw [funext (hSS σ N n)]
    exact hN₂ n
  have hE (σ : Bool) : ∀ᵐ ω ∂μ, ∀ t,
      (X+S σ Y) t ω = (x₀ ω+(if σ then y₀ ω else -y₀ ω)) +
        ((V+S σ D) t ω + (M+S σ N) t ω) := by
    filter_upwards [hX,hY] with ω hx hy t
    cases σ <;> simp [S,hx t,hy t] <;> ring
  have hB (σ : Bool) (n : ℕ) : ∀ᵐ ω ∂μ, uniformMeshSquare (V+S σ D) T n ω ≤
      ((2*K+2*κ : ℝ≥0):ℝ) := by
    filter_upwards [hVb n,hDb n] with ω hv hd
    apply (uniformMeshSquare_add_le V (S σ D) T n ω).trans
    rw [hSS]
    push_cast
    gcongr
  have hC' (σ : Bool) : ∀ᵐ ω ∂μ, Tendsto (fun n => uniformMeshSquare (V+S σ D) T n ω) atTop (𝓝 0) := by
    filter_upwards [hVc,hDc] with ω hv hd
    have hUpper : Tendsto (fun n => 2*uniformMeshSquare V T n ω + 2*uniformMeshSquare D T n ω)
        atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (hv.const_mul (2:ℝ)).add (hd.const_mul (2:ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun n => uniformMeshSquare_nonneg (V+S σ D) T n ω)
      (fun n => (uniformMeshSquare_add_le V (S σ D) T n ω).trans_eq
        (congrArg (fun r => 2*uniformMeshSquare V T n ω+2*r) (hSS σ D n ω)))
  have hBound (σ : Bool) (n : ℕ) : (∫ ω, (uniformMeshSquare (M+S σ N) T n ω)^2 ∂μ) ≤
      ((8*L+8*K₂ : ℝ≥0):ℝ) :=
    integral_sq_uniformMeshSquare_add_le M (S σ N) T n L K₂ (hM₂ n) (hS₂ σ n) (hK n)
      (by simpa only [hSS] using hL n)
  let P (σ : Bool) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      ((uniformMeshIncrement (X+S σ Y) T n j ω)^2 - (uniformMeshIncrement (M+S σ N) T n j ω)^2)
  have hP (σ : Bool) : Tendsto (fun n => ∫ ω in U, P σ n ω ∂μ) atTop (𝓝 0) :=
    setIntegral_uniformQuadraticPerturbation_tendsto_zero (X+S σ Y) (M+S σ N) (V+S σ D) W
      T C (2*K+2*κ) (8*L+8*K₂) (hE σ)
      (fun t => (hXm t).add (hSm σ Y hYm t)) (fun t => (hMm t).add (hSm σ N hNm t))
      (fun t => (hVm t).add (hSm σ D hDm t)) hWm hWb (hB σ) (hC' σ)
      (fun n => memLp_uniformMeshSquare_add M (S σ N) T n hMm (hSm σ N hNm) (hM₂ n) (hS₂ σ n))
      (hBound σ) U
  let R (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
      (uniformMeshIncrement X T n j ω * uniformMeshIncrement Y T n j ω -
       uniformMeshIncrement M T n j ω * uniformMeshIncrement N T n j ω)
  have hPointwise (n : ℕ) (ω : Ω) : R n ω = (1/4 : ℝ)*(P true n ω-P false n ω) := by
    unfold R P
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [uniformMeshIncrement,S]
    ring
  have hPInt (σ : Bool) (n : ℕ) : Integrable (P σ n) (μ.restrict U) := by
    apply Integrable.restrict
    unfold P
    apply integrable_finsetSum
    intro j _
    have hS' (Z : ℝ≥0 → Ω → ℝ) (hZ : ∀ t, MemLp (Z t) 2 μ) (t : ℝ≥0) :
        MemLp (S σ Z t) 2 μ := by cases σ; exact (hZ t).neg; exact hZ t
    have hIn (Z : ℝ≥0 → Ω → ℝ) (hZ : ∀ t, MemLp (Z t) 2 μ) :
        Integrable (fun ω => (uniformMeshIncrement Z T n j ω)^2) μ := by
      have hn : MemLp (fun ω => uniformMeshIncrement Z T n j ω) 2 μ :=
        (hZ _).sub (hZ _)
      simpa only [Pi.mul_def,pow_two] using hn.integrable_mul hn
    apply Integrable.bdd_mul ((hIn (X+S σ Y) (fun t => (hX₂ t).add (hS' Y hY₂ t))).sub
      (hIn (M+S σ N) (fun t => (hMt₂ t).add (hS' N hNt₂ t)))) (hWm _)
    exact hWb.mono fun _ h => h _
  have hInt (n : ℕ) : (∫ ω in U, R n ω ∂μ) =
      (1/4 : ℝ)*((∫ ω in U, P true n ω ∂μ) - ∫ ω in U, P false n ω ∂μ) := by
    simp_rw [hPointwise,integral_const_mul]
    rw [integral_sub (hPInt true n) (hPInt false n)]
  have h := ((hP true).sub (hP false)).const_mul (1/4 : ℝ)
  simpa only [R,hInt,sub_self,mul_zero] using h

#print axioms setIntegral_uniformMixedPerturbation_tendsto_zero

end ExactSolIPS
