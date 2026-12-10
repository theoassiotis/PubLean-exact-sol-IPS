import VandermondeZeroDynamicsConsumer
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

theorem isLocalMartingale_add_of_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale μ F M) (hK : IsLocalMartingale μ F K)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (hKc : ∀ ω, Continuous (fun t => K t ω)) :
    IsLocalMartingale μ F (fun t ω => M t ω + K t ω) := by
  obtain ⟨τ,hτ,hEx,hτM⟩ := hM
  obtain ⟨σ,hσ,hEx',hσK⟩ := hK
  let ρ (n : ℕ) (ω : Ω) := min (τ n ω) (σ n ω)
  refine ⟨ρ,fun n => (hτ n).min (hσ n),?_,?_⟩
  · filter_upwards [hEx,hEx'] with ω hω hω'
    refine ⟨fun m n hmn => min_le_min (hω.1 hmn) (hω'.1 hmn),fun t => ?_⟩
    obtain ⟨n,hn⟩ := hω.2 t
    obtain ⟨k,hk⟩ := hω'.2 t
    exact ⟨max n k,lt_min (hn.trans_le (hω.1 (le_max_left _ _)))
      (hk.trans_le (hω'.1 (le_max_right _ _)))⟩
  intro n
  have hStoppedM := ExactSolIPS.Martingale.stoppedProcess_of_continuous_paths (hτM n)
    (fun ω => vandermonde_stoppedProcess_continuous_at_sample M (τ n) (hMc ω)) (hσ n)
  have hStoppedK := ExactSolIPS.Martingale.stoppedProcess_of_continuous_paths (hσK n)
    (fun ω => vandermonde_stoppedProcess_continuous_at_sample K (σ n) (hKc ω)) (hτ n)
  rw [stoppedProcess_stoppedProcess'] at hStoppedM hStoppedK
  have hm : Martingale (stoppedProcess M (ρ n)) F μ := by simpa only [ρ,min_comm] using hStoppedM
  have hk : Martingale (stoppedProcess K (ρ n)) F μ := by simpa only [ρ,min_comm] using hStoppedK
  exact hm.add hk

private theorem martingale_mul_initial_of_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F μ)
    {a : Ω → ℝ} (ha : StronglyMeasurable[F 0] a) (B : ℝ) (hB : ∀ ω, ‖a ω‖ ≤ B) :
    Martingale (fun t ω => a ω * M t ω) F μ := by
  refine ⟨fun t => (ha.mono (F.mono bot_le)).mul (hM.stronglyMeasurable t),fun s t hst => ?_⟩
  have h := condExp_stronglyMeasurable_mul_of_bound (F.le s) (ha.mono (F.mono bot_le))
    (hM.integrable t) B (Eventually.of_forall hB)
  exact h.trans ((hM.condExp_ae_eq hst).mono fun ω he => congrArg (a ω * ·) he)

theorem isLocalMartingale_mul_initial_of_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale μ F M) (hM0 : ∀ ω, M 0 ω = 0)
    {a : Ω → ℝ} (ha : StronglyMeasurable[F 0] a) :
    IsLocalMartingale μ F (fun t ω => a ω * M t ω) := by
  classical
  obtain ⟨τ,hτ,hEx,hτM⟩ := hM
  let A (n : ℕ) : Set Ω := {ω | ‖a ω‖ ≤ (n:ℝ)}
  have hA (n : ℕ) : MeasurableSet[F 0] (A n) :=
    measurableSet_le ha.norm.measurable measurable_const
  let κ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := if ω ∈ A n then ⊤ else 0
  have hκ (n : ℕ) : IsStoppingTime F (κ n) := by
    intro t
    have he : {ω | κ n ω ≤ (t : WithTop ℝ≥0)} = (A n)ᶜ := by
      ext ω
      change κ n ω ≤ (t : WithTop ℝ≥0) ↔ ω ∉ A n
      by_cases h : ω ∈ A n
      · rw [show κ n ω = ⊤ from ite_eq_left h]
        exact iff_of_false (not_le.mpr (WithTop.coe_lt_top (a := t))) (not_not_intro h)
      · rw [show κ n ω = 0 from ite_eq_right h]
        exact iff_of_true bot_le h
    rw [he]
    exact F.mono bot_le _ (hA n).compl
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (τ n ω) (κ n ω)
  refine ⟨ρ,fun n => (hτ n).min (hκ n),?_,?_⟩
  · filter_upwards [hEx] with ω hω
    have hκMono : Monotone (fun n => κ n ω) := by
      intro m n hmn
      by_cases h : ω ∈ A m
      · have h' : ω ∈ A n := (show ‖a ω‖ ≤ (m:ℝ) from h).trans (by exact_mod_cast hmn)
        simp only [κ,ite_eq_left h,ite_eq_left h',le_rfl]
      · simp only [κ,ite_eq_right h]
        split_ifs <;> simp
    refine ⟨fun m n hmn => min_le_min (hω.1 hmn) (hκMono hmn),fun t => ?_⟩
    obtain ⟨n,hn⟩ := hω.2 t
    obtain ⟨k,hk⟩ := exists_nat_gt ‖a ω‖
    let r := max n k
    refine ⟨r,lt_min (hn.trans_le (hω.1 (le_max_left _ _))) ?_⟩
    have hr : ω ∈ A r := hk.le.trans (by exact_mod_cast le_max_right n k)
    simp only [κ,ite_eq_left hr,WithTop.coe_lt_top]
  intro n
  let a' := (A n).indicator a
  have ha' : StronglyMeasurable[F 0] a' := ha.indicator (hA n)
  have hB (ω : Ω) : ‖a' ω‖ ≤ (n:ℝ) := by
    by_cases h : ω ∈ A n
    · rw [show a' ω = a ω from indicator_of_mem h _]
      exact h
    · rw [show a' ω = 0 from indicator_of_notMem h _]
      simp
  have h := martingale_mul_initial_of_bounded (hτM n) ha' (n:ℝ) hB
  have he : stoppedProcess (fun t ω => a ω * M t ω) (ρ n) =
      fun t ω => a' ω * stoppedProcess M (τ n) t ω := by
    funext t ω
    by_cases hω : ω ∈ A n
    · have hρ : ρ n ω = τ n ω := by
        simp only [ρ,κ,ite_eq_left hω,min_eq_left le_top]
      have ha'' : a' ω = a ω := indicator_of_mem hω _
      simp only [stoppedProcess,hρ,ha'']
    · have hρ : ρ n ω = 0 := by
        simp only [ρ,κ,ite_eq_right hω]
        exact min_eq_right (show (0 : WithTop ℝ≥0) ≤ τ n ω from bot_le)
      have ha'' : a' ω = 0 := indicator_of_notMem hω _
      rw [stoppedProcess_eq_of_ge (show ρ n ω ≤ (t : WithTop ℝ≥0) from hρ ▸ bot_le),hρ]
      simp [hM0,ha'']
  exact he ▸ h

#print axioms isLocalMartingale_add_of_continuous
#print axioms isLocalMartingale_mul_initial_of_zero

end ExactSolIPS
