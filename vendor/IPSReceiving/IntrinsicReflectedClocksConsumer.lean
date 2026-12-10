import IntrinsicReflectedStopConsumer
import InterlacingDiffusions.Stochastic.CompactEdgeClock

/-! A single pathwise cofinal sequence of compact clocks controls all
levels and both signed regulator components on the intrinsic basis. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Reflection
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ExactSolIPS

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ}

theorem exists_intrinsicReflected_commonClocks
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I) {c : ℝ} (hc : c ∈ I)
    (X : ι → ℝ≥0 → Ω → ℝ) (x : ι → ℝ)
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hXa : ∀ i, StronglyAdapted F (X i)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hX0 : ∀ i ω, X i 0 ω = x i) (hXI : ∀ i ω t, X i t ω ∈ I)
    (hx : ∀ i, x i ∈ I)
    (hKLa : ∀ i, StronglyAdapted F (fun t ω => kL i ω t))
    (hKUa : ∀ i, StronglyAdapted F (fun t ω => kU i ω t))
    (hKc : ∀ i ω, Continuous (kL i ω) ∧ Continuous (kU i ω))
    (hK0 : ∀ i ω, kL i ω 0 = 0 ∧ kU i ω 0 = 0) :
    ∃ (l u : ℕ → ℝ) (τ : ℕ → Ω → ℝ≥0),
      (∀ n, l n ≤ u n ∧ Icc (l n) (u n) ⊆ I) ∧
      (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => τ n ω)) ∧ (∀ ω t, ∃ n, t < τ n ω) ∧
      (∀ n ω, τ n ω ≤ scalarInteriorHorizon n) ∧
      (∀ n i ω t, t ≤ τ n ω → X i t ω ∈ Icc (l n) (u n)) ∧
      ∀ n i ω t, t ≤ τ n ω → kL i ω t ≤ (scalarInteriorHorizon n:ℝ) ∧
        kU i ω t ≤ (scalarInteriorHorizon n:ℝ) := by
  classical
  obtain ⟨D⟩ := exists_scalarInteriorExhaustion hI hIC hc
  obtain ⟨n₀, hInitial⟩ := D.eventually_contains_compact (Set.finite_range x).isCompact (by
    rintro y ⟨i,rfl⟩
    exact hx i)
  let l (n : ℕ) := D.lower (n+n₀)
  let u (n : ℕ) := D.upper (n+n₀)
  let Y (t : ℝ≥0) (ω : Ω) (i : ι) := X i t ω
  let v (t : ℝ≥0) (ω : Ω) := ∑ i, (kL i ω t+kU i ω t)
  let g (n : ℕ) (t : ℝ≥0) (ω : Ω) := (scalarInteriorHorizon n:ℝ)-v t ω
  let q (n : ℕ) (t : ℝ≥0) (ω : Ω) := min (g n t ω) (compactVectorSensor (l n) (u n) (Y t ω))
  let τ (n : ℕ) (ω : Ω) := boundedClosedExitTime (q n) (scalarInteriorHorizon n) ω
  have hYa : StronglyAdapted F Y := by
    intro t
    let : MeasurableSpace Ω := F t
    exact (Measurable.of_eval (fun i => (hXa i t).measurable)).stronglyMeasurable
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_pi fun i => hXc i ω
  have hva : StronglyAdapted F v := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hKLa i t).add (hKUa i t)
  have hvc (ω : Ω) : Continuous (v · ω) :=
    continuous_finsetSum _ fun i _ => (hKc i ω).1.add (hKc i ω).2
  have hv0 (ω : Ω) : v 0 ω = 0 := by
    simp only [v, (hK0 _ ω).1,(hK0 _ ω).2,add_zero,Finset.sum_const_zero]
  have hvm (ω : Ω) : Monotone (v · ω) := fun _ _ h =>
    Finset.sum_le_sum fun i _ => add_le_add ((kL i ω).mono h) ((kU i ω).mono h)
  have hga (n : ℕ) : StronglyAdapted F (g n) := fun t => stronglyMeasurable_const.sub (hva t)
  have hgc (n : ℕ) (ω : Ω) : Continuous (g n · ω) := continuous_const.sub (hvc ω)
  have hqA (n : ℕ) : StronglyAdapted F (q n) := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hga n t).prodMk
      ((compactVectorSensor_continuous (l n) (u n)).comp_stronglyMeasurable (hYa t)))
  have hqC (n : ℕ) (ω : Ω) : Continuous (q n · ω) :=
    (hgc n ω).min ((compactVectorSensor_continuous (l n) (u n)).comp (hYc ω))
  have hq₀ (n : ℕ) (ω : Ω) : 0 ≤ q n 0 ω := by
    have hY₀ (i : ι) : Y 0 ω i ∈ Ioo (l n) (u n) := by
      change X i 0 ω ∈ _
      rw [hX0 i ω]
      exact hInitial _ (by omega) ⟨i,rfl⟩
    simp only [q,g,hv0,sub_zero]
    exact le_min (scalarInteriorHorizon n).coe_nonneg (compactVectorSensor_pos_iff.mpr hY₀).le
  have hτ (n : ℕ) : IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous F (q n) (hqA n) (hqC n) _
  have hτT (n : ℕ) (ω : Ω) : τ n ω ≤ scalarInteriorHorizon n :=
    boundedClosedExitTime_le _ _ _
  have hM (ω : Ω) : Monotone (fun n => τ n ω) := by
    intro n m hnm
    by_contra! hlt
    have hLT : τ m ω < scalarInteriorHorizon m := hlt.trans_le
      ((hτT n ω).trans (scalarInteriorHorizon_monotone hnm))
    have hg : g n (τ m ω) ω ≤ g m (τ m ω) ω := by
      unfold g
      exact sub_le_sub_right (NNReal.coe_le_coe.mpr (scalarInteriorHorizon_monotone hnm)) _
    have hV (y : ι → ℝ) : compactVectorSensor (l n) (u n) y ≤ compactVectorSensor (l m) (u m) y := by
      unfold compactVectorSensor
      rw [Finset.le_inf'_iff]
      intro i hi
      exact (Finset.inf'_le _ hi).trans (min_le_min (sub_le_sub_left (D.lower_antitone (by omega)) _)
        (sub_le_sub_right (D.upper_monotone (by omega)) _))
    have hqm : q n (τ m ω) ω ≤ q m (τ m ω) ω := min_le_min hg (hV _)
    have hbefore := boundedClosedExitTime_before (q n) _ ω (τ m ω) hlt
    have hhit := boundedClosedExitTime_touch (q m) _ ω (hqC m ω) hLT
    exact not_le_of_gt (hbefore.trans_le hqm) hhit
  have hCof (ω : Ω) (t : ℝ≥0) : ∃ n, t < τ n ω := by
    have he (i : ι) : ∀ᶠ n in atTop, ∀ r ≤ t, X i r ω ∈ Ioo (l n) (u n) := by
      let K := (fun r => X i r ω) '' Icc 0 t
      have hK : IsCompact K := isCompact_Icc.image (hXc i ω)
      have hKI : K ⊆ I := by
        rintro _ ⟨r,_,rfl⟩
        exact hXI i ω r
      obtain ⟨m,hm⟩ := D.eventually_contains_compact hK hKI
      filter_upwards [eventually_ge_atTop m] with n hn r hr
      exact hm _ (by omega) ⟨r,⟨bot_le,hr⟩,rfl⟩
    obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers t
    obtain ⟨k,hk⟩ := exists_nat_gt (v t ω)
    suffices ∀ᶠ n in atTop, t < τ n ω from this.exists
    filter_upwards [eventually_all.mpr he, eventually_ge_atTop m,eventually_ge_atTop k] with n hn hm' hk'
    have htn : t < scalarInteriorHorizon n := hm.trans_le (scalarInteriorHorizon_monotone hm')
    by_contra! he'
    have hhit := boundedClosedExitTime_touch (q n) _ ω (hqC n ω) (he'.trans_lt htn)
    have hv : v (τ n ω) ω < (scalarInteriorHorizon n:ℝ) := by
      apply ((hvm ω he').trans_lt hk).trans_le
      exact (Nat.cast_le.mpr hk' : (k:ℝ) ≤ n).trans (by simp [scalarInteriorHorizon])
    have gx : 0 < g n (τ n ω) ω := sub_pos.mpr hv
    have xy : 0 < compactVectorSensor (l n) (u n) (Y (τ n ω) ω) :=
      compactVectorSensor_pos_iff.mpr (fun i => hn i _ he')
    exact not_le_of_gt (lt_min gx xy) hhit
  refine ⟨l,u,τ,fun n => ⟨((D.lower_initial _).trans (D.upper_initial _)).le,D.inside _⟩,
    hτ,hM,hCof,hτT,?_,?_⟩
  · intro n i ω t ht
    have h := closedExit_sensor_nonneg_through (q n) _ ω (hqC n ω) (hq₀ n ω) t ht
    exact compactVectorSensor_nonneg_iff.mp (le_min_iff.mp h).2 i
  · intro n i ω t ht
    have h := closedExit_sensor_nonneg_through (q n) _ ω (hqC n ω) (hq₀ n ω) t ht
    have hr : v t ω ≤ (scalarInteriorHorizon n:ℝ) := sub_nonneg.mp (le_min_iff.mp h).1
    have h₀ (j : ι) : 0 ≤ kL j ω t ∧ 0 ≤ kU j ω t :=
      ⟨(hK0 j ω).1 ▸ (kL j ω).mono bot_le,(hK0 j ω).2 ▸ (kU j ω).mono bot_le⟩
    have hi : kL i ω t+kU i ω t ≤ v t ω := Finset.single_le_sum
      (fun j _ => add_nonneg (h₀ j).1 (h₀ j).2) (Finset.mem_univ i)
    exact ⟨(le_add_of_nonneg_right (h₀ i).2).trans (hi.trans hr),
      (le_add_of_nonneg_left (h₀ i).1).trans (hi.trans hr)⟩

#print axioms exists_intrinsicReflected_commonClocks

end ExactSolIPS
