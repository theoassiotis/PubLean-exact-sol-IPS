import VandermondeZeroDynamicsStoppedBracketConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

open Filter MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

private theorem boundedClosedExitTime_mono_horizon_sensor
    {Ω : Type*} {f g : ℝ≥0 → Ω → ℝ} {T U : ℝ≥0} (hTU : T ≤ U) (ω : Ω)
    (hfg : ∀ r, g r ω ≤ 0 → f r ω ≤ 0) :
    boundedClosedExitTime f T ω ≤ boundedClosedExitTime g U ω := by
  apply le_csInf ⟨U,Or.inr (mem_singleton U)⟩
  intro r hr
  rcases hr with hr | hr
  · by_cases hrt : r ≤ T
    · apply csInf_le ⟨0,fun _ _ => bot_le⟩
      exact Or.inl ⟨hrt,hfg r hr.2⟩
    · exact (boundedClosedExitTime_le f T ω).trans (le_of_not_ge hrt)
  · exact (boundedClosedExitTime_le f T ω).trans
      (hTU.trans_eq (mem_singleton_iff.mp hr).symm)

private theorem vandermondeChartSensor_pos_iff {N : ℕ} {l u : ℝ} (hlu : l < u)
    (z : Fin N → ℝ) : 0 < vandermondeChartSensor l u z ↔ ∀ i, z i ∈ Ioo l u := by
  refine ⟨?_,vandermondeChartSensor_pos hlu⟩
  intro hz i
  have hp := (pi_norm_lt_iff (half_pos (sub_pos.mpr hlu))).mp (sub_pos.mp hz) i
  change |z i - (l + u)/2| < (u-l)/2 at hp
  exact ⟨by linarith [(abs_lt.mp hp).1],by linarith [(abs_lt.mp hp).2]⟩

theorem vandermondeChartClock_mono_chart_horizon {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) {l u l' u' : ℝ} (hlu : l < u)
    (hl : l' ≤ l) (hu : u ≤ u') {T U : ℝ≥0} (hTU : T ≤ U) (ω : Ω) :
    vandermondeChartClock X l u T ω ≤ vandermondeChartClock X l' u' U ω := by
  apply boundedClosedExitTime_mono_horizon_sensor hTU
  intro r hNew
  exact le_of_not_gt fun hOld => (not_lt_of_ge hNew)
    (vandermondeChartSensor_pos ((hl.trans_lt hlu).trans_le hu)
      (fun k => ⟨hl.trans_lt ((vandermondeChartSensor_pos_iff hlu _).mp hOld k).1,
        ((vandermondeChartSensor_pos_iff hlu _).mp hOld k).2.trans_le hu⟩))

theorem vandermondeStrictOccupationClock_mono_chart_horizon_threshold
    {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N → ℝ) {τ υ : Ω → ℝ≥0}
    {T U s : ℝ≥0} (hTU : T ≤ U) {m n : ℕ} (hmn : m ≤ n)
    (ω : Ω) (hτ : τ ω ≤ υ ω) :
    vandermondeStrictOccupationClock X τ T s m ω ≤
      vandermondeStrictOccupationClock X υ U s n ω := by
  unfold vandermondeStrictOccupationClock
  apply min_le_min hτ
  apply add_le_add le_rfl
  apply boundedClosedExitTime_mono_horizon_sensor hTU
  intro r hr
  have hmn' : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
  have hθ : vandermondeOccupationThreshold n ≤ vandermondeOccupationThreshold m :=
    one_div_le_one_div_of_le (by positivity) (add_le_add hmn' le_rfl)
  exact sub_nonpos.mpr ((sub_nonpos.mp hr).trans hθ)

private theorem vandermondeChartClock_gt_of_prefix
    {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → Fin N → ℝ}
    {l u : ℝ} (hlu : l < u) {t T : ℝ≥0} (ht : t < T) {ω : Ω}
    (hXc : Continuous (fun r => X r ω))
    (hPrefix : ∀ r ≤ t, ∀ k, X r ω k ∈ Ioo l u) :
    t < vandermondeChartClock X l u T ω := by
  by_contra! h
  have hTouch := boundedClosedExitTime_touch (fun r ξ => vandermondeChartSensor l u (X r ξ)) T ω
    ((vandermondeChartSensor_continuous l u).comp hXc) (h.trans_lt ht)
  exact (not_le_of_gt (vandermondeChartSensor_pos hlu (hPrefix _ h))) hTouch

/-- A single increasing sequence of physical charts and positive-gap
thresholds supplies all finite shifted localization intervals. -/
theorem vandermonde_exists_cofinal_occupationClocks
    {Ω : Type*} {N : ℕ} {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hI : ∀ ω t i, X t ω i ∈ I)
    (hStrict : ∀ ω t, 0 < t → StrictMono (X t ω))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I)
    (s : ℝ≥0) (hs : 0 < s) :
    ∃ n₀ : ℕ,
      let l (n : ℕ) := E.lower (n₀+n)
      let u (n : ℕ) := E.upper (n₀+n)
      let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0)+1
      let η (n : ℕ) := vandermondeStrictOccupationClock X (vandermondeChartClock X (l n) (u n) (T n))
        (T n) s n
      (∀ n i, x i ∈ Ioo (l n) (u n)) ∧
      (∀ ω, Monotone (fun n => η n ω)) ∧
      ∀ ω (t : ℝ≥0), ∃ n, s+t < η n ω := by
  obtain ⟨n₀,h₀⟩ := E.eventually_contains_compact (Set.finite_range x).isCompact (by rintro _ ⟨i,rfl⟩; exact hx i)
  refine ⟨n₀,?_⟩
  dsimp only
  let l (n : ℕ) := E.lower (n₀+n)
  let u (n : ℕ) := E.upper (n₀+n)
  let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0)+1
  let τ (n : ℕ) := vandermondeChartClock X (l n) (u n) (T n)
  let η (n : ℕ) := vandermondeStrictOccupationClock X (τ n) (T n) s n
  have hT : Monotone T := by
    intro m n hmn
    exact add_le_add (by exact_mod_cast hmn) le_rfl
  have hlu (n : ℕ) : l n < u n := (E.lower_initial _).trans (E.upper_initial _)
  have hτ (ω : Ω) : Monotone (fun n => τ n ω) := by
    intro m n hmn
    exact vandermondeChartClock_mono_chart_horizon X (hlu m)
      (E.lower_antitone (Nat.add_le_add_left hmn n₀))
      (E.upper_monotone (Nat.add_le_add_left hmn n₀)) (hT hmn) ω
  have hη (ω : Ω) : Monotone (fun n => η n ω) :=
    fun m n hmn => vandermondeStrictOccupationClock_mono_chart_horizon_threshold X (hT hmn) hmn ω (hτ ω hmn)
  refine ⟨fun n i => h₀ _ (Nat.le_add_right _ _) (Set.mem_range_self i),hη,?_⟩
  intro ω t
  let R := s+t
  let K : Set ℝ := ⋃ j : Fin N, (fun r => X r ω j) '' Icc (0 : ℝ≥0) R
  have hK : IsCompact K := isCompact_iUnion fun j =>
    isCompact_Icc.image ((continuous_apply j).comp (hXc ω))
  have hKI : K ⊆ I := by
    intro y hy
    obtain ⟨j,r,_,rfl⟩ := mem_iUnion.mp hy
    exact hI ω r j
  obtain ⟨n₁,hn₁⟩ := E.eventually_contains_compact hK hKI
  obtain ⟨k,hk⟩ := exists_nat_gt R
  let n := max k n₁
  have hRt : R < T n := (hk.trans_le (by exact_mod_cast le_max_left k n₁)).trans
    (lt_add_of_pos_right (n : ℝ≥0) zero_lt_one)
  have hPrefix (r : ℝ≥0) (hr : r ≤ R) (j : Fin N) : X r ω j ∈ Ioo (l n) (u n) :=
    hn₁ _ ((le_max_right _ _).trans (Nat.le_add_left _ _))
      (mem_iUnion.mpr ⟨j,r,⟨bot_le,hr⟩,rfl⟩)
  have hPhysical : R < τ n ω := vandermondeChartClock_gt_of_prefix (hlu n) hRt (hXc ω) hPrefix
  obtain ⟨m,hm⟩ := (vandermondeStrictOccupationClock_eventually_eq (hXc ω) (hStrict ω)
    (vandermondeChartClock_le X (l n) (u n) (T n) ω) hs).exists
  let d := max m n
  have he : vandermondeStrictOccupationClock X (τ n) (T n) s m ω ≤ η d ω :=
    vandermondeStrictOccupationClock_mono_chart_horizon_threshold X
      (hT (le_max_right _ _)) (le_max_left _ _) ω (hτ ω (le_max_right _ _))
  have he' : τ n ω ≤ η d ω := by
    change vandermondeStrictOccupationClock X (τ n) (T n) s m ω = τ n ω at hm
    rwa [hm] at he
  exact ⟨d,hPhysical.trans_le he'⟩

#print axioms vandermonde_exists_cofinal_occupationClocks

end ExactSolIPS
