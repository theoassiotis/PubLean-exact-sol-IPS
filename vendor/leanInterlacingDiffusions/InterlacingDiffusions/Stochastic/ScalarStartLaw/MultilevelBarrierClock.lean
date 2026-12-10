module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperClock

/-! The first collision of a row used as a barrier in (32). -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The internal barrier rows of an array with top index `N`.
A row indexed by `n` contains `n+1` particles. -/
def BarrierRow (N : ℕ) := {n : ℕ // 1 ≤ n ∧ n < N}

instance (N : ℕ) : Finite (BarrierRow N) :=
  Finite.of_injective (fun n : BarrierRow N => (⟨n.val,n.property.2⟩ : Fin N))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

/-- The literal first collision over rows 2 through the penultimate
row, with the empty infimum equal to infinity. -/
def gtFirstBarrierCollisionTime (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (N : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ n : BarrierRow N, reflectedFirstCollisionTime (X n.val) ω

omit [MeasurableSpace Ω] in
theorem reflectedFirstCollisionTime_eq_top_iff_injective {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) (hC : Continuous (fun t => X t ω)) :
    reflectedFirstCollisionTime X ω = ⊤ ↔ ∀ t, Function.Injective (X t ω) := by
  constructor
  · intro h t
    by_contra! ht
    have hLive := (lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hC).mp
      (h ▸ WithTop.coe_lt_top t)
    exact hLive ⟨t,le_rfl,ht⟩
  · intro h
    by_contra! hn
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hn
    have hLive : ω ∉ collisionEvent X t := by
      rintro ⟨s,_,hs⟩
      exact hs (h s)
    have hLt := (lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hC).mpr hLive
    exact lt_irrefl (t : WithTop ℝ≥0) (ht ▸ hLt)

omit [MeasurableSpace Ω] in
theorem gtFirstBarrierCollisionTime_eq_top_iff
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω)) :
    gtFirstBarrierCollisionTime X N ω = ⊤ ↔
      ∀ n : BarrierRow N, ∀ t, Function.Injective (X n.val t ω) := by
  rw [gtFirstBarrierCollisionTime, iInf_eq_top]
  exact forall_congr' fun n => reflectedFirstCollisionTime_eq_top_iff_injective (X n.val) ω (hC n)

/-- Continuous physical rows with an all-time strict ranking give
an infinite lifetime, even when an outer endpoint is attainable. -/
theorem ae_gtFirstBarrierCollisionTime_eq_top
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ)
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => X n.val t ω))
    (hStrict : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, ∀ t, StrictMono (X n.val t ω)) :
    ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X N ω = ⊤ := by
  filter_upwards [ae_all_iff.mpr hC, ae_all_iff.mpr hStrict] with ω hc hs
  exact (gtFirstBarrierCollisionTime_eq_top_iff X N ω hc).mpr
    (fun n t => (hs n t).injective)

/-- The literal barrier clock is a stopping time in the supplied
filtration. The finite row set needs no right-continuity assumption. -/
theorem gtFirstBarrierCollisionTime_isStoppingTime
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val))
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => X n.val t ω))
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z) :
    IsStoppingTime ℱ (gtFirstBarrierCollisionTime X N) := by
  intro t
  have hEq : {ω | gtFirstBarrierCollisionTime X N ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ n : BarrierRow N, {ω | reflectedFirstCollisionTime (X n.val) ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      cases isEmpty_or_nonempty (BarrierRow N) with
      | inl hE =>
          let _ := hE
          have hTop : (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
            simpa [gtFirstBarrierCollisionTime] using h
          exact (WithTop.coe_ne_top (top_le_iff.mp hTop)).elim
      | inr hN =>
          let _ := hN
          let clock (n : BarrierRow N) := reflectedFirstCollisionTime (X n.val) ω
          obtain ⟨n,_,hn⟩ := Set.exists_min_image (Set.univ : Set (BarrierRow N)) clock
            Set.finite_univ Set.univ_nonempty
          have hMin : clock n ≤ gtFirstBarrierCollisionTime X N ω :=
            le_iInf fun k => hn k trivial
          exact ⟨n,hMin.trans h⟩
    · rintro ⟨n,hn⟩
      exact (iInf_le (fun n : BarrierRow N => reflectedFirstCollisionTime (X n.val) ω) n).trans hn
  rw [hEq]
  exact MeasurableSet.iUnion fun n =>
    reflectedFirstCollisionTime_isStoppingTime (X n.val) (hA n) (hC n) hNull t

omit [MeasurableSpace Ω] in
/-- Continuity carries agreement before the supplied stopping time
up to a finite candidate collision. A strictly ordered comparator
therefore rules out any finite first barrier collision. -/
theorem gtFirstBarrierCollisionTime_eq_top_of_predeath_agreement
    (X Y : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hX : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω))
    (hY : ∀ n : BarrierRow N, Continuous (fun t => Y n.val t ω))
    (hInit : ∀ n : BarrierRow N, X n.val 0 ω = Y n.val 0 ω)
    (hBefore : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
      ∀ n : BarrierRow N, X n.val t ω = Y n.val t ω)
    (hStrict : ∀ n : BarrierRow N, ∀ t, StrictMono (Y n.val t ω)) :
    gtFirstBarrierCollisionTime X N ω = ⊤ := by
  by_contra! h
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
  have hAt (n : BarrierRow N) : X n.val t ω = Y n.val t ω := by
    by_cases h₀ : t = 0
    · rw [h₀]
      exact hInit n
    · have he : EqOn (fun r => X n.val r ω) (fun r => Y n.val r ω) (Iio t) :=
        fun r hr => hBefore r (ht.symm ▸ WithTop.coe_lt_coe.mpr hr) n
      apply (he.closure (hX n) (hY n))
      rw [closure_Iio' ⟨0,pos_of_ne_zero h₀⟩]
      exact le_rfl
  have hLive (n : BarrierRow N) : ω ∉ collisionEvent (X n.val) t := by
    rintro ⟨s,hs,hC⟩
    have hEq : X n.val s ω = Y n.val s ω := by
      obtain hh | rfl := hs.lt_or_eq
      · exact hBefore s (ht.symm ▸ WithTop.coe_lt_coe.mpr hh) n
      · exact hAt n
    exact hC (hEq.symm ▸ (hStrict n s).injective)
  cases isEmpty_or_nonempty (BarrierRow N) with
  | inl hE =>
      let _ := hE
      simp [gtFirstBarrierCollisionTime] at h
  | inr hN =>
      let _ := hN
      let clock (n : BarrierRow N) := reflectedFirstCollisionTime (X n.val) ω
      obtain ⟨n,_,hn⟩ := Set.exists_min_image (Set.univ : Set (BarrierRow N)) clock
        Set.finite_univ Set.univ_nonempty
      have hMin : clock n = gtFirstBarrierCollisionTime X N ω := by
        apply le_antisymm
        · exact le_iInf fun k => hn k trivial
        · exact iInf_le clock n
      have hl := (lt_reflectedFirstCollisionTime_iff_of_continuous (X n.val) t ω (hX n)).mpr (hLive n)
      exact lt_irrefl (t : WithTop ℝ≥0) (hMin.trans ht.symm ▸ hl)


end InterlacingDiffusions.Stochastic.ScalarStartLaw
