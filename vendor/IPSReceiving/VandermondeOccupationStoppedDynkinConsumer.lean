import VandermondeOccupationCutsConsumer

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

theorem vandermonde_finite_stoppingClock_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {η : Ω → ℝ≥0} (hη : IsStoppingTime F (fun ω => (η ω : WithTop ℝ≥0))) :
    Measurable η := by
  simpa only [WithTop.untopD_coe] using hη.measurable'.untopD 0

/-- The exact stopped positive-time mean identity for a smooth state
test on the physical chart with a second cut away from coincidence.
When the physical stop comes before the start, both sides are zero. -/
def HasVandermondeChartDynkin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (l u : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (f : (Fin N → ℝ) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
  ∀ (s : ℝ≥0), 0 < s → ∀ (m : ℕ),
  let τ := vandermondeChartClock X l u T
  let η := vandermondeStrictOccupationClock X τ T s m
  (∫ ω, ∫ r in Ioc (s : ℝ) (η ω : ℝ), realRepulsiveGenerator C f (X r.toNNReal ω) ∂volume ∂μ) =
    ∫ ω, (f (X (η ω) ω) - f (X (min s (η ω)) ω)) ∂μ

private theorem time_cut_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T s : ℝ≥0) (η : Ω → ℝ≥0) (hη : Measurable η) (hηT : ∀ ω, η ω ≤ T)
    (f : ℝ × Ω → ℝ)
    (hI : IntegrableOn f {z | (s : ℝ) < z.1 ∧ z.1 ≤ (η z.2 : ℝ)}
      ((volume.restrict (Ioc 0 (T : ℝ))).prod μ)) :
    (∫ z in {z | (s : ℝ) < z.1 ∧ z.1 ≤ (η z.2 : ℝ)}, f z
      ∂(volume.restrict (Ioc 0 (T : ℝ))).prod μ) =
      ∫ ω, ∫ r in Ioc (s : ℝ) (η ω : ℝ), f (r,ω) ∂volume ∂μ := by
  let D : Set (ℝ × Ω) := {z | (s : ℝ) < z.1 ∧ z.1 ≤ (η z.2 : ℝ)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hη.coe_nnreal_real.comp measurable_snd))
  rw [← integral_indicator hD,integral_prod_symm _ (hI.integrable_indicator hD)]
  congr with ω
  have he : (fun t : ℝ => D.indicator f (t,ω)) =
      (Ioc (s : ℝ) (η ω : ℝ)).indicator (fun t => f (t,ω)) := by
    funext t
    rfl
  rw [he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have hSub : Ioc (s : ℝ) (η ω : ℝ) ⊆ Ioc 0 (T : ℝ) :=
    fun r hr => ⟨(NNReal.coe_nonneg s).trans_lt hr.1,hr.2.trans (by exact_mod_cast hηT ω)⟩
  rw [inter_eq_left.mpr hSub]

/-- Explicit removal of the positive deterministic time cutoff and the
strict gap cutoff. The resulting inverse gaps are integrable jointly
in time and sample up to the physical chart exit. -/
theorem vandermonde_inverseGap_occupation_through_chartClock
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    (C : Coefficients) (I : Set ℝ) (hI : IsOpen I) (hA : ∀ z ∈ I, 0 < C.a z)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hStrict : ∀ᵐ ω ∂μ, ∀ t > 0, StrictMono (X t ω))
    {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I)
    (hInit : ∀ᵐ ω ∂μ, ∀ i, X 0 ω i ∈ Ioo l u)
    (T : ℝ≥0) (hDynkin : HasVandermondeChartDynkin μ C X l u T)
    {i j : Fin N} (hij : i < j) :
    let τ := vandermondeChartClock X l u T
    let ρ := (volume.restrict (Ioc 0 (T : ℝ))).prod μ
    IntegrableOn (fun z : ℝ × Ω => (X z.1.toNNReal z.2 j - X z.1.toNNReal z.2 i)⁻¹)
      {z | z.1 ≤ (τ z.2 : ℝ)} ρ := by
  intro τ ρ
  obtain ⟨φ,hφ,hφ'⟩ := exists_smooth_inverseDiffusionPrimitive_on_segment C I hI hA hseg
  obtain ⟨B,L,hB,hL,hBL⟩ := exists_rankWeighted_chart_bounds (N := N) C hφ l u
  let f := rankWeightedCoordinateTest (N := N) φ
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f := rankWeightedCoordinateTest_contDiff hφ
  let bare := realVectorGenerator C f
  let tilted := realRepulsiveGenerator C f
  have hXm : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc (fun t => ((hXa t).mono (F.le t)).measurable)
  let Xr (z : ℝ × Ω) := X z.1.toNNReal z.2
  have hXrm : Measurable Xr :=
    hXm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hτstop := vandermondeChartClock_isStoppingTime hXa hXc l u T
  have hτ : Measurable τ := vandermonde_finite_stoppingClock_measurable hτstop
  let s (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hsAnti : Antitone s := by
    intro n m hnm
    have he : (n : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (add_le_add he le_rfl)
  let η (n m : ℕ) := vandermondeStrictOccupationClock X τ T (s n) m
  have hηle (n m : ℕ) (ω : Ω) : η n m ω ≤ τ ω := vandermondeStrictOccupationClock_le _ _ _ _ _ _
  have hηstop (n m : ℕ) : IsStoppingTime F (fun ω => (η n m ω : WithTop ℝ≥0)) :=
    vandermondeStrictOccupationClock_isStoppingTime hXa hXc hτstop T (s n) m
  let D : Set (ℝ × Ω) := {z | z.1 ≤ (τ z.2 : ℝ)}
  let Dₙ (n : ℕ) : Set (ℝ × Ω) := {z | (s n : ℝ) < z.1 ∧ z.1 ≤ (τ z.2 : ℝ)}
  let Dₙₘ (n m : ℕ) : Set (ℝ × Ω) := {z | (s n : ℝ) < z.1 ∧ z.1 ≤ (η n m z.2 : ℝ)}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_fst (hτ.coe_nnreal_real.comp measurable_snd)
  have hDnm (n m : ℕ) : MeasurableSet (Dₙₘ n m) :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst
        ((vandermonde_finite_stoppingClock_measurable (hηstop n m)).coe_nnreal_real.comp measurable_snd))
  have hMono : Monotone Dₙ := by
    intro n m hnm z hz
    exact ⟨(NNReal.coe_le_coe.mpr (hsAnti hnm)).trans_lt hz.1,hz.2⟩
  have hMono' (n : ℕ) : Monotone (Dₙₘ n) := by
    intro a b hab z hz
    exact ⟨hz.1,hz.2.trans (NNReal.coe_le_coe.mpr
      (vandermondeStrictOccupationClock_mono X τ T (s n) z.2 hab))⟩
  have hTime : ∀ᵐ z ∂ρ, z.1 ∈ Ioc 0 (T : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hStrict' : ∀ᵐ z ∂ρ, ∀ t > 0, StrictMono (X t z.2) :=
    Measure.quasiMeasurePreserving_snd.ae hStrict
  have hInit' : ∀ᵐ z ∂ρ, ∀ k, X 0 z.2 k ∈ Ioo l u :=
    Measure.quasiMeasurePreserving_snd.ae hInit
  have hCover : (⋃ n, Dₙ n) =ᵐ[ρ] D := by
    filter_upwards [hTime] with z hz
    apply propext
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact hn.2
    · intro hz'
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hz.1
      exact ⟨n,by simpa only [s,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
        using hn,hz'⟩
  have hCover' (n : ℕ) : (⋃ m, Dₙₘ n m) =ᵐ[ρ] Dₙ n := by
    filter_upwards [hStrict'] with z hz
    apply propext
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨hm.1,hm.2.trans (NNReal.coe_le_coe.mpr (hηle n m z.2))⟩
    · intro hz'
      obtain ⟨m,hm⟩ := (vandermondeStrictOccupationClock_eventually_eq (hXc z.2) hz
        (vandermondeChartClock_le X l u T z.2) (hs n)).exists
      exact ⟨m,⟨hz'.1,show z.1 ≤ ((η n m z.2) : ℝ) by
        rw [show η n m z.2 = τ z.2 from hm]
        exact hz'.2⟩⟩
  have hDomStrict : ∀ᵐ z ∂ρ.restrict D, StrictMono (Xr z) := by
    filter_upwards [ae_restrict_of_ae hStrict',ae_restrict_of_ae hTime] with z hS ht
    exact hS z.1.toNNReal (Real.toNNReal_pos.mpr ht.1)
  have hCutState (n m : ℕ) : ∀ᵐ z ∂ρ.restrict (Dₙₘ n m),
      StrictMono (Xr z) ∧ (∀ k, Xr z k ∈ Icc l u) ∧
      vandermondeOccupationThreshold m ≤ vandermonde (Xr z) := by
    filter_upwards [ae_restrict_mem (hDnm n m),ae_restrict_of_ae hStrict',
      ae_restrict_of_ae hInit',ae_restrict_of_ae hTime] with z hz hS hInitz ht
    have hto := Real.coe_toNNReal _ ht.1.le
    have hst : s n < z.1.toNNReal := NNReal.coe_lt_coe.mp (by rw [hto]; exact hz.1)
    have htz : z.1.toNNReal ≤ η n m z.2 := NNReal.coe_le_coe.mp (by rw [hto]; exact hz.2)
    exact ⟨hS z.1.toNNReal ((hs n).trans hst),
      vandermondeChartClock_mem_Icc_through hlu T (hXc z.2) hInitz _
        (htz.trans (hηle n m z.2)),
      vandermonde_ge_through_strictOccupationClock (hXc z.2) T (s n) m hst htz⟩
  let increment (n m : ℕ) (ω : Ω) := f (X (η n m ω) ω) - f (X (min (s n) (η n m ω)) ω)
  have hIncM (n m : ℕ) : Measurable (increment n m) := by
    let hm := vandermonde_finite_stoppingClock_measurable (hηstop n m)
    exact (hf.continuous.measurable.comp (hXm.comp (hm.prodMk measurable_id))).sub
      (hf.continuous.measurable.comp (hXm.comp ((measurable_const.min hm).prodMk measurable_id)))
  have hIncB (n m : ℕ) : ∀ᵐ ω ∂μ, ‖increment n m ω‖ ≤ 2 * B := by
    filter_upwards [hInit] with ω hInitω
    have h₁ := (hBL (X (η n m ω) ω) (vandermondeChartClock_mem_Icc_through hlu T (hXc ω)
      hInitω _ (hηle n m ω))).1
    have h₂ := (hBL (X (min (s n) (η n m ω)) ω)
      (vandermondeChartClock_mem_Icc_through hlu T (hXc ω) hInitω
        (min (s n) (η n m ω)) ((min_le_right _ _).trans (hηle n m ω)))).1
    have hh := (norm_sub_le (f (X (η n m ω) ω)) (f (X (min (s n) (η n m ω)) ω))).trans
      (add_le_add h₁ h₂)
    simpa only [increment,two_mul] using hh
  apply (rankWeighted_inverseGap_occupation_of_stopped_dynkin μ C φ
    (hφ.differentiable (by simp)) (T : ℝ) Xr hXrm D Dₙ Dₙₘ hD hMono hMono' hij
      increment (2 * B) L hL hDomStrict
      (fun n m => (hCutState n m).mono fun z hz =>
        ⟨hz.1,fun k => hA _ (hseg (hz.2.1 k)),fun k => hφ' _ (hz.2.1 k)⟩)
      hCover hCover' ?_).1
  intro n m
  have hBound := hCutState n m
  have hBareI : IntegrableOn (bare ∘ Xr) (Dₙₘ n m) ρ :=
    (integrable_const L).mono'
      (((rankWeighted_bareGenerator_continuous C hφ).measurable.comp hXrm).stronglyMeasurable.aestronglyMeasurable)
      (hBound.mono fun z hz => (hBL (Xr z) hz.2.1).2)
  obtain ⟨M,hM⟩ := exists_rankWeighted_repulsiveGenerator_gap_bound (N := N) C hφ l u
    (show 0 < vandermondeOccupationThreshold m by unfold vandermondeOccupationThreshold; positivity)
  have hTiltI : IntegrableOn (tilted ∘ Xr) (Dₙₘ n m) ρ :=
    (integrable_const M).mono'
      (((measurable_rankWeighted_repulsiveGenerator C hφ).comp hXrm).stronglyMeasurable.aestronglyMeasurable)
      (hBound.mono fun z hz => hM (Xr z) hz.2.1 hz.2.2)
  let hηm := vandermonde_finite_stoppingClock_measurable (hηstop n m)
  let hηT (ω : Ω) := (hηle n m ω).trans (vandermondeChartClock_le X l u T ω)
  refine ⟨(integrable_const (2*B)).mono' (hIncM n m).stronglyMeasurable.aestronglyMeasurable
      (hIncB n m),
    (hIncB n m).mono (fun _ h => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)),
    hBareI,hTiltI,?_,?_⟩
  · filter_upwards [hBound] with z hz
    have hm := (hBL (Xr z) hz.2.1).2
    exact (neg_le_neg hm).trans (by simpa only [Real.norm_eq_abs] using neg_abs_le (bare (Xr z)))
  · have hFub := time_cut_integral_eq μ T (s n) (η n m) hηm hηT (tilted ∘ Xr) hTiltI
    exact hFub.trans (hDynkin f hf (s n) (hs n) m)

#print axioms vandermonde_inverseGap_occupation_through_chartClock

end ExactSolIPS
