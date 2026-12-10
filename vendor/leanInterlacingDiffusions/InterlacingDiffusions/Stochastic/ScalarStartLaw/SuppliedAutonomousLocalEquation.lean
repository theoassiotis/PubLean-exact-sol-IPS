module

public import InterlacingDiffusions.Stochastic.RandomInitialDualPrefix
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedHorizonEquation
public import InterlacingDiffusions.Stochastic.OneWallInitialLocalizationData

/-! Actual equations on a countable predeath exhaustion determine the same
canonical equation on every finite stopping prefix strictly before death. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ}

/-- Extract the actual original-coefficient equation at a new finite
stopping time by using the supplied local equations on the cofinal charts.
Only path values on the surviving side are used. The time at which an
exhaustion first covers the new stop need never be selected as an adapted
index. -/
theorem exists_unreflectedPrefix_of_exhausting_local_equations
    (hI : MeasurableSet I) (hσ : ContinuousOn σ I) (hb : ContinuousOn b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → X t ω ∈ I)
    (clock : ℕ → Ω → ℝ≥0)
    (S : ∀ n, UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (clock n))
    (hS : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ clock n ω, (S n).path t ω = X t ω)
    (hCofinal : ∀ᵐ ω ∂P, Monotone (fun n => clock n ω) ∧
      ζ ω = ⨆ n, (clock n ω : WithTop ℝ≥0))
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hBefore : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) :
    ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.path t ω = X t ω := by
  have hRepair (n : ℕ) := exists_continuous_adapted_initial_repair ℱ hnull ((S n).path 0)
    ((S n).adapted 0) (S n).path (S n).adapted (S n).continuous_path (EventuallyEq.rfl)
  choose V hVa hV₀ hVS using hRepair
  let W (n : ℕ) (t : ℝ≥0) (ω : Ω) := V n ω (min t (r ω))
  have hWa (n : ℕ) : StronglyAdapted ℱ (W n) := by
    have he : stoppedProcess (fun t ω => V n ω t) (fun ω => (r ω : WithTop ℝ≥0)) = W n := by
      funext t ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
      rfl
    rw [← he]
    exact (hVa n).stoppedProcess (fun ω => (V n ω).continuous) hr
  let Z (t : ℝ≥0) (ω : Ω) := limsup (fun n => W n t ω) atTop
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    exact (Measurable.limsup fun n => (hWa n t).measurable).stronglyMeasurable
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, r ω ≤ clock n ω := by
    filter_upwards [hCofinal,hBefore] with ω ⟨hMono,hSup⟩ hl
    rw [hSup,lt_iSup_iff] at hl
    obtain ⟨n,hn⟩ := hl
    exact (eventually_ge_atTop n).mono fun j hj => (WithTop.coe_lt_coe.mp hn).le.trans (hMono hj)
  have hWMatch : ∀ᵐ ω ∂P, ∀ n, r ω ≤ clock n ω → ∀ t, W n t ω = X (min t (r ω)) ω := by
    filter_upwards [ae_all_iff.mpr hVS,ae_all_iff.mpr hS] with ω hv hs n hn t
    exact (hv n _).trans (hs n _ ((min_le_right t (r ω)).trans hn))
  have hZMatch : ∀ᵐ ω ∂P, ∀ t, Z t ω = X (min t (r ω)) ω := by
    filter_upwards [hWMatch,hCover] with ω hW hC t
    exact (limsup_congr (hC.mono fun n hn => hW n hn t)).trans (limsup_const _)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hWMatch,hCover,hZMatch] with ω hw hc hz
    obtain ⟨n,hn⟩ := hc.exists
    have he : (fun t => Z t ω) = fun t => W n t ω := funext fun t => (hz t).trans (hw n hn t).symm
    rw [he]
    exact (V n ω).continuous.comp (continuous_id.min continuous_const)
  have hZI : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ I := by
    filter_upwards [hLive,hBefore,hZMatch] with ω hl hb hz t
    rw [hz t]
    exact hl _ ((WithTop.coe_le_coe.mpr (min_le_right t (r ω))).trans_lt hb)
  let K (t : ℝ≥0) (ω : Ω) := interiorCoefficient I σ (Z t ω)
  let A (t : ℝ≥0) (ω : Ω) := interiorCoefficient I b (Z t ω)
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((measurable_interiorCoefficient hI hσ).comp (hZa t).measurable).stronglyMeasurable
  have hAa : StronglyAdapted ℱ A := fun t =>
    ((measurable_interiorCoefficient hI hb).comp (hZa t).measurable).stronglyMeasurable
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hZc,hZI] with ω hc hm
    exact (continuousOn_interiorCoefficient hσ).comp_continuous hc hm
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hZc,hZI] with ω hc hm
    exact (continuousOn_interiorCoefficient hb).comp_continuous hc hm
  have hK (n : ℕ) := continuousLocalIto_prefix_locality_imp (hB := hB) (hBa := hBa) (hind := hind)
    K (S n).noise hKa (S n).noise_adapted hKc (S n).noise_continuous
  have hPrefixes (n : ℕ) := (S n).noise_prefix.and ((S n).drift_prefix.and (S n).integral_equation)
  let U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r := {
    path := Z
    noise := K
    drift := A
    adapted := hZa
    continuous_path := hZc
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hAa
    drift_continuous := hAc
    drift_integrable := hAc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := hZI.mono fun _ hm t _ => interiorCoefficient_eq_of_mem σ (hm t)
    drift_prefix := hZI.mono fun _ hm t _ => interiorCoefficient_eq_of_mem b (hm t)
    integral_equation := by
      filter_upwards [hZI,hZMatch,hCover,ae_all_iff.mpr hS,ae_all_iff.mpr hPrefixes,ae_all_iff.mpr hK]
        with ω hi hz hc hs hp hl t ht
      obtain ⟨n,hn⟩ := hc.exists
      have hSame (s : ℝ≥0) (hSr : s ≤ r ω) : Z s ω = (S n).path s ω := by
        rw [hz s,min_eq_left hSr,hs n s (hSr.trans hn)]
      have hNoise (s : ℝ≥0) (hSr : s ≤ r ω) : K s ω = (S n).noise s ω := by
        change interiorCoefficient I σ (Z s ω) = (S n).noise s ω
        rw [interiorCoefficient_eq_of_mem σ (hi s),hSame s hSr,(hp n).1 s (hSr.trans hn)]
      have hDrift : (∫ s in Ioc (0 : ℝ) (t : ℝ), A s.toNNReal ω) =
          ∫ s in Ioc (0 : ℝ) (t : ℝ), (S n).drift s.toNNReal ω := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs'
        have hSrt := (Real.toNNReal_le_iff_le_coe.mpr hs'.2).trans ht
        change interiorCoefficient I b (Z s.toNNReal ω) = (S n).drift s.toNNReal ω
        rw [interiorCoefficient_eq_of_mem b (hi _),hSame _ hSrt,(hp n).2.1 _ (hSrt.trans hn)]
      rw [hSame t ht,hSame 0 bot_le,hDrift,hl n (r ω) hNoise t ht]
      exact (hp n).2.2 t (ht.trans hn) }
  exact ⟨U,hZMatch.mono fun _ h t ht => (h t).trans (by rw [min_eq_left ht])⟩

/-- Obtain the common bounded-stop lower array from the usual sequence of
actual lower equations on the same localizing clocks. The supplied row is
retained on one event for all coordinates and all times through the stop. -/
theorem exists_unreflectedVectorPrefix_of_exhausting_local_equations
    {ι : Type*} [Fintype ι] {Bs : ι → ℝ≥0 → Ω → ℝ}
    {hBs : ∀ i, IsBrownianReal (Bs i) P} {hBsa : ∀ i, StronglyAdapted ℱ (Bs i)}
    {hBsi : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Bs i t ω-Bs i s ω) inferInstance) (ℱ s) P}
    (hI : MeasurableSet I) (hσ : ContinuousOn σ I) (hb : ContinuousOn b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Y : ℝ≥0 → Ω → ι → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ∀ i, Y t ω i ∈ I)
    (clock : ℕ → Ω → ℝ≥0)
    (S : ∀ n i, UnreflectedPrefixEquation P (Bs i) (hBs i) ℱ (hBsa i) (hBsi i) σ b (clock n))
    (hS : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ clock n ω, ∀ i, (S n i).path t ω = Y t ω i)
    (hCofinal : ∀ᵐ ω ∂P, Monotone (fun n => clock n ω) ∧
      ζ ω = ⨆ n, (clock n ω : WithTop ℝ≥0))
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hBefore : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) :
    ∃ U : ∀ i, UnreflectedPrefixEquation P (Bs i) (hBs i) ℱ (hBsa i) (hBsi i) σ b r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i := by
  have hEach (i : ι) := exists_unreflectedPrefix_of_exhausting_local_equations hI hσ hb hnull
    (fun t ω => Y t ω i) ζ (hLive.mono fun _ h t ht => h t ht i) clock (fun n => S n i)
    (fun n => (hS n).mono fun _ h t ht => h t ht i) hCofinal r hr hBefore
  choose U hU using hEach
  exact ⟨U,(ae_all_iff.mpr hU).mono fun _ h t ht i => h i t ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
