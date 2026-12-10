module

public import InterlacingDiffusions.Stochastic.FixedWallScaleUniqueness
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallExistence

/-! Construct the actual compact original-coordinate one-wall equation
using the bounded Lipschitz natural-scale coefficient. The continuation
may be projected after the artificial cutoff, preserving its exact clock. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem exists_compactScalarOneWallSolution_of_regular_chart
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b univ)
    (isLower : Bool) (l u : ℝ) (hlu : l < u)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    Nonempty (CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b isLower l u ξ) := by
  let s := scalarScalePrimitive a b l 1
  let inv := scalarScaleInverse a b univ l 1
  let σ (z : ℝ) := scalarScaleDensity a b l 1 (inv z) * Real.sqrt (2 * a (inv z))
  let p := s l
  let q := s u
  let w := if isLower then l else u
  let ws := if isLower then p else q
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hsMono : StrictMono s := fun _ _ h => R.scalePrimitive_strictMonoOn (mem_univ l) h1
    (mem_univ _) (mem_univ _) h
  have hsCont : Continuous s :=
    (contDiffOn_univ.mp (R.scalePrimitive_contDiffOn (mem_univ l) 1)).continuous
  have hpq : p < q := hsMono hlu
  have hw : w ∈ Icc l u := by
    cases isLower
    · change u ∈ Icc l u
      exact ⟨hlu.le,le_rfl⟩
    · change l ∈ Icc l u
      exact ⟨le_rfl,hlu.le⟩
  have hws : ws ∈ Icc p q := by
    cases isLower
    · change q ∈ Icc p q
      exact ⟨hpq.le,le_rfl⟩
    · change p ∈ Icc p q
      exact ⟨le_rfl,hpq.le⟩
  have hsw : s w = ws := by cases isLower <;> rfl
  have hImage : s '' Icc l u = Icc p q :=
    R.scalePrimitive_image_segment (mem_univ l) h1 hlu.le (subset_univ _)
  have hFind {z : ℝ} (hz : z ∈ Icc p q) : ∃ x ∈ Icc l u, s x = z := by
    change z ∈ s '' Icc l u
    rwa [hImage]
  obtain ⟨g,hg,_,_,hJets⟩ := R.exists_scaleInverse_C2_extension (mem_univ l) h1 hlu.le (subset_univ _)
  have hsMem {x : ℝ} (hx : x ∈ Icc l u) : s x ∈ Icc p q :=
    ⟨hsMono.monotone hx.1,hsMono.monotone hx.2⟩
  have hG {x : ℝ} (hx : x ∈ Icc l u) : g (s x) = x :=
    ((hJets (s x) (hsMem hx)).self_of_nhds).trans (R.scaleInverse_scale (mem_univ l) h1 (mem_univ _))
  have hgMono : StrictMonoOn g (Icc p q) := by
    intro x hx y hy hxy
    obtain ⟨z,hz,rfl⟩ := hFind hx
    obtain ⟨w,hw,rfl⟩ := hFind hy
    simpa only [hG hz,hG hw] using hsMono.lt_iff_lt.mp hxy
  have hgw : g ws = w := by rw [← hsw,hG hw]
  have hNoise (z : ℝ) (hz : z ∈ Icc p q) : deriv g z * σ z = Real.sqrt (2 * a (g z)) := by
    obtain ⟨x,hx,rfl⟩ := hFind hz
    rw [(hJets _ hz).deriv_eq,hG hx]
    dsimp only [σ,inv,s]
    rw [R.scaleInverse_scale (mem_univ l) h1 (mem_univ x)]
    exact R.inverseScale_noise (mem_univ l) h1 (mem_univ x)
  have hDrift (z : ℝ) (hz : z ∈ Icc p q) :
      deriv g z * (0 : ℝ) + (1 / 2 : ℝ) * (iteratedDeriv 2 g z * σ z ^ 2) = b (g z) := by
    obtain ⟨x,hx,rfl⟩ := hFind hz
    rw [hG hx]
    simp only [mul_zero,zero_add,show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,
      (hJets _ hz).deriv.deriv_eq]
    dsimp only [σ,inv,s]
    rw [R.scaleInverse_scale (mem_univ l) h1 (mem_univ x),mul_pow,Real.sq_sqrt
      (mul_nonneg (by norm_num) (R.positive x (mem_univ _)).le)]
    calc
      _ = a x * scalarScaleDensity a b l 1 x ^ 2 *
          deriv (deriv (scalarScaleInverse a b univ l 1)) (scalarScalePrimitive a b l 1 x) := by ring
      _ = b x := R.inverseScale_drift (mem_univ l) h1 (mem_univ x)
  have hGder : 0 ≤ deriv g ws := by
    rw [(hJets _ hws).deriv_eq,← hsw,(R.hasDerivAt_scaleInverse (mem_univ l) h1 ⟨w,mem_univ _,rfl⟩).deriv,
      R.scaleInverse_scale (mem_univ l) h1 (mem_univ w)]
    exact inv_nonneg.mpr (scalarScaleDensity_pos a b l h1 w).le
  obtain ⟨L,hL⟩ := R.scaleNoise_lipschitzOn_segment (mem_univ l) h1 (by
    rw [← hImage]
    exact image_mono (subset_univ _))
  have hL' : LipschitzOnWith L σ (Icc p q) := hL
  obtain ⟨K,hK⟩ := scalar_lipschitz_noise_bound hpq.le hL'
  obtain ⟨C⟩ := exists_compactScalarOneWallSolution hB ℱ hBa hind hnull
    (fun _ => 0) σ isLower p q hpq.le 0 (by simp) hL'.continuousOn scalarLinearYWModulus K
    (fun z hz v hv _ => hK z hz v hv) (fun ω => s (ξ ω)) (hsCont.comp_stronglyMeasurable hξa)
    (fun ω => hsMem (hξ ω))
  let Y (t : ℝ≥0) (ω : Ω) := C.path ω t
  let J (z : ℝ) := g (projIcc p q hpq.le z)
  have hJc : Continuous J := hg.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have hJmem (z : ℝ) : J z ∈ Icc l u := by
    obtain ⟨x,hx,hEq⟩ := hFind (projIcc p q hpq.le z).property
    dsimp only [J]
    rw [← hEq,hG hx]
    exact hx
  have hJin (z : ℝ) (hz : z ∈ Icc p q) : J z = g z := by
    simp only [J,projIcc_of_mem _ hz]
  have hLeft : J p = l := (hJin p ⟨le_rfl,hpq.le⟩).trans (hG ⟨le_rfl,hlu.le⟩)
  have hRight : J q = u := (hJin q ⟨hpq.le,le_rfl⟩).trans (hG ⟨hlu.le,le_rfl⟩)
  have hJw : J ws = w := (hJin ws hws).trans hgw
  have hLow (z : ℝ) : J z ≤ l ↔ z ≤ p := by
    constructor
    · intro h
      by_contra! hz
      have hP : p < (projIcc p q hpq.le z : ℝ) := by
        rw [coe_projIcc]
        exact lt_max_of_lt_right (lt_min hpq hz)
      exact not_lt_of_ge h ((hG (show l ∈ Icc l u from ⟨le_rfl,hlu.le⟩)) ▸
        (hgMono ⟨le_rfl,hpq.le⟩ (projIcc p q hpq.le z).property hP))
    · intro hz
      dsimp only [J]
      rw [projIcc_of_le_left _ hz]
      exact (hG (show l ∈ Icc l u from ⟨le_rfl,hlu.le⟩)).le
  have hHigh (z : ℝ) : u ≤ J z ↔ q ≤ z := by
    constructor
    · intro h
      by_contra! hz
      have hP : (projIcc p q hpq.le z : ℝ) < q := by
        rw [coe_projIcc]
        exact max_lt hpq (min_lt_of_right_lt hz)
      exact not_lt_of_ge h ((hG (show u ∈ Icc l u from ⟨hlu.le,le_rfl⟩)) ▸
        (hgMono (projIcc p q hpq.le z).property ⟨hpq.le,le_rfl⟩ hP))
    · intro hz
      dsimp only [J]
      rw [projIcc_of_right_le _ hz]
      exact (hG (show u ∈ Icc l u from ⟨hlu.le,le_rfl⟩)).ge
  let Z (t : ℝ≥0) (ω : Ω) := J (Y t ω)
  let α : ℝ≥0 := (deriv g ws).toNNReal
  let P' (ω : Ω) := α • C.push ω
  have hα : (α : ℝ) = deriv g ws := Real.coe_toNNReal _ hGder
  have hP' (ω : Ω) (t : ℝ≥0) : P' ω t = deriv g ws * C.push ω t := by
    change (α : ℝ) * C.push ω t = _
    rw [hα]
  have hZc (ω : Ω) : Continuous (Z · ω) := hJc.comp (C.path ω).continuous
  have hZa : StronglyAdapted ℱ Z := fun t => hJc.comp_stronglyMeasurable (C.adapted t)
  have hZ0 (ω : Ω) : Z 0 ω = ξ ω := by
    change J (C.path ω 0) = _
    rw [C.initial,hJin _ (hsMem (hξ ω)),hG (hξ ω)]
  have hPa : StronglyAdapted ℱ (fun t ω => P' ω t) := fun t =>
    stronglyMeasurable_const.mul (C.push_adapted t)
  have hWall : ∀ᵐ ω ∂P, ∀ t, if isLower then l ≤ Z t ω else Z t ω ≤ u := by
    apply Eventually.of_forall
    intro ω t
    cases isLower
    · exact (hJmem (Y t ω)).2
    · exact (hJmem (Y t ω)).1
  have hContact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(P' ω).measure, Z t ω = w := by
    filter_upwards [C.contact] with ω h
    rw [show P' ω = α • C.push ω from rfl,StieltjesFunction.measure_smul]
    apply Measure.ae_smul_measure _ α
    filter_upwards [h] with t ht
    change Y t ω = ws at ht
    change J (Y t ω) = w
    rwa [ht]
  let Zc (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t => Z t ω,hZc ω⟩
  refine ⟨⟨Zc,P',hZa,hZ0,hPa,fun ω => continuous_const.mul (C.push_continuous ω),
    fun ω => by rw [hP',C.push_zero,mul_zero],hWall,hContact,?_⟩⟩
  intro T
  let τ := compactScalarOneWallExit isLower p q Y T
  let κ := compactScalarOneWallExit isLower l u Z T
  have hClock : κ = τ := by
    funext ω
    have hs (r : ℝ≥0) : halfLineSensor (!isLower) (if isLower then u else l) Z r ω ≤ 0 ↔
        halfLineSensor (!isLower) (if isLower then q else p) Y r ω ≤ 0 := by
      cases isLower
      · change J (Y r ω) - l ≤ 0 ↔ Y r ω - p ≤ 0
        simpa only [sub_nonpos] using hLow (Y r ω)
      · change u - J (Y r ω) ≤ 0 ↔ q - Y r ω ≤ 0
        simpa only [sub_nonpos] using hHigh (Y r ω)
    simp only [τ,κ,compactScalarOneWallExit,halfLineExitClock,boundedClosedExitTime,hs]
  obtain ⟨S,hSY,hSP⟩ : ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind σ (fun _ => 0)
      isLower (scalarConstantWall ws) τ, S.path = Y ∧ S.push = C.push :=
    C.prefix_equation T
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc p q := by
    rw [hSY]
    filter_upwards [C.wall_bound] with ω h t ht
    have hInit : Y 0 ω ∈ Icc p q := by
      change C.path ω 0 ∈ Icc p q
      rw [C.initial]
      exact hsMem (hξ ω)
    exact compactScalarOneWallExit_prefix_mem isLower p q (C.path ω).continuous hInit h ht
  obtain ⟨U,hUY,hUP⟩ := S.exists_fixedWall_C2_transform g hg hgMono.monotoneOn hws hGder hDom
    (fun z => Real.sqrt (2 * a z)) b hNoise hDrift
  have hPath : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, U.path t ω = Z t ω := by
    filter_upwards [hDom] with ω h t ht
    have ht' : t ≤ τ ω := hClock ▸ ht
    have hm := h t ht'
    rw [hSY] at hm
    rw [hUY,hSY]
    exact (hJin _ hm).symm
  have hPush (ω : Ω) (t : ℝ≥0) : U.push ω t = P' ω t := by
    rw [hUP,hSP,hP']
  have hR : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, if isLower then w ≤ Z t ω else Z t ω ≤ w := by
    filter_upwards [hWall] with ω h t _
    cases isLower <;> exact h t
  have hCont : ∀ᵐ ω ∂P, ∀ᵐ t ∂(P' ω).measure.restrict (Iic (κ ω)),
      Z t ω = w := by
    filter_upwards [hContact] with ω h
    exact ae_restrict_of_ae h
  refine ⟨{
    path := Z
    noise := U.noise
    drift := U.drift
    push := P'
    adapted := hZa
    continuous_path := Eventually.of_forall hZc
    continuous_push := Eventually.of_forall fun ω => continuous_const.mul (C.push_continuous ω)
    push_zero := Eventually.of_forall fun ω => by rw [hP',C.push_zero,mul_zero]
    push_adapted := hPa
    wall_bound := hR
    contact := hCont
    noise_adapted := U.noise_adapted
    noise_continuous := U.noise_continuous
    drift_adapted := U.drift_adapted
    drift_continuous := U.drift_continuous
    drift_integrable := U.drift_integrable
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }, rfl,rfl⟩
  · filter_upwards [U.noise_prefix,hPath] with ω hU hP t ht
    exact (hU t (hClock ▸ ht)).trans (congrArg (fun z => Real.sqrt (2 * a z)) (hP t ht))
  · filter_upwards [U.drift_prefix,hPath] with ω hU hP t ht
    exact (hU t (hClock ▸ ht)).trans (congrArg b (hP t ht))
  · filter_upwards [U.integral_equation,hPath] with ω hU hP t ht
    have h := hU t (hClock ▸ ht)
    rwa [hP t ht,hP 0 bot_le,hPush] at h

end InterlacingDiffusions.Stochastic
