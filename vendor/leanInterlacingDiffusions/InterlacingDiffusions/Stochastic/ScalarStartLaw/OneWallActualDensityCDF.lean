module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityAverage

/-! The actual one-wall continued row has a continuous interior density,
which is also the derivative of its physical CDF in the terminal variable. -/

@[expose] public section
noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "m" => scalarSpeedDensity a b c k
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "H" => relativeDensity G hNull R hc hk
local notation "p" => F.averagedDensity G hNull R D L hb hρ hnoise hc hk

include hq hEnd in
private theorem averagedDensity_continuousOn_compacts {t : ℝ≥0} (ht : 0 < t) (u v : I)
    (huv : u.val ≤ v.val) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₁I : Icc a₁ b₁ ⊆ I) (h₂I : Icc a₂ b₂ ⊆ I)
    (hC : Icc u.val v.val ⊆ Icc a₁ b₁) :
    ContinuousOn (Function.uncurry (p t u v)) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  let A (x : ℝ) := (projIcc a₁ b₁ h₁ x).val
  let B (y : ℝ) := (projIcc a₂ b₂ h₂ y).val
  have hA : Continuous A := continuous_subtype_val.comp continuous_projIcc
  have hB' : Continuous B := continuous_subtype_val.comp continuous_projIcc
  have hAm (z : ℝ) : A z ∈ Icc a₁ b₁ := (projIcc a₁ b₁ h₁ z).property
  let g (w : ℝ × ℝ) (z : ℝ) := m (A z) * H t (A w.1) (A z) (B w.2)
  have hg : Continuous (Function.uncurry g) := by
    refine ((R.speedDensity_continuousOn hc hk).comp_continuous
      (hA.comp continuous_snd) (fun w => h₁I (hAm w.2))).mul ?_
    let T (w : (ℝ × ℝ) × ℝ) := (A w.1.1,A w.2,B w.1.2)
    have hT : Continuous T := (hA.comp continuous_fst.fst).prodMk
      ((hA.comp continuous_snd).prodMk (hB'.comp continuous_fst.snd))
    exact (relativeDensity_continuousOn_compacts G hNull R hc hk ht h₁ h₂ h₁I h₂I).comp_continuous
      hT (fun w => ⟨hAm w.1.1,hAm w.2,(projIcc a₂ b₂ h₂ w.1.2).property⟩)
  have hAvg := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg u.val v.val
  have hAvg' : ContinuousOn (fun w : ℝ × ℝ => ∫ z in Ioc u.val v.val, m z * H t w.1 z w.2)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    refine hAvg.continuousOn.congr (fun w hw => ?_)
    change (∫ z in Ioc u.val v.val, m z * H t w.1 z w.2) = ∫ z in u.val..v.val, g w z
    rw [intervalIntegral.integral_of_le huv]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    simp only [g,A,B,projIcc_of_mem _ hw.1,projIcc_of_mem _ hw.2,
      projIcc_of_mem _ (hC (Ioc_subset_Icc_self hz))]
  have hProb := F.realTimeKernel_Ioc_continuousOn_start G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v huv
  have hMain : ContinuousOn (fun w : ℝ × ℝ => m w.2 * (κ t w.2).real (Ioc u.val v.val))
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    ((R.speedDensity_continuousOn hc hk).mul hProb).comp continuous_snd.continuousOn
      (fun w hw => h₂I hw.2)
  exact (hMain.add hAvg').div_const _

include hq hEnd in
theorem averagedDensity_continuousOn_pair {t : ℝ≥0} (ht : 0 < t) (u v : I)
    (huv : u.val ≤ v.val) : ContinuousOn (Function.uncurry (p t u v)) (I ×ˢ I) := by
  intro w hw
  obtain ⟨a₁,b₁,ha₁,hb₁,h₁I⟩ := scalar_open_interval_margin R.isOpen hw.1
  obtain ⟨a₂,b₂,ha₂,hb₂,h₂I⟩ := scalar_open_interval_margin R.isOpen hw.2
  let A := min a₁ u.val
  let B := max b₁ v.val
  have hAw : A < w.1 := (min_le_left _ _).trans_lt ha₁
  have hwB : w.1 < B := hb₁.trans_le (le_max_left _ _)
  have hAB := hAw.trans hwB
  have hABI : Icc A B ⊆ I := R.ordConnected.out
    (min_rec' (· ∈ I) (h₁I (left_mem_Icc.mpr (ha₁.trans hb₁).le)) u.property)
    (max_rec' (· ∈ I) (h₁I (right_mem_Icc.mpr (ha₁.trans hb₁).le)) v.property)
  have hC : Icc u.val v.val ⊆ Icc A B := Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  have hR := F.averagedDensity_continuousOn_compacts G hNull R D L hb hρ hnoise hc hk hq hEnd
    ht u v huv hAB.le (ha₂.trans hb₂).le hABI h₂I hC
  exact ((hR w ⟨⟨hAw.le,hwB.le⟩,⟨ha₂.le,hb₂.le⟩⟩).continuousAt
    (prod_mem_nhds (Icc_mem_nhds hAw hwB) (Icc_mem_nhds ha₂ hb₂))).continuousWithinAt

include hq hEnd in
theorem averagedDensity_continuousOn_terminal {t : ℝ≥0} (ht : 0 < t) (u v x : I)
    (huv : u.val ≤ v.val) : ContinuousOn (p t u v x.val) I :=
  (F.averagedDensity_continuousOn_pair G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v huv).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨x.property,hy⟩)

include hq hEnd in
theorem absorbedRealCDF_terminal_deriv {t : ℝ≥0} (ht : 0 < t) (u v x y : I)
    (huv : u.val < v.val) :
    HasDerivAt (F.absorbedRealCDF t x.val) (p t u v x.val y.val) y.val := by
  let f := p t u v x.val
  have hf := F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hnoise hc hk hq hEnd
    ht u v x huv.le
  have hDy := (hasDerivAt_const y.val (F.absorbedRealCDF t x.val y.val)).add
    (intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := f) (a := y.val))
      (hf.stronglyMeasurableAtFilter R.isOpen y.val y.property)
      (hf.continuousAt (R.isOpen.mem_nhds y.property)))
  simp only [zero_add] at hDy
  apply hDy.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds y.property] with z hz
  change F.absorbedRealCDF t x.val z = F.absorbedRealCDF t x.val y.val + ∫ r in y.val..z, f r
  have hI (l r : I) (hlr : l.val ≤ r.val) :
      F.absorbedRealCDF t x.val r.val - F.absorbedRealCDF t x.val l.val =
        ∫ w in l.val..r.val, f w := by
    rw [F.absorbedRealCDF_sub_eq_law_Ioc t (Or.inr x.property) l.property r.property hlr,
      ← F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,t) (Or.inr x.property),
      intervalIntegral.integral_of_le hlr]
    exact F.realTimeKernel_Ioc_eq_integral_averagedDensity G hNull R D L hb hρ hnoise hc hk hq hEnd
      ht u v x l r huv hlr
  rcases le_total y.val z with h | h
  · linarith only [hI y ⟨z,hz⟩ h]
  · rw [intervalIntegral.integral_symm z y.val]
    linarith only [hI ⟨z,hz⟩ y h]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
