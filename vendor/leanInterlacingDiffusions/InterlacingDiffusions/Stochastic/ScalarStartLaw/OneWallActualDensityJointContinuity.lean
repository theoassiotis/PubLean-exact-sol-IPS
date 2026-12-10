module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFTime

/-! The actual one-wall continued density and full CDF are jointly
continuous in positive time and both interior coordinates. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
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

local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc hkDual
local notation "Pos" => Ioi (0 : ℝ)

/-- Continuity of an integral on a compact interval whose two endpoints
vary continuously. The ambient parameter domain may itself be restricted. -/
theorem continuousOn_intervalIntegral_param {X : Type*} [TopologicalSpace X]
    {Q : Set X} {l r : ℝ} (hlr : l ≤ r) {g : X → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Q ×ˢ Icc l r)) {s₀ s₁ : X → ℝ}
    (h₀ : ContinuousOn s₀ Q) (h₁ : ContinuousOn s₁ Q)
    (h₀Q : ∀ x ∈ Q, s₀ x ∈ Icc l r) (h₁Q : ∀ x ∈ Q, s₁ x ∈ Icc l r) :
    ContinuousOn (fun x => ∫ z in s₀ x..s₁ x, g x z) Q := by
  let A (z : ℝ) := (projIcc l r hlr z).val
  let g' (x : Q) (z : ℝ) := g x.val (A z)
  have hA : Continuous A := continuous_subtype_val.comp continuous_projIcc
  let T (w : Q × ℝ) := (w.1.val,A w.2)
  have hT : Continuous T := (continuous_subtype_val.comp continuous_fst).prodMk (hA.comp continuous_snd)
  have hg' : Continuous (Function.uncurry g') := hg.comp_continuous hT
    (fun w => ⟨w.1.property,(projIcc l r hlr w.2).property⟩)
  have hPr : Continuous (fun w : Q × ℝ => ∫ z in (0 : ℝ)..w.2, g' w.1 z) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hg'
  have hPr₀ := hPr.comp (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp h₀))
  have hPr₁ := hPr.comp (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp h₁))
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hPr₁.sub hPr₀ using 1
  funext x
  change (∫ z in s₀ x.val..s₁ x.val, g x.val z) =
    (∫ z in (0 : ℝ)..s₁ x.val, g' x z) - ∫ z in (0 : ℝ)..s₀ x.val, g' x z
  have hCont : Continuous (g' x) := hg'.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_interval_sub_left
    (hCont.intervalIntegrable 0 (s₁ x.val)) (hCont.intervalIntegrable 0 (s₀ x.val))]
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' := uIcc_subset_Icc (h₀Q x.val x.property) (h₁Q x.val x.property) hz
  simp only [g',A,projIcc_of_mem _ hz']

include G hNull R D L hb hρ hnoise hc hk hq hEnd in
theorem absorbedRealCDF_joint_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => F.absorbedRealCDF w.1.toNNReal w.2.1 w.2.2)
      (Pos ×ˢ (I ×ˢ I)) := by
  intro w hw
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen hw.2.1
  let A := min l c
  let B := max r c
  have hA : A < w.2.1 := (min_le_left _ _).trans_lt hl
  have hB' : w.2.1 < B := hr.trans_le (le_max_left _ _)
  have hAB := (hA.trans hB').le
  have hABI : Icc A B ⊆ I := R.ordConnected.out
    (min_rec' (· ∈ I) (hI (left_mem_Icc.mpr (hl.trans hr).le)) hc)
    (max_rec' (· ∈ I) (hI (right_mem_Icc.mpr (hl.trans hr).le)) hc)
  let Q := Pos ×ˢ (Icc A B ×ˢ I)
  have hwQ : w ∈ Q := ⟨hw.1,⟨hA.le,hB'.le⟩,hw.2.2⟩
  have hNear : Q ∈ 𝓝 w :=
    prod_mem_nhds (Ioi_mem_nhds hw.1) (prod_mem_nhds (Icc_mem_nhds hA hB') (R.isOpen.mem_nhds hw.2.2))
  let g (v : ℝ × ℝ × ℝ) (z : ℝ) := -phat v.1 v.2.2 z
  have hg : ContinuousOn (Function.uncurry g) (Q ×ˢ Icc A B) := by
    intro v hv
    let T (u : (ℝ × ℝ × ℝ) × ℝ) := (u.1.1,u.1.2.2,u.2)
    have hT : Continuous T := continuous_fst.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd)
    exact (((actualLifetimeRegularDensityReal_continuousAt G R.dual hNull hc hkDual
      (z := T v) hv.1.1 hv.1.2.2 (hABI hv.2)).neg.comp (hT.continuousAt (x := v)))).continuousWithinAt
  have hJ := continuousOn_intervalIntegral_param hAB hg
    (s₀ := fun _ => c) (s₁ := fun v => v.2.1) continuousOn_const continuous_snd.fst.continuousOn
    (fun _ _ => ⟨min_le_right _ _,le_max_right _ _⟩) (fun v hv => hv.2.1)
  have hReference : ContinuousAt (fun v : ℝ × ℝ × ℝ => F.absorbedRealCDF v.1.toNNReal c v.2.2) w := by
    let T (v : ℝ × ℝ × ℝ) := (v.1.toNNReal,v.2.2)
    have hT : Continuous T := (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd.snd
    have h0 : ContinuousAt (fun v : ℝ≥0 × ℝ => F.absorbedRealCDF v.1 c v.2) (T w) :=
      F.absorbedRealCDF_continuousAt_time_terminal R D ⟨c,Or.inr hc⟩
        (Real.toNNReal_pos.mpr hw.1) ⟨w.2.2,hw.2.2⟩
    exact h0.comp (hT.continuousAt (x := w))
  refine ((hReference.add ((hJ w hwQ).continuousAt hNear)).congr ?_).continuousWithinAt
  filter_upwards [hNear] with v hv
  have hSeg : uIcc c v.2.1 ⊆ Icc A B :=
    uIcc_subset_Icc ⟨min_le_right _ _,le_max_right _ _⟩ hv.2.1
  have hTemp : ContinuousOn (g v) (uIcc c v.2.1) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hv,hSeg hz⟩)
  have hInc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => F.absorbedRealCDF v.1.toNNReal x v.2.2)
    (fun z hz => F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
      (Real.toNNReal_pos.mpr hv.1) ⟨z,hABI (hSeg hz)⟩ ⟨v.2.2,hv.2.2⟩)
    hTemp.intervalIntegrable
  change F.absorbedRealCDF v.1.toNNReal c v.2.2 + (∫ z in c..v.2.1, g v z) =
    F.absorbedRealCDF v.1.toNNReal v.2.1 v.2.2
  linarith only [hInc]

theorem relativeDensity_joint_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ => H w.1.toNNReal w.2.1 w.2.2.1 w.2.2.2)
      (Pos ×ˢ (I ×ˢ (I ×ˢ I))) := by
  intro w hw
  obtain ⟨l₀,r₀,hl₀,hr₀,hI₀⟩ := scalar_open_interval_margin R.isOpen hw.2.1
  obtain ⟨l₁,r₁,hl₁,hr₁,hI₁⟩ := scalar_open_interval_margin R.isOpen hw.2.2.1
  let A := min l₀ l₁
  let B := max r₀ r₁
  have hA₀ : A < w.2.1 := (min_le_left _ _).trans_lt hl₀
  have hB₀ : w.2.1 < B := hr₀.trans_le (le_max_left _ _)
  have hA₁ : A < w.2.2.1 := (min_le_right _ _).trans_lt hl₁
  have hB₁ : w.2.2.1 < B := hr₁.trans_le (le_max_right _ _)
  have hAB := (hA₀.trans hB₀).le
  have hABI : Icc A B ⊆ I := R.ordConnected.out
    (min_rec' (· ∈ I) (hI₀ (left_mem_Icc.mpr (hl₀.trans hr₀).le))
      (hI₁ (left_mem_Icc.mpr (hl₁.trans hr₁).le)))
    (max_rec' (· ∈ I) (hI₀ (right_mem_Icc.mpr (hl₀.trans hr₀).le))
      (hI₁ (right_mem_Icc.mpr (hl₁.trans hr₁).le)))
  let Q := Pos ×ˢ (Icc A B ×ˢ (Icc A B ×ˢ I))
  have hwQ : w ∈ Q := ⟨hw.1,⟨hA₀.le,hB₀.le⟩,⟨hA₁.le,hB₁.le⟩,hw.2.2.2⟩
  have hNear : Q ∈ 𝓝 w := prod_mem_nhds (Ioi_mem_nhds hw.1)
    (prod_mem_nhds (Icc_mem_nhds hA₀ hB₀)
      (prod_mem_nhds (Icc_mem_nhds hA₁ hB₁) (R.isOpen.mem_nhds hw.2.2.2)))
  let g (v : ℝ × ℝ × ℝ × ℝ) (z : ℝ) := -deriv (fun s => phat v.1 s z) v.2.2.2
  have hg : ContinuousOn (Function.uncurry g) (Q ×ˢ Icc A B) := by
    let T (v : (ℝ × ℝ × ℝ × ℝ) × ℝ) := ((v.1.1,v.2),v.1.2.2.2)
    have hT : Continuous T :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd.snd.snd
    let d (v : (ℝ × ℝ) × ℝ) := -deriv (fun x => phat v.1.1 x v.1.2) v.2
    have hd : ContinuousOn d ((Pos ×ˢ I) ×ˢ I) :=
      (actualLifetimeRegularDensityReal_joint_start_derivs G R.dual hNull hc hkDual).1.neg
    have hMap : MapsTo T (Q ×ˢ Icc A B) ((Pos ×ˢ I) ×ˢ I) :=
      fun v hv => ⟨⟨hv.1.1,hABI hv.2⟩,hv.1.2.2.2⟩
    change ContinuousOn (d ∘ T) (Q ×ˢ Icc A B)
    exact hd.comp hT.continuousOn hMap
  have hJ := continuousOn_intervalIntegral_param hAB hg (s₀ := fun v => v.2.2.1)
    (s₁ := fun v => v.2.1) continuous_snd.snd.fst.continuousOn continuous_snd.fst.continuousOn
    (fun _ hv => hv.2.2.1) (fun _ hv => hv.2.1)
  exact ((hJ w hwQ).continuousAt hNear).continuousWithinAt

include hq hEnd in
theorem averagedDensity_joint_continuousOn (u v : I) (huv : u.val ≤ v.val) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => p w.1.toNNReal u v w.2.1 w.2.2)
      (Pos ×ˢ (I ×ˢ I)) := by
  let Q := Pos ×ˢ (I ×ˢ I)
  let S := Ioc u.val v.val
  let g (w : ℝ × ℝ × ℝ) (z : ℝ) := m z * H w.1.toNNReal w.2.1 z w.2.2
  have hC := R.ordConnected.out u.property v.property
  have hg : ContinuousOn (Function.uncurry g) (Q ×ˢ Icc u.val v.val) := by
    refine ((R.speedDensity_continuousOn hc hk).comp continuous_snd.continuousOn
      (fun _ hw => hC hw.2)).mul ?_
    let T (w : (ℝ × ℝ × ℝ) × ℝ) := (w.1.1,w.1.2.1,w.2,w.1.2.2)
    have hT : Continuous T := continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd))
    let d (z : ℝ × ℝ × ℝ × ℝ) := H z.1.toNNReal z.2.1 z.2.2.1 z.2.2.2
    have hd : ContinuousOn d (Pos ×ˢ (I ×ˢ (I ×ˢ I))) :=
      relativeDensity_joint_continuousOn G hNull R hc hk
    have hMap : MapsTo T (Q ×ˢ Icc u.val v.val) (Pos ×ˢ (I ×ˢ (I ×ˢ I))) :=
      fun _ hw => ⟨hw.1.1,hw.1.2.1,hC hw.2,hw.1.2.2⟩
    change ContinuousOn (d ∘ T) (Q ×ˢ Icc u.val v.val)
    exact hd.comp hT.continuousOn hMap
  have hAvg := continuousOn_intervalIntegral_param huv hg (s₀ := fun _ => u.val)
    (s₁ := fun _ => v.val) continuousOn_const continuousOn_const
    (fun _ _ => left_mem_Icc.mpr huv) (fun _ _ => right_mem_Icc.mpr huv)
  simp only [intervalIntegral.integral_of_le huv] at hAvg
  have hCDF (z : I) : ContinuousOn (fun w : ℝ × ℝ × ℝ => F.absorbedRealCDF w.1.toNNReal w.2.2 z.val) Q :=
    (F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd).comp
      (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_const)).continuousOn
      (fun _ hw => ⟨hw.1,hw.2.2,z.property⟩)
  have hProb : ContinuousOn (fun w : ℝ × ℝ × ℝ => (κ w.1.toNNReal w.2.2).real S) Q := by
    refine ((hCDF v).sub (hCDF u)).congr (fun w hw => ?_)
    rw [show κ w.1.toNNReal w.2.2 = F.law ⟨w.2.2,Or.inr hw.2.2⟩ w.1.toNNReal from
      F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (w.2.2,w.1.toNNReal) (Or.inr hw.2.2)]
    exact (F.absorbedRealCDF_sub_eq_law_Ioc w.1.toNNReal (Or.inr hw.2.2)
      u.property v.property huv).symm
  have hMain := ((R.speedDensity_continuousOn hc hk).comp continuous_snd.snd.continuousOn
    (fun (w : ℝ × ℝ × ℝ) (hw : w ∈ Q) => hw.2.2)).mul hProb
  exact (hMain.add hAvg).div_const _

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
