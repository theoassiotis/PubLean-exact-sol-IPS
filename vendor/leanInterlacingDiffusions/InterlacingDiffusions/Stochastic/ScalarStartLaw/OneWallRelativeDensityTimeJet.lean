module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualRelativeDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityCJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity

/-! Positive-time derivatives of the actual continued primal density
differences, obtained from the joint dual C row. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "dualScale" => (1/(a c*k))
local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc hkDual

private theorem compact_hasDerivAt_intervalIntegral {l u t : ℝ} (ht : 0 < t)
    {f d : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (uIcc l u ×ˢ Ioi (0 : ℝ)))
    (hd : ContinuousOn (uncurry d) (uIcc l u ×ˢ Ioi (0 : ℝ)))
    (hDeriv : ∀ z ∈ uIcc l u, ∀ r > 0, HasDerivAt (f z) (d z r) r) :
    HasDerivAt (fun r => ∫ z in l..u, f z r) (∫ z in l..u, d z t) t := by
  rcases le_total l u with hlu | hul
  · rw [uIcc_of_le hlu] at hf hd hDeriv
    exact hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi hlu ht hf hd hDeriv
  · rw [uIcc_comm, uIcc_of_le hul] at hf hd hDeriv
    have h := (hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi hul ht hf hd hDeriv).neg
    rw [← intervalIntegral.integral_symm] at h
    exact h.congr_of_eventuallyEq (.of_forall fun r => intervalIntegral.integral_symm u l)

local notation "integrand" => fun s y z => -deriv (fun v => phat s v z) y
local notation "timeDerivative" => fun s y z => deriv (fun r => integrand r y z) s

include G R hNull hc hk in
/-- Genuine time differentiation and joint continuity of the dual mixed
integrand used by the actual continued primal density differences. -/
theorem relativeDensityIntegrand_timeDerivative :
    (∀ (t : ℝ), 0 < t → ∀ y ∈ I, ∀ z ∈ I,
      HasDerivAt (fun r => integrand r y z) (timeDerivative t y z) t) ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => integrand p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => timeDerivative p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  let m := scalarScaleDensity a (fun z => deriv a z-b z) c dualScale
  obtain ⟨J,_⟩ := exists_actualLifetimeRegularDensityReal_CEntry_joint_jets G R.dual hNull hc hkDual
  have hEq (z : I) (r y : ℝ) :
      m y * scalarBlockCEntry a (fun s => deriv a s-b s) c dualScale
          (fun s v => phat s v z.val) r y = integrand r y z.val := by
    dsimp [m,scalarBlockCEntry]
    have hm := (scalarScaleDensity_pos a (fun s => deriv a s-b s) c hkDual y).ne'
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hm,neg_one_mul]
  have hD (z : I) (y : I) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun r => integrand r y.val z.val) (m y.val * (J.jets z).time t y.val) t := by
    have h := ((J.jets z).hasDerivAt_time t y.val ⟨ht,y.property⟩).const_mul (m y.val)
    exact h.congr_of_eventuallyEq (.of_forall fun s => (hEq z s y.val).symm)
  let Dom := (Ioi (0 : ℝ) ×ˢ I) ×ˢ I
  let e (p : Dom) : (ℝ × ℝ) × I := (p.val.1,⟨p.val.2,p.property.2⟩)
  have he : Continuous e :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hE (p : Dom) : e p ∈ (Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I) :=
    ⟨p.property.1,mem_univ _⟩
  have hm : Continuous (fun p : Dom => m p.val.1.2) :=
    (R.dual.scaleDensity_continuousOn hc dualScale).comp_continuous
      (continuous_fst.comp continuous_subtype_val).snd (fun p => p.property.1.2)
  refine ⟨fun t ht y hy z hz => (hD ⟨z,hz⟩ ⟨y,hy⟩ t ht).differentiableAt.hasDerivAt,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hm.mul (J.value.comp_continuous he hE)).congr
      (fun p => hEq (e p).2 p.val.1.1 p.val.1.2)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hm.mul (J.time.comp_continuous he hE)).congr
      (fun p => (hD (e p).2 ⟨p.val.1.2,p.property.1.2⟩ p.val.1.1 p.property.1.1).deriv.symm)

include G R hNull hc hk in
/-- The joint dual C row gives the actual time derivative of the
signed difference of continued primal densities at two interior starts. -/
theorem relativeDensity_hasDerivAt_time (x u y : I) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => relativeDensity G hNull R hc hk r.toNNReal x.val u.val y.val)
      (∫ z in u.val..x.val, deriv (fun r => -deriv (fun v => phat r v z) y.val) t) t := by
  let K := uIcc u.val x.val
  have hKI : K ⊆ I := R.ordConnected.uIcc_subset u.property x.property
  let m := scalarScaleDensity a (fun z => deriv a z-b z) c dualScale
  let f (z s : ℝ) := -deriv (fun v => phat s v z) y.val
  let d (z s : ℝ) := deriv (f z) s
  obtain ⟨J,_⟩ := exists_actualLifetimeRegularDensityReal_CEntry_joint_jets G R.dual hNull hc hkDual
  let A := K ×ˢ Ioi (0 : ℝ)
  let φ (q : A) : (ℝ × ℝ) × I := ((q.val.2,y.val),⟨q.val.1,hKI q.property.1⟩)
  have hφ : Continuous φ :=
    ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hMap (q : A) : φ q ∈ (Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I) :=
    ⟨⟨q.property.2,y.property⟩,mem_univ _⟩
  have hEq (z : I) (r : ℝ) :
      m y.val * scalarBlockCEntry a (fun s => deriv a s-b s) c dualScale
          (fun s v => phat s v z.val) r y.val = f z.val r := by
    dsimp [m,scalarBlockCEntry,f]
    have hm := (scalarScaleDensity_pos a (fun s => deriv a s-b s) c hkDual y.val).ne'
    rw [← mul_assoc,mul_neg, mul_inv_cancel₀ hm,neg_one_mul]
  have hD (z : ℝ) (hz : z ∈ K) (r : ℝ) (hr : 0 < r) :
      HasDerivAt (f z) (m y.val * (J.jets ⟨z,hKI hz⟩).time r y.val) r := by
    have h := ((J.jets ⟨z,hKI hz⟩).hasDerivAt_time r y.val ⟨hr,y.property⟩).const_mul (m y.val)
    exact h.congr_of_eventuallyEq (.of_forall fun s => (hEq ⟨z,hKI hz⟩ s).symm)
  have hf : ContinuousOn (uncurry f) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((J.value.comp_continuous hφ hMap).const_mul (m y.val)).congr
      (fun q => hEq (φ q).2 q.val.2)
  have hd : ContinuousOn (uncurry d) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((J.time.comp_continuous hφ hMap).const_mul (m y.val)).congr
      (fun q => (hD q.val.1 q.property.1 q.val.2 q.property.2).deriv.symm)
  exact compact_hasDerivAt_intervalIntegral ht hf hd
    (fun z hz r hr => (hD z hz r hr).differentiableAt.hasDerivAt)
include G R hNull hc hk in
/-- Time derivatives of the actual interior density differences are
jointly continuous in their starting and terminal variables. -/
theorem relativeDensity_timeDeriv_joint_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ =>
      deriv (fun r => relativeDensity G hNull R hc hk r.toNNReal w.2.1 w.2.2.1 w.2.2.2) w.1)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ (I ×ˢ I))) := by
  intro w hw
  obtain ⟨l₀,r₀,hl₀,hr₀,hI₀⟩ := scalar_open_interval_margin R.isOpen hw.2.1
  obtain ⟨l₁,r₁,hl₁,hr₁,hI₁⟩ := scalar_open_interval_margin R.isOpen hw.2.2.1
  let lo := min l₀ l₁
  let hi := max r₀ r₁
  have hLo₀ : lo < w.2.1 := (min_le_left _ _).trans_lt hl₀
  have hLo₁ : lo < w.2.2.1 := (min_le_right _ _).trans_lt hl₁
  have hHi₀ : w.2.1 < hi := hr₀.trans_le (le_max_left _ _)
  have hHi₁ : w.2.2.1 < hi := hr₁.trans_le (le_max_right _ _)
  have hI : Icc lo hi ⊆ I := R.ordConnected.out
    (min_rec' (· ∈ I) (hI₀ (left_mem_Icc.mpr (hl₀.trans hr₀).le))
      (hI₁ (left_mem_Icc.mpr (hl₁.trans hr₁).le)))
    (max_rec' (· ∈ I) (hI₀ (right_mem_Icc.mpr (hl₀.trans hr₀).le))
      (hI₁ (right_mem_Icc.mpr (hl₁.trans hr₁).le)))
  let Q := Ioi (0 : ℝ) ×ˢ (Icc lo hi ×ˢ (Icc lo hi ×ˢ I))
  have hQ : Q ∈ 𝓝 w := prod_mem_nhds (Ioi_mem_nhds hw.1)
    (prod_mem_nhds (Icc_mem_nhds hLo₀ hHi₀) (prod_mem_nhds
      (Icc_mem_nhds hLo₁ hHi₁) (R.isOpen.mem_nhds hw.2.2.2)))
  let f (v : ℝ × ℝ × ℝ × ℝ) (z : ℝ) := timeDerivative v.1 v.2.2.2 z
  let e (p : (ℝ × ℝ × ℝ × ℝ) × ℝ) := ((p.1.1,p.1.2.2.2),p.2)
  have he : Continuous e := (continuous_fst.fst.prodMk continuous_fst.snd.snd.snd).prodMk continuous_snd
  have hf : ContinuousOn (uncurry f) (Q ×ˢ Icc lo hi) :=
    (relativeDensityIntegrand_timeDerivative G R hNull hc hk).2.2.comp he.continuousOn
      (fun _ h => ⟨⟨h.1.1,h.1.2.2.2⟩,hI h.2⟩)
  have hPr := continuousOn_intervalIntegral_param (hLo₀.trans hHi₀).le hf
    (s₀ := fun v => v.2.2.1) (s₁ := fun v => v.2.1)
    continuous_snd.snd.fst.continuousOn continuous_snd.fst.continuousOn
    (fun _ h => h.2.2.1) (fun _ h => h.2.1)
  refine ((hPr w ⟨hw.1,⟨hLo₀.le,hHi₀.le⟩,⟨hLo₁.le,hHi₁.le⟩,hw.2.2.2⟩).continuousAt hQ
    |>.congr ?_).continuousWithinAt
  filter_upwards [hQ] with v hv
  exact (relativeDensity_hasDerivAt_time G R hNull hc hk ⟨v.2.1,hI hv.2.1⟩
    ⟨v.2.2.1,hI hv.2.2.1⟩ ⟨v.2.2.2,hv.2.2.2⟩ hv.1).deriv.symm


end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
