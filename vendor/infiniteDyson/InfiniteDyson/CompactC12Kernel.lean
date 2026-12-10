module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Compact-target differentiation and integration of genuine local C¹,² jets.
All derivative identities below are actual derivatives. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ContDiff

set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000

namespace InfiniteDyson

noncomputable section

/-- Differentiation of a continuous compact-target family, using the actual
continuous derivative and one compact neighborhood in parameter space. -/
theorem hasFDerivAt_integral_compact_target
    {P Y E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [LocallyCompactSpace P]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set P} (hS : IsOpen S) {K : Set Y} (hK : IsCompact K)
    {F : P → Y → E} {F' : P → Y → P →L[ℝ] E}
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry F') (S ×ˢ univ))
    (hzero : ∀ p ∈ S, ∀ y ∉ K, F p y = 0)
    (hzero' : ∀ p ∈ S, ∀ y ∉ K, F' p y = 0)
    (hd : ∀ p ∈ S, ∀ y, HasFDerivAt (fun q => F q y) (F' p y) p)
    {p : P} (hp : p ∈ S) :
    HasFDerivAt (fun q => ∫ y, F q y ∂μ) (∫ y, F' p y ∂μ) p := by
  obtain ⟨L, hL, hpL, hLS⟩ := exists_compact_subset hS hp
  have hcF (q : P) (hq : q ∈ S) : Continuous (F q) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hq, mem_univ y⟩)
  have hcF' (q : P) (hq : q ∈ S) : Continuous (F' q) :=
    hc'.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hq, mem_univ y⟩)
  obtain ⟨C, hC⟩ := (hL.prod hK).exists_bound_of_continuousOn
    (hc'.mono (Set.prod_mono hLS (subset_univ K)))
  let bound : Y → ℝ := K.indicator (fun _ => C)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := L) (bound := bound)
    (mem_interior_iff_mem_nhds.mp hpL)
  · filter_upwards [hS.mem_nhds hp] with q hq
    exact (hcF q hq).aestronglyMeasurable
  · exact (hcF p hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK
        (fun y hy => by_contra fun hn => hy (hzero p hp y hn)))
  · exact (hcF' p hp).aestronglyMeasurable
  · exact Eventually.of_forall fun y q hq => by
      by_cases hy : y ∈ K
      · rw [show bound y = C from indicator_of_mem hy _]
        exact hC (q, y) ⟨hq, hy⟩
      · rw [hzero' q (hLS hq) y hy, norm_zero, show bound y = 0 from indicator_of_notMem hy _]
  · exact (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  · exact Eventually.of_forall fun y q hq => hd q (hLS hq) y

/-- Scalar parameter version of compact-target differentiation. -/
theorem hasDerivAt_integral_compact_target
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [T2Space Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set ℝ} (hS : IsOpen S) {K : Set Y} (hK : IsCompact K)
    {F F' : ℝ → Y → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry F') (S ×ˢ univ))
    (hzero : ∀ p ∈ S, ∀ y ∉ K, F p y = 0)
    (hzero' : ∀ p ∈ S, ∀ y ∉ K, F' p y = 0)
    (hd : ∀ p ∈ S, ∀ y, HasDerivAt (fun q => F q y) (F' p y) p)
    {p : ℝ} (hp : p ∈ S) :
    HasDerivAt (fun q => ∫ y, F q y ∂μ) (∫ y, F' p y ∂μ) p := by
  obtain ⟨L, hL, hpL, hLS⟩ := exists_compact_subset hS hp
  have hcF (q : ℝ) (hq : q ∈ S) : Continuous (F q) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hq, mem_univ y⟩)
  have hcF' (q : ℝ) (hq : q ∈ S) : Continuous (F' q) :=
    hc'.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hq, mem_univ y⟩)
  obtain ⟨C, hC⟩ := (hL.prod hK).exists_bound_of_continuousOn
    (hc'.mono (Set.prod_mono hLS (subset_univ K)))
  let bound : Y → ℝ := K.indicator (fun _ => C)
  suffices h : Integrable (F' p) μ ∧
      HasDerivAt (fun q => ∫ y, F q y ∂μ) (∫ y, F' p y ∂μ) p from h.2
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := L) (bound := bound)
    (mem_interior_iff_mem_nhds.mp hpL)
  · filter_upwards [hS.mem_nhds hp] with q hq
    exact (hcF q hq).aestronglyMeasurable
  · exact (hcF p hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK
        (fun y hy => by_contra fun hn => hy (hzero p hp y hn)))
  · exact (hcF' p hp).aestronglyMeasurable
  · exact Eventually.of_forall fun y q hq => by
      by_cases hy : y ∈ K
      · rw [show bound y = C from indicator_of_mem hy _]
        exact hC (q, y) ⟨hq, hy⟩
      · rw [hzero' q (hLS hq) y hy, norm_zero, show bound y = 0 from indicator_of_notMem hy _]
  · exact (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  · exact Eventually.of_forall fun y q hq => hd q (hLS hq) y

/-- A compact-target family of genuine separate jets, with all jet fields
jointly continuous also in the terminal variable. -/
structure CompactC12KernelOn {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] (U : Set (ℝ × E)) (K : Set Y) (F : ℝ → E → Y → ℝ) where
  time : ℝ → E → Y → ℝ
  space : ℝ → E → Y → E →L[ℝ] ℝ
  hessian : ℝ → E → Y → E →L[ℝ] (E →L[ℝ] ℝ)
  continuous_value : ContinuousOn (fun q : (ℝ × E) × Y => F q.1.1 q.1.2 q.2) (U ×ˢ univ)
  continuous_time : ContinuousOn (fun q : (ℝ × E) × Y => time q.1.1 q.1.2 q.2) (U ×ˢ univ)
  continuous_space : ContinuousOn (fun q : (ℝ × E) × Y => space q.1.1 q.1.2 q.2) (U ×ˢ univ)
  continuous_hessian : ContinuousOn (fun q : (ℝ × E) × Y => hessian q.1.1 q.1.2 q.2) (U ×ˢ univ)
  zero_value : ∀ t x, (t, x) ∈ U → ∀ y ∉ K, F t x y = 0
  zero_time : ∀ t x, (t, x) ∈ U → ∀ y ∉ K, time t x y = 0
  zero_space : ∀ t x, (t, x) ∈ U → ∀ y ∉ K, space t x y = 0
  zero_hessian : ∀ t x, (t, x) ∈ U → ∀ y ∉ K, hessian t x y = 0
  hasDerivAt_time : ∀ t x, (t, x) ∈ U → ∀ y,
    HasDerivAt (fun s => F s x y) (time t x y) t
  hasFDerivAt_space : ∀ t x, (t, x) ∈ U → ∀ y,
    HasFDerivAt (fun z => F t z y) (space t x y) x
  hasFDerivAt_hessian : ∀ t x, (t, x) ∈ U → ∀ y,
    HasFDerivAt (fun z => space t z y) (hessian t x y) x

namespace CompactC12KernelOn

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
  {U : Set (ℝ × E)} {K : Set Y} {F : ℝ → E → Y → ℝ}

/-- Integrating compact-target genuine jets preserves the exact local C¹,²
structure; no differentiability-under-integral hypothesis is assumed. -/
def integrate (J : CompactC12KernelOn U K F) (hU : IsOpen U) (hK : IsCompact K) :
    InterlacingDiffusions.Analysis.C12JetsOn U (fun t x => ∫ y, F t x y ∂μ) where
  time t x := ∫ y, J.time t x y ∂μ
  space t x := ∫ y, J.space t x y ∂μ
  hessian t x := ∫ y, J.hessian t x y ∂μ
  continuous_value := continuousOn_integral_of_compact_support hK J.continuous_value
    (fun p y hp hy => J.zero_value p.1 p.2 hp y hy)
  continuous_time := continuousOn_integral_of_compact_support hK J.continuous_time
    (fun p y hp hy => J.zero_time p.1 p.2 hp y hy)
  continuous_space := continuousOn_integral_of_compact_support hK J.continuous_space
    (fun p y hp hy => J.zero_space p.1 p.2 hp y hy)
  continuous_hessian := continuousOn_integral_of_compact_support hK J.continuous_hessian
    (fun p y hp hy => J.zero_hessian p.1 p.2 hp y hy)
  hasDerivAt_time t x htx := by
    let S : Set ℝ := {s | (s, x) ∈ U}
    have hS : IsOpen S := hU.preimage (continuous_id.prodMk continuous_const)
    apply hasDerivAt_integral_compact_target hS hK
      (F := fun s y => F s x y) (F' := fun s y => J.time s x y)
      (J.continuous_value.comp (f := fun q : ℝ × Y => ((q.1, x), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (J.continuous_time.comp (f := fun q : ℝ × Y => ((q.1, x), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (fun s hs y hy => J.zero_value s x hs y hy)
      (fun s hs y hy => J.zero_time s x hs y hy)
      (fun s hs y => J.hasDerivAt_time s x hs y) htx
  hasFDerivAt_space t x htx := by
    let S : Set E := {z | (t, z) ∈ U}
    have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
    apply hasFDerivAt_integral_compact_target hS hK
      (F := fun z y => F t z y) (F' := fun z y => J.space t z y)
      (J.continuous_value.comp (f := fun q : E × Y => ((t, q.1), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (J.continuous_space.comp (f := fun q : E × Y => ((t, q.1), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (fun z hz y hy => J.zero_value t z hz y hy)
      (fun z hz y hy => J.zero_space t z hz y hy)
      (fun z hz y => J.hasFDerivAt_space t z hz y) htx
  hasFDerivAt_hessian t x htx := by
    let S : Set E := {z | (t, z) ∈ U}
    have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
    apply hasFDerivAt_integral_compact_target hS hK
      (F := fun z y => J.space t z y) (F' := fun z y => J.hessian t z y)
      (J.continuous_space.comp (f := fun q : E × Y => ((t, q.1), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (J.continuous_hessian.comp (f := fun q : E × Y => ((t, q.1), q.2)) (by fun_prop) (by intro p hp; exact ⟨hp.1, mem_univ _⟩))
      (fun z hz y hy => J.zero_space t z hz y hy)
      (fun z hz y hy => J.zero_hessian t z hz y hy)
      (fun z hz y => J.hasFDerivAt_hessian t z hz y) htx

/-- A terminal section carries the actual source jets. -/
def sectionJets (J : CompactC12KernelOn U K F) (y : Y) :
    InterlacingDiffusions.Analysis.C12JetsOn U (fun t x => F t x y) where
  time t x := J.time t x y
  space t x := J.space t x y
  hessian t x := J.hessian t x y
  continuous_value := J.continuous_value.comp (f := fun q => (q, y))
    (by fun_prop) (fun q hq => ⟨hq, mem_univ _⟩)
  continuous_time := J.continuous_time.comp (f := fun q => (q, y))
    (by fun_prop) (fun q hq => ⟨hq, mem_univ _⟩)
  continuous_space := J.continuous_space.comp (f := fun q => (q, y))
    (by fun_prop) (fun q hq => ⟨hq, mem_univ _⟩)
  continuous_hessian := J.continuous_hessian.comp (f := fun q => (q, y))
    (by fun_prop) (fun q hq => ⟨hq, mem_univ _⟩)
  hasDerivAt_time t x hx := J.hasDerivAt_time t x hx y
  hasFDerivAt_space t x hx := J.hasFDerivAt_space t x hx y
  hasFDerivAt_hessian t x hx := J.hasFDerivAt_hessian t x hx y

omit [LocallyCompactSpace E] [SecondCountableTopology Y] in
theorem integrable_hessian (J : CompactC12KernelOn U K F) (hK : IsCompact K)
    {t : ℝ} {x : E} (hx : (t, x) ∈ U) : Integrable (J.hessian t x) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact J.continuous_hessian.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hx, mem_univ _⟩)
  · apply HasCompactSupport.of_support_subset_isCompact hK
    intro y hy
    by_contra hn
    exact hy (J.zero_hessian t x hx y hn)

/-- The genuine integrated Hessian evaluates by integrating its entries. -/
theorem integrate_hessian_apply (J : CompactC12KernelOn U K F)
    (hU : IsOpen U) (hK : IsCompact K) {t : ℝ} {x : E} (hx : (t, x) ∈ U) (v w : E) :
    ((J.integrate (μ := μ) hU hK).hessian t x) v w =
      ∫ y, J.hessian t x y v w ∂μ := by
  change (∫ y, J.hessian t x y ∂μ) v w = _
  rw [ContinuousLinearMap.integral_apply (J.integrable_hessian (μ := μ) hK hx) v]
  convert! ContinuousLinearMap.integral_apply
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).integrable_comp
        (J.integrable_hessian (μ := μ) hK hx)) w using 1

/-- Actual heat equations pass through compact-target integration. -/
theorem integrate_heat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → Y → ℝ}
    (J : CompactC12KernelOn U K F) (hU : IsOpen U) (hK : IsCompact K)
    {t : ℝ} {x : ι → ℝ} (hx : (t, x) ∈ U)
    (hheat : ∀ y, J.time t x y = (1 / 2 : ℝ) *
      ∑ i, J.hessian t x y (Pi.single i 1) (Pi.single i 1)) :
    (J.integrate (μ := μ) hU hK).time t x = (1 / 2 : ℝ) *
      ∑ i, (J.integrate (μ := μ) hU hK).secondPartial i i t x := by
  change (∫ y, J.time t x y ∂μ) = _
  simp_rw [hheat]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact (J.integrate_hessian_apply hU hK hx _ _).symm
  · intro i hi
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).integrable_comp
      ((ContinuousLinearMap.apply ℝ ((ι → ℝ) →L[ℝ] ℝ) (Pi.single i 1)).integrable_comp
        (J.integrable_hessian (μ := μ) hK hx))

end CompactC12KernelOn

/-- Actual coordinate second derivatives agree with any genuine local C¹,² jet. -/
theorem C12JetsOn_secondPartial_eq_deriv_update
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → ℝ}
    (J : InterlacingDiffusions.Analysis.C12JetsOn U F) (hU : IsOpen U)
    {t : ℝ} {x : ι → ℝ} (hx : (t, x) ∈ U) (i : ι) :
    J.secondPartial i i t x =
      deriv (deriv (fun r => F t (Function.update x i r))) (x i) := by
  have hupdate : HasDerivAt (Function.update x i) (Pi.single i 1) (x i) :=
    hasDerivAt_update x i (x i)
  have hJ : HasFDerivAt (J.space t) (J.hessian t x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using J.hasFDerivAt_hessian t x hx
  have hh : HasDerivAt (fun r => J.space t (Function.update x i r))
      (J.hessian t x (Pi.single i 1)) (x i) := by
    convert! hJ.comp_hasDerivAt (x i) hupdate using 1
  have he := hh.clm_apply (hasDerivAt_const (x i) (Pi.single i (1 : ℝ)))
  have he' : HasDerivAt (fun r => J.space t (Function.update x i r) (Pi.single i 1))
      (J.secondPartial i i t x) (x i) := by
    simpa only [InterlacingDiffusions.Analysis.C12JetsOn.secondPartial,
      map_zero, add_zero] using he
  have hc : Continuous (fun r : ℝ => (t, Function.update x i r)) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro j
    by_cases hji : j = i
    · subst j
      convert! (continuous_id : Continuous (id : ℝ → ℝ)) using 1
      funext a
      exact Function.update_self i a x
    · simpa only [Function.update_of_ne hji] using (continuous_const : Continuous (fun _ : ℝ => x j))
  have hn : ∀ᶠ r in 𝓝 (x i), (t, Function.update x i r) ∈ U := by
    exact hc.continuousAt.preimage_mem_nhds
      (by simpa only [Function.update_eq_self] using hU.mem_nhds hx)
  have heq : (fun r => J.space t (Function.update x i r) (Pi.single i 1)) =ᶠ[𝓝 (x i)]
      deriv (fun r => F t (Function.update x i r)) := by
    filter_upwards [hn] with r hr
    exact ((J.hasFDerivAt_space t (Function.update x i r) hr).comp_hasDerivAt r
      (hasDerivAt_update x i r)).deriv.symm
  exact ((he'.congr_of_eventuallyEq heq.symm).deriv).symm

section SmoothKernel

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Source-space directions inside the joint time/source/terminal parameter. -/
def kernelSourceInclusion : E →L[ℝ] ((ℝ × E) × Y) :=
  ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)).prod (0 : E →L[ℝ] Y)

def smoothKernelSpace (H : ((ℝ × E) × Y) → ℝ) (z : (ℝ × E) × Y) : E →L[ℝ] ℝ :=
  (fderiv ℝ H z).comp kernelSourceInclusion

def smoothKernelHessian (H : ((ℝ × E) × Y) → ℝ) (z : (ℝ × E) × Y) :
    E →L[ℝ] (E →L[ℝ] ℝ) :=
  (fderiv ℝ (smoothKernelSpace H) z).comp kernelSourceInclusion

/-- A jointly smooth kernel times a compact continuous terminal weight supplies
all the genuine separate jets required by compact-target integration. -/
def compactC12KernelOn_of_smooth {U : Set (ℝ × E)} (hU : IsOpen U)
    {K : Set Y} {H : ((ℝ × E) × Y) → ℝ}
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ univ))
    (w : Y → ℝ) (hw : Continuous w) (hzero : ∀ y ∉ K, w y = 0) :
    CompactC12KernelOn U K (fun t x y => w y * H ((t, x), y)) := by
  have hOpen : IsOpen (U ×ˢ (univ : Set Y)) := hU.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ H) (U ×ˢ univ) :=
    hH.fderiv_of_isOpen hOpen (by simp)
  have hS : ContDiffOn ℝ ∞ (smoothKernelSpace H) (U ×ˢ univ) :=
    hD.clm_comp contDiffOn_const
  have hSD : ContDiffOn ℝ ∞ (fderiv ℝ (smoothKernelSpace H)) (U ×ˢ univ) :=
    hS.fderiv_of_isOpen hOpen (by simp)
  have hSS : ContDiffOn ℝ ∞ (smoothKernelHessian H) (U ×ˢ univ) :=
    hSD.clm_comp contDiffOn_const
  have hW : ContinuousOn (fun z : (ℝ × E) × Y => w z.2) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn
  refine
    { time := fun t x y => w y * (fderiv ℝ H ((t, x), y)) ((1, 0), 0)
      space := fun t x y => w y • smoothKernelSpace H ((t, x), y)
      hessian := fun t x y => w y • smoothKernelHessian H ((t, x), y)
      continuous_value := hW.mul hH.continuousOn
      continuous_time := hW.mul (hD.clm_apply contDiffOn_const).continuousOn
      continuous_space := hW.smul hS.continuousOn
      continuous_hessian := hW.smul hSS.continuousOn
      zero_value := fun t x ht y hy => by rw [hzero y hy, zero_mul]
      zero_time := fun t x ht y hy => by rw [hzero y hy, zero_mul]
      zero_space := fun t x ht y hy => by rw [hzero y hy]; exact zero_smul ℝ (smoothKernelSpace H ((t, x), y))
      zero_hessian := fun t x ht y hy => by
        rw [hzero y hy]
        ext v z
        simp only [zero_apply, zero_smul]
      hasDerivAt_time := ?_
      hasFDerivAt_space := ?_
      hasFDerivAt_hessian := ?_ }
  · intro t x htx y
    have hp : ((t, x), y) ∈ U ×ˢ (univ : Set Y) := ⟨htx, mem_univ y⟩
    have h := ((hH.contDiffAt (hOpen.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have he : HasDerivAt (fun s : ℝ => ((s, x), y)) ((1, 0), 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t y)
    exact (h.comp_hasDerivAt t he).const_mul (w y)
  · intro t x htx y
    have hp : ((t, x), y) ∈ U ×ˢ (univ : Set Y) := ⟨htx, mem_univ y⟩
    have h := ((hH.contDiffAt (hOpen.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have he : HasFDerivAt (fun z : E => ((t, z), y)) kernelSourceInclusion x := by
      simpa only [kernelSourceInclusion, id_eq] using
        ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) y x)
    exact (h.comp x he).const_smul (w y)
  · intro t x htx y
    have hp : ((t, x), y) ∈ U ×ˢ (univ : Set Y) := ⟨htx, mem_univ y⟩
    have h := ((hS.contDiffAt (hOpen.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have he : HasFDerivAt (fun z : E => ((t, z), y)) kernelSourceInclusion x := by
      simpa only [kernelSourceInclusion, id_eq] using
        ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) y x)
    exact (h.comp x he).const_smul (w y)

end SmoothKernel

end
end InfiniteDyson
