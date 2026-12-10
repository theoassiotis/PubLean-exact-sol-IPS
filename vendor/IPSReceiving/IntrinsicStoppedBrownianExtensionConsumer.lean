import IntrinsicLevyVectorConsumer
import IntrinsicReflectedStopConsumer
import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers
import LaguerreEvolution.Internal.BrownianIntervalIntegral
import LaguerreEvolution.Internal.BrownianSquareCompensation
import Mathlib.MeasureTheory.Integral.Prod

/-! A Brownian tail on an independent product coordinate fills the unused
clock of a stopped unit-bracket intrinsic martingale. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ}

/-- The ordinary past of the two independent coordinates. -/
def stoppedBrownianProductFiltration (F : Filtration ℝ≥0 mΩ) (G : Filtration ℝ≥0 mΞ) :
    Filtration ℝ≥0 (@MeasurableSpace.prod Ω Ξ mΩ mΞ) where
  seq t := (F t).prod (G t)
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h)) (MeasurableSpace.comap_mono (G.mono h))
  le' t := sup_le_sup (MeasurableSpace.comap_mono (F.le t)) (MeasurableSpace.comap_mono (G.le t))

private theorem martingale_of_past_integrals {S : Type*} {mS : MeasurableSpace S} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {H : Filtration ℝ≥0 mS} {Z : ℝ≥0 → S → ℝ}
    (hZa : StronglyAdapted H Z) (hZi : ∀ t, Integrable (Z t) ρ)
    (hZ : ∀ s t, s ≤ t → ∀ A, MeasurableSet[H s] A →
      (∫ p in A, Z s p ∂ρ) = ∫ p in A, Z t p ∂ρ) : Martingale Z H ρ := by
  refine ⟨hZa, fun s t hst => ?_⟩
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (H.le s) (hZi t)
    (fun _ _ _ => (hZi s).integrableOn) (fun A hA _ => hZ s t hst A hA)
    (hZa s).aestronglyMeasurable

private theorem setIntegral_product_fibers
    (D : Set (Ω × Ξ)) (hD : MeasurableSet D) {f : Ω × Ξ → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ p in D, f p ∂μ.prod ν) = ∫ ω, ∫ ξ in (Prod.mk ω ⁻¹' D), f (ω,ξ) ∂ν ∂μ := by
  rw [← integral_indicator hD, integral_prod _ (hf.indicator hD)]
  congr 1
  funext ω
  rw [← integral_indicator (measurable_prodMk_left hD)]
  congr 1

private theorem setIntegral_product_fibers_swap
    (D : Set (Ω × Ξ)) (hD : MeasurableSet D) {f : Ω × Ξ → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ p in D, f p ∂μ.prod ν) = ∫ ξ, ∫ ω in ((fun ω => (ω,ξ)) ⁻¹' D), f (ω,ξ) ∂μ ∂ν := by
  rw [← integral_indicator hD, integral_prod_symm _ (hf.indicator hD)]
  congr 1
  funext ξ
  rw [← integral_indicator (measurable_prodMk_right hD)]
  congr 1

private theorem martingale_on_product_fst {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ) :
    Martingale (fun t (p : Ω × Ξ) => Z t p.1) (stoppedBrownianProductFiltration F G) (μ.prod ν) := by
  let H := stoppedBrownianProductFiltration F G
  have ha : StronglyAdapted H (fun t (p : Ω × Ξ) => Z t p.1) :=
    fun t => (hZ.1 t).comp_measurable (@measurable_fst Ω Ξ (F t) (G t))
  have hi (t : ℝ≥0) : Integrable (fun p : Ω × Ξ => Z t p.1) (μ.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable (hZ.integrable t)
  apply martingale_of_past_integrals ha hi
  intro s t hst D hD
  rw [setIntegral_product_fibers_swap D (H.le s _ hD) (hi s),
    setIntegral_product_fibers_swap D (H.le s _ hD) (hi t)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  exact hZ.setIntegral_eq hst ((@measurable_prodMk_right Ω Ξ (F s) (G s) ξ) hD)

/-- On a fixed Brownian copy the right tail after a deterministic time. -/
def brownianRightTail (B : ℝ≥0 → Ξ → ℝ) (r t : ℝ≥0) (ξ : Ξ) : ℝ := B t ξ - B (min t r) ξ

private theorem brownianRightTail_martingales {B : ℝ≥0 → Ξ → ℝ} (hB : IsPreBrownianReal B ν)
    (hBa : StronglyAdapted G B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ξ => B t ξ - B s ξ) inferInstance) (G s) ν) (r : ℝ≥0) :
    Martingale (brownianRightTail B r) G ν ∧
    Martingale (fun t ξ => brownianRightTail B r t ξ ^ 2 - ((t : ℝ) - (min t r : ℝ≥0))) G ν := by
  let D := brownianRightTail B r
  let C (t : ℝ≥0) (ξ : Ξ) := D t ξ ^ 2 - ((t : ℝ) - (min t r : ℝ≥0))
  have hDa : StronglyAdapted G D := fun t => (hBa t).sub ((hBa _).mono (G.mono (min_le_left t r)))
  have hDi (t : ℝ≥0) : MemLp (D t) 2 ν := brownian_increment_memLp_two hB (min t r) t
  have hDa' (t : ℝ≥0) : Integrable (D t) ν := (hDi t).integrable (by norm_num)
  have hCa : StronglyAdapted G C := fun t => ((hDa t).pow 2).sub stronglyMeasurable_const
  have hCi (t : ℝ≥0) : Integrable (C t) ν := (hDi t).integrable_sq.sub (integrable_const _)
  have htD {t : ℝ≥0} (ht : t ≤ r) : D t = 0 := by
    funext ξ
    simp [D,brownianRightTail,min_eq_left ht]
  have htC {t : ℝ≥0} (ht : t ≤ r) : C t = 0 := by
    funext ξ
    change D t ξ ^ 2 - ((t : ℝ) - (min t r : ℝ≥0)) = 0
    rw [htD ht,min_eq_left ht]
    simp
  have hFilter (Z : ℝ≥0 → Ξ → ℝ) (hZ0 : ∀ t ≤ r, Z t = 0)
      (hRight : ∀ s t, r ≤ s → s ≤ t → ∀ A, MeasurableSet[G s] A →
        (∫ ξ in A, Z s ξ ∂ν) = ∫ ξ in A, Z t ξ ∂ν) :
      ∀ s t, s ≤ t → ∀ A, MeasurableSet[G s] A →
        (∫ ξ in A, Z s ξ ∂ν) = ∫ ξ in A, Z t ξ ∂ν := by
    intro s t hst A hA
    by_cases hs : r ≤ s
    · exact hRight s t hs hst A hA
    · have hs' := le_of_not_ge hs
      by_cases ht : r ≤ t
      · rw [hZ0 s hs', ← hRight r t le_rfl ht A (G.mono hs' _ hA), hZ0 r le_rfl]
      · rw [hZ0 s hs', hZ0 t (le_of_not_ge ht)]
  constructor
  · apply martingale_of_past_integrals hDa hDa'
    apply hFilter D (fun _ => htD)
    intro s t hs hst A hA
    let Q := brownianIntervalIntegral B r t (fun _ => 1)
    have hMt := brownianIntervalIntegral_martingale hB G hBa r t (hs.trans hst) (fun _ => 1)
      stronglyMeasurable_const (memLp_const 1) hind
    have he (u : ℝ≥0) (hru : r ≤ u) (hut : u ≤ t) : D u = Q u := by
      funext ξ
      simp [D,Q,brownianRightTail,brownianIntervalIntegral,min_eq_right hru,min_eq_left hut]
    rw [he s hs hst,he t (hs.trans hst) le_rfl]
    exact hMt.setIntegral_eq hst hA
  · apply martingale_of_past_integrals hCa hCi
    apply hFilter C (fun _ => htC)
    intro s t hs hst A hA
    let Q := brownianIntervalIntegral B r t (B r)
    have hQ := brownianIntervalIntegral_martingale hB G hBa r t (hs.trans hst) (B r)
      (hBa r) (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two hind
    let Z := brownianSquareCompensation B
    have hZ := brownianSquareCompensation_martingale hB G hBa hind
    let W (u : ℝ≥0) (ξ : Ξ) := Z u ξ - Z r ξ - 2 * Q u ξ
    have he (u : ℝ≥0) (hru : r ≤ u) (hut : u ≤ t) : C u = W u := by
      funext ξ
      simp only [C,D,W,Z,Q,brownianRightTail,brownianSquareCompensation,brownianIntervalIntegral,
        min_eq_right hru,min_eq_left hut]
      ring
    have hSplit (u : ℝ≥0) : (∫ ξ in A, W u ξ ∂ν) =
        (∫ ξ in A, Z u ξ ∂ν) - (∫ ξ in A, Z r ξ ∂ν) - 2 * (∫ ξ in A, Q u ξ ∂ν) := by
      have hI : Integrable (fun ξ => Z u ξ - Z r ξ) (ν.restrict A) :=
        ((hZ.integrable u).sub (hZ.integrable r)).integrableOn
      have hJ : Integrable (fun ξ => 2 * Q u ξ) (ν.restrict A) :=
        ((hQ.integrable u).const_mul 2).integrableOn
      have hu : Integrable (Z u) (ν.restrict A) := (hZ.integrable u).integrableOn
      have hr : Integrable (Z r) (ν.restrict A) := (hZ.integrable r).integrableOn
      dsimp only [W]
      rw [integral_sub hI hJ, integral_sub hu hr, integral_const_mul]
    have hEqZ : (∫ ξ in A, Z s ξ ∂ν) = ∫ ξ in A, Z t ξ ∂ν := hZ.setIntegral_eq hst hA
    have hEqQ : (∫ ξ in A, Q s ξ ∂ν) = ∫ ξ in A, Q t ξ ∂ν := hQ.setIntegral_eq hst hA
    rw [he s hs hst,he t (hs.trans hst) le_rfl,hSplit s,hSplit t,hEqZ,hEqQ]

private theorem martingale_on_product_snd_fibers {Z : ℝ≥0 → Ω × Ξ → ℝ}
    (hZa : StronglyAdapted (stoppedBrownianProductFiltration F G) Z)
    (hZi : ∀ t, Integrable (Z t) (μ.prod ν))
    (hZ : ∀ s t, s ≤ t → ∀ᵐ ω ∂μ, ∀ A, MeasurableSet[G s] A →
      (∫ ξ in A, Z s (ω,ξ) ∂ν) = ∫ ξ in A, Z t (ω,ξ) ∂ν) :
    Martingale Z (stoppedBrownianProductFiltration F G) (μ.prod ν) := by
  let H := stoppedBrownianProductFiltration F G
  apply martingale_of_past_integrals hZa hZi
  intro s t hst D hD
  rw [setIntegral_product_fibers D (H.le s _ hD) (hZi s),
    setIntegral_product_fibers D (H.le s _ hD) (hZi t)]
  apply integral_congr_ae
  filter_upwards [hZ s t hst] with ω hω
  exact hω _ ((@measurable_prodMk_left Ω Ξ (F s) (G s) ω) hD)

private theorem localMartingale_of_true {S : Type*} {mS : MeasurableSpace S} {ρ : Measure S}
    {H : Filtration ℝ≥0 mS} {Z : ℝ≥0 → S → ℝ} (hZ : Martingale Z H ρ) :
    IsLocalMartingale ρ H Z := by
  refine ⟨fun _ _ => ⊤, fun _ t => by simp,
    ae_of_all _ fun _ => ⟨monotone_const, fun t => ⟨0, WithTop.coe_lt_top t⟩⟩, fun _ => ?_⟩
  simpa only [stoppedProcess_const_top] using hZ

/-- Splice an independent Brownian tail after the original finite stopping
time. The result is Brownian in the raw product past, and it keeps the literal
intrinsic unit-bracket martingale on its entire stopped prefix. -/
theorem brownian_extension_of_stopped_unit_martingale
    {U : ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ξ → ℝ}
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hU : Martingale U F μ)
    (hU2 : Martingale (fun t ω => U t ω ^ 2 - ((min t (τ ω) : ℝ≥0) : ℝ)) F μ)
    (hU0 : U 0 =ᵐ[μ] 0) (hUc : ∀ᵐ ω ∂μ, Continuous (U · ω))
    (hStopped : ∀ᵐ ω ∂μ, ∀ t, U (min t (τ ω)) ω = U t ω)
    (hB : IsBrownianReal B ν) (hBa : StronglyAdapted G B) (hBc : ∀ ξ, Continuous (B · ξ))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ξ => B t ξ - B s ξ) inferInstance) (G s) ν) :
    let H := stoppedBrownianProductFiltration F G
    let V (t : ℝ≥0) (p : Ω × Ξ) := U t p.1 + brownianRightTail B (τ p.1) t p.2
    IsBrownianReal V (μ.prod ν) ∧ StronglyAdapted H V ∧
    (∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun p => V t p - V s p) inferInstance) (H s) (μ.prod ν)) ∧
    ∀ p : Ω × Ξ, ∀ t ≤ τ p.1, V t p = U t p.1 := by
  intro H V
  let X (t : ℝ≥0) (p : Ω × Ξ) := U t p.1
  let D (t : ℝ≥0) (p : Ω × Ξ) := brownianRightTail B (τ p.1) t p.2
  let K (t : ℝ≥0) (p : Ω × Ξ) := ((min t (τ p.1) : ℝ≥0) : ℝ)
  let C (t : ℝ≥0) (p : Ω × Ξ) := D t p ^ 2 - ((t : ℝ) - K t p)
  have hτP : IsStoppingTime H (fun p : Ω × Ξ => (τ p.1 : WithTop ℝ≥0)) := by
    intro t
    exact (@measurable_fst Ω Ξ (F t) (G t)) (hτ t)
  have hX : Martingale X H (μ.prod ν) := martingale_on_product_fst hU
  have hX2 : Martingale (fun t p => X t p ^ 2 - K t p) H (μ.prod ν) := martingale_on_product_fst hU2
  have hBa' : StronglyAdapted H (fun t (p : Ω × Ξ) => B t p.2) :=
    fun t => (hBa t).comp_measurable (@measurable_snd Ω Ξ (F t) (G t))
  have hDa : StronglyAdapted H D := by
    have hRep := hBa'.stoppedProcess (fun p => hBc p.2) hτP
    rw [← finiteStoppedReal_eq] at hRep
    exact hBa'.sub hRep
  have hKa : StronglyAdapted H K := by
    have hAdapt : StronglyAdapted H (fun (t : ℝ≥0) (_ : Ω × Ξ) => (t : ℝ)) :=
      fun _ => stronglyMeasurable_const
    have h := hAdapt.stoppedProcess (fun _ => continuous_subtype_val) hτP
    rw [← finiteStoppedReal_eq] at h
    exact h
  have hCa : StronglyAdapted H C := fun t => ((hDa t).pow 2).sub (stronglyMeasurable_const.sub (hKa t))
  have hKi (t : ℝ≥0) : Integrable (K t) (μ.prod ν) := by
    apply (integrable_const (t : ℝ)).mono' ((hKa t).mono (H.le t)).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ K t p from (min t (τ p.1)).coe_nonneg)]
      exact NNReal.coe_le_coe.mpr (min_le_left _ _)
  have hXp (t : ℝ≥0) : MemLp (X t) 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq ((hX.1 t).mono (H.le t)).aestronglyMeasurable).mpr
    convert (hX2.integrable t).add (hKi t) using 1
    ext p
    simp
  have hDp (t : ℝ≥0) : MemLp (D t) 2 (μ.prod ν) := by
    have hm : AEStronglyMeasurable (D t) (μ.prod ν) :=
      ((hDa t).mono (H.le t)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    refine (integrable_prod_iff (f := fun p => D t p ^ 2) (hm.pow 2)).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun ω => (brownian_increment_memLp_two hB.toIsPreBrownianReal (min t (τ ω)) t).integrable_sq
    · apply (integrable_const (t : ℝ)).mono'
        (hm.pow 2).norm.integral_prod_right'
      apply ae_of_all
      intro ω
      have he : (∫ ξ, ‖D t (ω,ξ) ^ 2‖ ∂ν) = (t : ℝ) - (min t (τ ω) : ℝ≥0) := by
        calc
          _ = ∫ ξ, (B t ξ - B (min t (τ ω)) ξ) ^ 2 ∂ν := by
            apply integral_congr_ae
            exact ae_of_all _ fun ξ => Real.norm_of_nonneg (sq_nonneg _)
          _ = _ := brownian_increment_integral_sq hB.toIsPreBrownianReal _ _ (min_le_left _ _)
      change ‖∫ ξ, ‖D t (ω,ξ) ^ 2‖ ∂ν‖ ≤ (t : ℝ)
      rw [he, Real.norm_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (min_le_left _ _)))]
      exact sub_le_self _ (min t (τ ω)).coe_nonneg
  have hD : Martingale D H (μ.prod ν) := by
    apply martingale_on_product_snd_fibers hDa (fun t => (hDp t).integrable (by norm_num))
    intro s t hst
    exact ae_of_all _ fun ω A hA => (brownianRightTail_martingales hB.toIsPreBrownianReal hBa hind (τ ω)).1.setIntegral_eq hst hA
  have hC : Martingale C H (μ.prod ν) := by
    apply martingale_on_product_snd_fibers hCa (fun t =>
      (hDp t).integrable_sq.sub ((integrable_const _).sub (hKi t)))
    intro s t hst
    exact ae_of_all _ fun ω A hA => (brownianRightTail_martingales hB.toIsPreBrownianReal hBa hind (τ ω)).2.setIntegral_eq hst hA
  have hCross : Martingale (fun t p => X t p * D t p) H (μ.prod ν) := by
    apply martingale_on_product_snd_fibers (fun t => (hX.1 t).mul (hDa t))
      (fun t => (hXp t).integrable_mul (hDp t))
    intro s t hst
    filter_upwards [hStopped] with ω hω A hA
    have he := (brownianRightTail_martingales hB.toIsPreBrownianReal hBa hind (τ ω)).1.setIntegral_eq hst hA
    change (∫ ξ in A, U s ω * brownianRightTail B (τ ω) s ξ ∂ν) =
      ∫ ξ in A, U t ω * brownianRightTail B (τ ω) t ξ ∂ν
    rw [integral_const_mul,integral_const_mul,← he]
    by_cases hs : τ ω ≤ s
    · have hEq : U t ω = U s ω := by
        rw [← hω t,← hω s,min_eq_right hs,min_eq_right (hs.trans hst)]
      rw [hEq]
    · have hZ : brownianRightTail B (τ ω) s = 0 := by
        funext ξ
        simp [brownianRightTail,min_eq_left (le_of_not_ge hs)]
      rw [hZ]
      simp
  have hV : Martingale V H (μ.prod ν) := hX.add hD
  have hV2 : Martingale (fun t p => V t p * V t p - (t : ℝ)) H (μ.prod ν) := by
    convert (hX2.add hC).add (hCross.smul (2 : ℝ)) using 1
    ext t p
    change (U t p.1 + D t p) * (U t p.1 + D t p) - (t : ℝ) =
      (U t p.1 ^ 2 - K t p) + (D t p ^ 2 - ((t : ℝ) - K t p)) + 2 * (U t p.1 * D t p)
    ring
  have hV0 : ∀ᵐ p ∂(μ.prod ν), V 0 p = 0 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hU0] with p hp
    simpa [V,brownianRightTail] using hp
  have hVc : ∀ᵐ p ∂(μ.prod ν), Continuous (V · p) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hUc] with p hp
    exact hp.add ((hBc p.2).sub ((hBc p.2).comp (continuous_id.min continuous_const)))
  obtain ⟨hIs,hInd⟩ := intrinsicScalar_brownian_of_constantBracket (localMartingale_of_true hV)
    hV.1 hVc hV0 (localMartingale_of_true hV2)
  refine ⟨hIs,hV.1,hInd,fun p t ht => ?_⟩
  simp [V,brownianRightTail,min_eq_left ht]

#print axioms brownian_extension_of_stopped_unit_martingale

private theorem indep_comap_ae_left {S : Type*} {mS : MeasurableSpace S} {ρ : Measure S}
    {J : MeasurableSpace S} {f g : S → ℝ} (hfg : f =ᵐ[ρ] g)
    (hg : Indep (MeasurableSpace.comap g inferInstance) J ρ) :
    Indep (MeasurableSpace.comap f inferInstance) J ρ := by
  apply (Indep_iff _ _ _).mpr
  intro A D hA hD
  obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hOne : (f ⁻¹' E) =ᵐ[ρ] (g ⁻¹' E) := hfg.mono fun _ he => by simp [he]
  have hTwo : ((f ⁻¹' E) ∩ D) =ᵐ[ρ] ((g ⁻¹' E) ∩ D) := hOne.mono fun _ he => by
    simp only [mem_inter_iff]
    exact propext (and_congr_left' (Iff.of_eq he))
  rw [measure_congr hTwo, measure_congr hOne]
  exact (Indep_iff _ _ _).mp hg _ _ (MeasurableSpace.measurableSet_comap.mpr ⟨E,hE,rfl⟩) hD

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- Canonical independent tail coordinate on an explicit completed basis. -/
abbrev BrownianExtensionSample (μ : Measure Ω) :=
  NullMeasurableSpace (Ω × ConstructedBrownianDriverSpace Unit)
    (μ.prod (constructedBrownianDriverMeasure Unit))

def brownianExtensionMeasure (μ : Measure Ω) : Measure (BrownianExtensionSample μ) :=
  (μ.prod (constructedBrownianDriverMeasure Unit)).completion

theorem brownianExtensionMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (brownianExtensionMeasure μ) := completion_probability _

def completedBrownianExtensionFiltration (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianExtensionSample μ)) := by
  let Q := μ.prod (constructedBrownianDriverMeasure Unit)
  letI : (brownianExtensionMeasure μ).IsComplete := inferInstanceAs Q.completion.IsComplete
  exact nullAugmentedFiltration
    (completionFiltration (stoppedBrownianProductFiltration F (constructedBrownianDriverFiltration Unit)) Q)
    (brownianExtensionMeasure μ)

theorem completedBrownianExtensionFiltration_null_initial (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (A : Set (BrownianExtensionSample μ)) (hA : brownianExtensionMeasure μ A = 0) :
    MeasurableSet[completedBrownianExtensionFiltration μ F 0] A := by
  have : (brownianExtensionMeasure μ).IsComplete := inferInstanceAs
    (μ.prod (constructedBrownianDriverMeasure Unit)).completion.IsComplete
  exact nullAugmentedFiltration_null_initial _ _ _ hA

theorem measurePreserving_brownianExtension_fst (μ : Measure Ω) :
    MeasurePreserving (fun p : BrownianExtensionSample μ => p.1) (brownianExtensionMeasure μ) μ := by
  exact (measurePreserving_fst (μ := μ) (ν := constructedBrownianDriverMeasure Unit)).comp
    (measurePreserving_completion_id (μ := μ.prod (constructedBrownianDriverMeasure Unit)))

/-- The actual stopped innovation has a Brownian extension on an explicit
completed independent product basis. The projection retains the original law. -/
theorem exists_completedBrownianExtension_of_stopped_unit_martingale
    {U : ℝ≥0 → Ω → ℝ} (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hU : Martingale U F μ)
    (hU2 : Martingale (fun t ω => U t ω ^ 2 - ((min t (τ ω) : ℝ≥0) : ℝ)) F μ)
    (hU0 : U 0 =ᵐ[μ] 0) (hUc : ∀ᵐ ω ∂μ, Continuous (U · ω))
    (hStopped : ∀ᵐ ω ∂μ, ∀ t, U (min t (τ ω)) ω = U t ω) :
    let Q := brownianExtensionMeasure μ
    let H := completedBrownianExtensionFiltration μ F
    ∃ V : ℝ≥0 → BrownianExtensionSample μ → ℝ,
      IsBrownianReal V Q ∧ StronglyAdapted H V ∧
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun p => V t p - V s p) inferInstance) (H s) Q) ∧
      ∀ p : BrownianExtensionSample μ, ∀ t ≤ τ p.1, V t p = U t p.1 := by
  classical
  intro Q H
  let Ξ := ConstructedBrownianDriverSpace Unit
  let ρ : Measure Ξ := constructedBrownianDriverMeasure Unit
  let G := constructedBrownianDriverFiltration Unit
  let B₀ := constructedBrownianDriver Unit ()
  have : IsProbabilityMeasure ρ := constructedBrownianDriverMeasure_probability Unit
  have h := constructedBrownianDrivers_contract Unit
  have hB₀ : IsBrownianReal B₀ ρ := h.1 ()
  let Bad : Set Ξ := {p | ¬Continuous (B₀ · p)}
  have hBad : MeasurableSet[G 0] Bad := h.2.2.2.2.2 Bad (ae_iff.mp hB₀.cont)
  let B (t : ℝ≥0) : Ξ → ℝ := Bad.piecewise (fun _ => 0) (B₀ t)
  have hBa : StronglyAdapted G B := fun t =>
    StronglyMeasurable.piecewise (G.mono bot_le _ hBad) stronglyMeasurable_const (h.2.1 () t)
  have hBc (p : Ξ) : Continuous (B · p) := by
    by_cases hp : p ∈ Bad
    · have hp' (t : ℝ≥0) : B t p = 0 := piecewise_eq_of_mem Bad _ _ hp
      rw [show (B · p) = fun _ => 0 from funext hp']
      exact continuous_const
    · have hp' (t : ℝ≥0) : B t p = B₀ t p := piecewise_eq_of_notMem Bad _ _ hp
      rw [show (B · p) = (B₀ · p) from funext hp']
      exact not_not.mp hp
  have hB_eq : ∀ᵐ p ∂ρ, ∀ t, B t p = B₀ t p :=
    hB₀.cont.mono fun p hp t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn hp)
  have hB : IsBrownianReal B ρ := by
    refine ⟨⟨fun I => (hB₀.hasLaw I).congr ?_⟩, ae_of_all _ hBc⟩
    filter_upwards [hB_eq] with p hp
    exact funext fun t => hp t.val
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun p => B t p - B s p) inferInstance) (G s) ρ := by
    apply indep_comap_ae_left _ (h.2.2.1 () s t hst)
    filter_upwards [hB_eq] with p hp
    rw [hp t,hp s]
  let Q₀ := μ.prod ρ
  let H₀ := stoppedBrownianProductFiltration F G
  let V (t : ℝ≥0) (p : Ω × Ξ) := U t p.1 + brownianRightTail B (τ p.1) t p.2
  obtain ⟨hV,hVa,hInd,hPref⟩ := brownian_extension_of_stopped_unit_martingale τ hτ hU hU2 hU0 hUc
    hStopped hB hBa hBc hind
  have : Q.IsComplete := inferInstanceAs Q₀.completion.IsComplete
  have hVm (t : ℝ≥0) : Measurable (V t) := ((hVa t).mono (H₀.le t)).measurable
  refine ⟨fun t p => V t p,completion_isBrownianReal Q₀ V hV hVm,?_,?_,hPref⟩
  · exact stronglyAdapted_nullAugmentedFiltration (completionFiltration H₀ Q₀) Q V hVa
  · intro s t hst
    exact indep_nullAugmentation_of_absolutelyContinuous (P := Q) (Q := Q)
      Measure.AbsolutelyContinuous.rfl _ _ (completionFiltration_increment_indep H₀ Q₀ V hInd s t hst)

#print axioms exists_completedBrownianExtension_of_stopped_unit_martingale

end ExactSolIPS
