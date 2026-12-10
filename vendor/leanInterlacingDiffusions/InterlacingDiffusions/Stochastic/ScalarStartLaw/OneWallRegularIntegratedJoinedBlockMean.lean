module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularIntegratedBlockJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockExtension
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
import Mathlib.Tactic

/-! Actual regular-wall stopped block increments. All scalar jets, generator
and both kinds of Neumann cancellation are produced from the actual scalar
laws and the stated physical-prefix geometry. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample-B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))



variable (u v : I) (huv : u.val<v.val) (n : ℕ)

set_option quotPrecheck false
local notation "bhat" => (fun r => deriv a r-b r)
local notation "p" => (fun (t x y : ℝ) => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v
  (oneWallRegularArgument isLower wall x) y)
local notation "pBase" => (fun (t x y : ℝ) => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v x y)
local notation "cdfBase" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal (oneWallRegularArgument isLower wall x) y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)
local notation "DX" => (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv n in
set_option maxHeartbeats 2200000 in
/-- The actual literal regular backward block has zero stopped increment on
all earlier-filtration events. Physical-wall contacts are retained and use the
proved actual A/B Neumann jets; moving contacts use actual cumulative duality. -/
theorem actualRegular_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero
    {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx ny : ℕ}
    (brownian : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (lower upper : Fin nx → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin nx → Ω → ℝ≥0) (cutY : Fin ny → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) b (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      (fun r => Real.sqrt (2*a r)) bhat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (xp : A → Fin nx → I) (yp : A → Fin ny → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (θ : ℝ)
    (f : A → ℝ) (hf : Continuous f)
    (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
    (hCU : C ⊆ C12IntegratedBlock.domain (Sum.elim (fun _ : Fin nx => DX) (fun _ : Fin ny => D₀)) θ)
    (hCX : ∀ q∈C, ∀ i : Fin nx, q.2 (.inl i)∈Icc (W.lower n) (W.upper n))
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      (∃ j, (X i).path s ω = (Y j).path s ω) ∨ (X i).path s ω = wall)
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      (∃ j, (X i).path s ω = (Y j).path s ω) ∨ (X i).path s ω = wall)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * C12Block.test rank pBase cdfBase phat mhat (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-s) w ∂μ
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)
    let D (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable D P ∧ (∫ ω in A₀, D ω ∂P) = 0 := by
  let Dom : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := Sum.elim (fun _ => DX) (fun _ => D₀)
  have hDom : ∀ i, IsOpen (Dom i) := by
    intro i
    cases i
    · apply isOpen_Ioi.prod
      cases isLower <;> exact isOpen_Ioo
    · exact isOpen_Ioi.prod R.isOpen
  let State (ω : Ω) (s : ℝ≥0) := Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)
  have hgeom {s : ℝ} {w : (Fin nx ⊕ Fin ny) → ℝ} (hw : (s,w)∈C) :
      0<θ-s ∧ (∀ i : Fin nx, w (.inl i)∈Icc (W.lower n) (W.upper n)) ∧
        (∀ j : Fin ny, w (.inr j)∈I) :=
    ⟨(hCU hw).1,hCX _ hw,fun j => ((hCU hw).2 (.inr j)).2⟩
  obtain ⟨K,hPDE,hKw⟩ := F.exists_actualRegularBlock_joint_row_families
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv n rank xp yp hxp hyp
  let J (z : A) (i j : Fin nx ⊕ Fin ny) := (K i j).jets z
  have hpde : ∀ᵐω ∂P, ∀s≤κ ω, ∀z i j,
      (J z i j).time (θ-s) (State ω s i) =
        diffusionBlockRowCoefficient a a i (State ω s i)*(J z i j).hessian (θ-s) (State ω s i) 1 1 +
        diffusionBlockRowCoefficient b bhat i (State ω s i)*(J z i j).space (θ-s) (State ω s i) 1 := by
    filter_upwards [htrace] with ω htr s hs z i j
    have hg := hgeom (htr s hs)
    cases i with
    | inl i => exact hPDE z (.inl i) j (θ-s) _ ⟨hg.1,hg.2.1 i⟩
    | inr i => exact hPDE z (.inr i) j (θ-s) _ ⟨hg.1,hg.2.2 i⟩
  have contacts (hcontact : ∀ᵐω ∂P, ∀s≤κ ω, ∀i,
      (X i).path s ω=lower i ω s → (∃j,(X i).path s ω=(Y j).path s ω) ∨ (X i).path s ω=wall) :
      ∀ᵐω ∂P, ∀s≤κ ω, ∀i, (X i).path s ω=lower i ω s →
        (∃j,(X i).path s ω=(Y j).path s ω) ∨
          (∀z k,(J z (.inl i) k).space (θ-s) ((X i).path s ω) 1=0) := by
    filter_upwards [htrace,hcontact] with ω htr hct s hs i hi
    rcases hct s hs i hi with hy | hw
    · exact Or.inl hy
    · right
      intro z k
      rw [hw]
      exact hKw z i k (θ-s) (hgeom (htr s hs)).1
  have hcontactL' := contacts hcontactL
  have hcontactU' : ∀ᵐω ∂P, ∀s≤κ ω, ∀i, (X i).path s ω=upper i ω s →
        (∃j,(X i).path s ω=(Y j).path s ω) ∨
          (∀z k,(J z (.inl i) k).space (θ-s) ((X i).path s ω) 1=0) := by
    filter_upwards [htrace,hcontactU] with ω htr hct s hs i hi
    rcases hct s hs i hi with hy | hw
    · exact Or.inl hy
    · right
      intro z k
      rw [hw]
      exact hKw z i k (θ-s) (hgeom (htr s hs)).1
  have hapos : ∀ᵐω ∂P, ∀s≤κ ω, ∀i,0≤diffusionBlockRowCoefficient a a i (State ω s i) := by
    filter_upwards [htrace] with ω htr s hs i
    have hg := hgeom (htr s hs)
    cases i with
    | inl i => exact (D.positive_on_compact R (W.chart_subset n) _ (hg.2.1 i)).le
    | inr i => exact (R.positive _ (hg.2.2 i)).le
  have hscale : ∀ᵐω ∂P, ∀s≤κ ω, ∀j,mhat ((Y j).path s ω)≠0 :=
    Eventually.of_forall fun ω s hs j => (scalarScaleDensity_pos a b c hk _).ne'
  have hCDF : ∀ᵐω ∂P, ∀s≤κ ω, ∀j z k,
      HasDerivAt (fun r => cdf (θ-s) r ((yp z k).val))
        (-phat (θ-s) ((yp z k).val) ((Y j).path s ω)) ((Y j).path s ω) := by
    filter_upwards [htrace] with ω htr s hs j z k
    have hg := hgeom (htr s hs)
    have hd := F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hg.1) ⟨_,hg.2.2 j⟩ (yp z k)
    apply hd.congr_of_eventuallyEq
    filter_upwards [oneWallRegularArgument_eventually_eq_self W R D (hg.2.2 j)] with r hr
    rw [hr]
  have hsym : ∀ᵐω ∂P, ∀s≤κ ω, ∀j z k,
      phat (θ-s) ((yp z k).val) ((Y j).path s ω)*mhat ((yp z k).val) =
        phat (θ-s) ((Y j).path s ω) ((yp z k).val)*mhat ((Y j).path s ω) := by
    filter_upwards [htrace] with ω htr s hs j z k
    exact actual_dual_density_source_speed_symmetry G R hNull hc hk
      (Real.toNNReal_pos.mpr (hgeom (htr s hs)).1) (yp z k) ⟨_,(hgeom (htr s hs)).2.2 j⟩
  let σ (r : ℝ) := Real.sqrt (2*a r)
  have hbdd (i : Fin nx ⊕ Fin ny) : ∃N : ℝ≥0, ∀w∈C,‖σ (w.2 i)‖≤(N:ℝ) := by
    have hcoord : ContinuousOn (fun w : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => w.2 i) C :=
      ((continuous_apply i).comp continuous_snd).continuousOn
    have hσ : ContinuousOn (fun w : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => ‖σ (w.2 i)‖) C := by
      cases i with
      | inl i => exact (((continuousOn_const.mul (D.continuousOn_compact R (W.chart_subset n)).1).sqrt.norm).comp hcoord
          (fun w hw => (hgeom hw).2.1 i))
      | inr i => exact (((continuousOn_const.mul R.diffusion.continuousOn).sqrt.norm).comp hcoord
          (fun w hw => (hgeom hw).2.2 i))
    obtain ⟨N,hN⟩ := (hC.image_of_continuousOn hσ).bddAbove
    exact ⟨N.toNNReal,fun w hw => (hN ⟨w,hw,rfl⟩).trans (Real.le_coe_toNNReal N)⟩
  choose N hN using hbdd
  have hnoise : ∀i, ∀ᵐω ∂P, ∀s≤κ ω,
      ‖diffusionBlockRowCoefficient σ σ i (State ω s i)‖≤(N i:ℝ) := by
    intro i
    filter_upwards [htrace] with ω htr s hs
    cases i with
    | inl i => exact hN (.inl i) _ (htr s hs)
    | inr i => exact hN (.inr i) _ (htr s hs)
  have hmean := joinedPrefix_integrated_regular_block_closed_exit_setIntegral_increment_zero brownian hB ℱ hBa hind hcross hjoint
    a b a bhat lower upper cutX cutY X Y κ hκX hκY μ rank p cdf phat mhat
    (fun z j => (xp z j).val) (fun z j => (yp z j).val) Dom hDom J θ
    (fun i j => (K i j).value) (fun i j => (K i j).time) (fun i j => (K i j).space) (fun i j => (K i j).hessian)
    f hf C hC hCU htrace hpde hcontactL' hcontactU' hapos hscale hCDF hsym
    q hqa hqc T s t hst hcut N hnoise A₀ hA₀

  let Qe : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun r w =>
    ∫z, f z*C12Block.test rank p cdf phat mhat (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-r) w ∂μ
  let Qo : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun r w =>
    ∫z, f z*C12Block.test rank pBase cdfBase phat mhat (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-r) w ∂μ
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  have heq : (fun ω => Qe (ρ t ω) (State ω (ρ t ω))-Qe (ρ s ω) (State ω (ρ s ω))) =ᵐ[P]
      (fun ω => Qo (ρ t ω) (State ω (ρ t ω))-Qo (ρ s ω) (State ω (ρ s ω))) := by
    filter_upwards [htrace,hcut] with ω htr hct
    have hval (r : ℝ≥0) (hr : r≤κ ω) : Qe r (State ω r)=Qo r (State ω r) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      apply congrArg (fun v : ℝ => f z*v)
      exact regularBlock_test_fold_eq W R D rank pBase cdfBase phat mhat
        (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-r) (State ω r)
        (fun i => W.chart_subset_state n ((hgeom (htr r hr)).2.1 i))
        ((hgeom (htr r hr)).2.2)
    rw [hval (ρ t ω) hct,hval (ρ s ω) ((min_le_min hst le_rfl).trans hct)]
  refine ⟨hmean.1.congr heq,?_⟩
  rw [← integral_congr_ae (ae_restrict_of_ae heq)]
  exact hmean.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
