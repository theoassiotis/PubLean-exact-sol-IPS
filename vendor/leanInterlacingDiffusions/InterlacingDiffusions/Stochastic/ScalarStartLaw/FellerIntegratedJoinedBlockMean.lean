module

public import InterlacingDiffusions.Stochastic.C12IntegratedJoinedBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! Stopped means for the actual block formed from the lifetime scalar laws
and full absorbed cumulative distribution. All coefficient identities hold
for the original primal and Siegmund-dual diffusions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "bhat" => (fun r => deriv a r-b r)
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)

set_option maxHeartbeats 1800000 in
/-- The literal actual backward block has zero conditional stopped
increment on any past event. The trace retains positive remaining time
and interior coordinates, and active X walls come from Y coordinates. -/
theorem actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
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
    (hCU : C ⊆ C12IntegratedBlock.domain (fun _ => D₀) θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * C12Block.test rank p cdf phat mhat (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-s) w ∂μ
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)
    let D (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable D P ∧ (∫ ω in A₀, D ω ∂P) = 0 := by
  let W (ω : Ω) (s : ℝ≥0) := Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)
  have hgeom {s : ℝ} {w : (Fin nx ⊕ Fin ny) → ℝ} (hw : (s,w) ∈ C) :
      0 < θ-s ∧ ∀ i, w i ∈ I :=
    ⟨(hCU hw).1,fun i => ((hCU hw).2 i).2⟩
  obtain ⟨K,hPDE⟩ := exists_actualFellerBlock_joint_row_families
    F G R hNull hc hk hv hLower hUpper rank xp yp hxp hyp
  let J (z : A) (i j : Fin nx ⊕ Fin ny) := (K i j).jets z
  have hapos : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      0 ≤ diffusionBlockRowCoefficient a a i (W ω s i) := by
    filter_upwards [htrace] with ω htr s hs i
    cases i <;> exact (R.positive _ ((hgeom (htr s hs)).2 _)).le
  have hscale : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j, mhat ((Y j).path s ω) ≠ 0 := by
    filter_upwards [htrace] with ω htr s hs j
    exact (scalarScaleDensity_pos a b c hk _).ne'
  have hCDF : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      HasDerivAt (fun r => cdf (θ-s) r ((yp z k).val))
        (-phat (θ-s) ((yp z k).val) ((Y j).path s ω)) ((Y j).path s ω) := by
    filter_upwards [htrace] with ω htr s hs j z k
    have h := hgeom (htr s hs)
    exact actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hLower
      (Or.inl hUpper) (Real.toNNReal_pos.mpr h.1) ⟨_,h.2 (.inr j)⟩ (yp z k)
  have hsym : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      phat (θ-s) ((yp z k).val) ((Y j).path s ω) * mhat ((yp z k).val) =
        phat (θ-s) ((Y j).path s ω) ((yp z k).val) * mhat ((Y j).path s ω) := by
    filter_upwards [htrace] with ω htr s hs j z k
    have h := hgeom (htr s hs)
    exact actual_dual_density_source_speed_symmetry G R hNull hc hk
      (Real.toNNReal_pos.mpr h.1) (yp z k) ⟨_,h.2 (.inr j)⟩
  let σ (r : ℝ) := Real.sqrt (2*a r)
  have hbdd (i : Fin nx ⊕ Fin ny) :
      ∃ N : ℝ≥0, ∀ w ∈ C, ‖σ (w.2 i)‖ ≤ (N : ℝ) := by
    have hscreen : ContinuousOn (fun w : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => w.2 i) C :=
      ((continuous_apply i).comp continuous_snd).continuousOn
    have hσ : ContinuousOn (fun w : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => ‖σ (w.2 i)‖) C :=
      ((continuousOn_const.mul R.diffusion.continuousOn).sqrt.norm).comp hscreen
        (fun _ hw => (hgeom hw).2 i)
    obtain ⟨n,hn⟩ := (hC.image_of_continuousOn hσ).bddAbove
    exact ⟨n.toNNReal,fun w hw => (hn ⟨w,hw,rfl⟩).trans (Real.le_coe_toNNReal n)⟩
  choose N hN using hbdd
  have hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖diffusionBlockRowCoefficient σ σ i (W ω s i)‖ ≤ (N i : ℝ) := by
    intro i
    filter_upwards [htrace] with ω htr s hs
    cases i with
    | inl i => exact hN (.inl i) _ (htr s hs)
    | inr i => exact hN (.inr i) _ (htr s hs)
  exact joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero brownian hB ℱ hBa hind hcross hjoint
    a b a bhat lower upper cutX cutY X Y κ hκX hκY μ rank p cdf phat mhat (fun z j => (xp z j).val) (fun z j => (yp z j).val)
    (fun _ => D₀) (fun _ => isOpen_Ioi.prod R.isOpen) J θ
    (fun i j => (K i j).value) (fun i j => (K i j).time) (fun i j => (K i j).space)
    (fun i j => (K i j).hessian)
    (fun z i j t x hx => by cases i <;> exact hPDE z _ j t x hx)
    f hf C hC hCU htrace hcontactL hcontactU hapos hscale hCDF hsym
    q hqa hqc T s t hst hcut N hnoise A₀ hA₀

set_option maxHeartbeats 1800000 in
/-- The stopped backward-block mean on a compact trace of any genuine
joined prefix. The hypotheses on the trace retain positive remaining time
and interior coordinates, and every active X wall is a Y coordinate. -/
theorem actualFeller_joinedPrefix_integrated_block_closed_exit_mean
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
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
    (hCU : C ⊆ C12IntegratedBlock.domain (fun _ => D₀) θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω) :
    let Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * C12Block.test rank p cdf phat mhat (fun j => (xp z j).val) (fun j => (yp z j).val) (θ-s) w ∂μ
    Integrable (fun ω => Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω))) P ∧
    (∫ ω, Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω)) ∂P) = 0 := by
  have h := actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero
    F G R hNull hc hk hv hLower hUpper brownian hB ℱ hBa hind hcross hjoint
    lower upper cutX cutY X Y κ hκX hκY μ rank xp yp hxp hyp θ f hf C hC hCU
    htrace hcontactL hcontactU q hqa hqc T 0 t bot_le hcut univ MeasurableSet.univ
  have _ := ht
  simpa only [zero_min,NNReal.coe_zero,NNReal.coe_min,Measure.restrict_univ] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
