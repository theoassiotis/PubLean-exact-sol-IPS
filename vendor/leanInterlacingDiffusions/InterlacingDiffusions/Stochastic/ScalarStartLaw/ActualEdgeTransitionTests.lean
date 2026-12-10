module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeBackwardLimit

/-! The terminal limit of the backward edge determinant, with the spatial
cutoffs already removed. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {ℱ : Filtration ℝ≥0 mΩ} {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "E₁" => fun upper (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1200000 in
/-- The product-test identity after the terminal limit. An actual
pointwise initial trace on the observed configurations is consumed
together with the uniform polynomial estimate. -/
theorem actualEdgeDeterminant_productTest_transition_of_initial_trace (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample = x i)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (hT : 0 < T) (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j))
    (hTrace : ∀ᵐ sample ∂P,
      Tendsto (fun ε : ℝ≥0 => ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) ε
          (fun i => (S i).path T sample) y) (𝓝[Ioi 0] 0)
        (𝓝 (∏ j, f j ((S j).path T sample)))) :
    (∫ sample, ∏ j, f j ((S j).path T sample) ∂P) =
      ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) T x y := by
  classical
  let K := univ.pi (fun j => Icc (l j) (u j))
  let w (z : Fin (n+1) → ℝ) := ∏ j, f j (z j)
  let Q (r : ℝ) (z : Fin (n+1) → ℝ) :=
    ∫ y in K, w y * edgeDeterminant (E₁ side) r z y
  let X (sample : Ω) (j : Fin (n+1)) := (S j).path T sample
  let e (j : ℕ) := 1/((j : ℝ)+1)
  let ep (j : ℕ) := (e j).toNNReal
  have he (j : ℕ) : 0 < e j := by dsimp only [e]; positivity
  have heB (j : ℕ) : e j ≤ 1 := by
    dsimp only [e]
    exact (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hep (j : ℕ) : (ep j : ℝ) = e j := Real.coe_toNNReal _ (he j).le
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0' : Tendsto ep atTop (𝓝[Ioi 0] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [ep,Real.toNNReal_zero,Function.comp_def] using
        continuous_real_toNNReal.continuousAt.tendsto.comp h0,
      Eventually.of_forall fun j => Real.toNNReal_pos.mpr (he j)⟩
  have hQ₀ (j : ℕ) : Integrable (fun sample => Q (e j) (X sample)) P ∧
      (∫ sample, Q (e j) (X sample) ∂P) = Q ((T : ℝ)+e j) x :=
    actualEdgeDeterminant_productTest_positiveEpsilon d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S x hx hStart
      hLive hcontact bound hbound hMoment (e j) (he j) l u hlu hbox f hf hsupp
  obtain ⟨C,hC,hBound⟩ := exists_actualEdgeDeterminant_productTest_bound d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side 1 l u hlu hbox f hf hsupp
  have hDom (j : ℕ) : ∀ᵐ sample ∂P, ‖Q (e j) (X sample)‖ ≤ C*bound sample := by
    filter_upwards [hLive,hMoment] with sample hL hM
    have heB' : (e j).toNNReal ≤ (1 : ℝ≥0) := by
      simpa only [Real.toNNReal_one] using Real.toNNReal_mono (heB j)
    exact (hBound _ (he j) heB' _ (hL T le_rfl)).trans
      (mul_le_mul_of_nonneg_left (hM T le_rfl) hC)
  have hPoint : ∀ᵐ sample ∂P, Tendsto (fun j => Q (e j) (X sample)) atTop (𝓝 (w (X sample))) := by
    filter_upwards [hTrace] with sample hh
    simpa only [Q,X,K,w,Function.comp_def,hep] using hh.comp h0'
  have hIntegral := tendsto_integral_of_dominated_convergence (fun sample => C * bound sample)
    (fun j => (hQ₀ j).1.aestronglyMeasurable) (hbound.const_mul C) hDom hPoint
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKI (z : Fin (n+1) → ℝ) (hz : z ∈ K) (j : Fin (n+1)) : z j ∈ I :=
    hbox j (hz j (mem_univ _))
  have hw : Continuous w := continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  obtain ⟨J,_⟩ := exists_actualEdgeWeightedIntegral_backward_jets d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hK hKI w hw.continuousOn
  have hTc : ContinuousAt (fun r : ℝ => Q r x) (T : ℝ) :=
    (J.hasDerivAt_time T x ⟨NNReal.coe_pos.mpr hT,hx⟩).continuousAt
  have hRight : Tendsto (fun j => Q ((T : ℝ)+e j) x) atTop (𝓝 (Q T x)) := by
    have h : Tendsto (fun j => (T : ℝ)+e j) atTop (𝓝 (T : ℝ)) := by
      simpa only [add_zero] using h0.const_add (T : ℝ)
    exact hTc.tendsto.comp h
  have hEq : (fun j => ∫ sample, Q (e j) (X sample) ∂P) = (fun j => Q ((T : ℝ)+e j) x) :=
    funext fun j => (hQ₀ j).2
  rw [hEq] at hIntegral
  exact tendsto_nhds_unique hIntegral hRight

end InterlacingDiffusions.Stochastic.ScalarStartLaw
