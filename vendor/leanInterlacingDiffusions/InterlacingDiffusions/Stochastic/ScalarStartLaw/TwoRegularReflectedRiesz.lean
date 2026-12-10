module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedBorelBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RieszKernelIdentity
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Riesz rows and earlier-time factorization for the actual scalar
transition between two reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "speed" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "H" => Lp ℂ 2 speed
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb

include R in
theorem exists_reflectedL2Evaluation {t : ℝ≥0} (ht : 0 < t) :
    ∃ e : ℝ → (H →L[ℂ] ℂ), Continuous e ∧ ∀ (x : ℝ) (f : H),
      e x f = ∫ y, f y ∂K t x := by
  obtain ⟨M, hM, hB⟩ := F.exists_ambientReflectedTimeKernel_borel_bounds hlu hNull Lb hb R ht
  have hMid : (l+u)/2 ∈ I := ⟨by linarith, by linarith⟩
  let W := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hMid).some
  have hs := scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R
  have hFin (x : ℝ) (_ : x ∈ J) : IsFiniteMeasure (K t x) := inferInstance
  have hAC (x : ℝ) (_ : x ∈ J) :=
    F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R ht x
  have hB' : CompactNonnegativeL2Bounds speed (K t) I J M := by
    constructor
    intro A _ _ f g hg _ C hC _ hf
    simpa only [Real.norm_eq_abs] using hB f g hg ⟨C,hC⟩ hf
  let e := restrictedKernelL2Evaluation W hs hFin hAC hM hB'
  refine ⟨fun x => e (projIcc l u hlu.le x),
    (restrictedKernelL2Evaluation_continuous W hs hFin hAC hM hB').comp continuous_projIcc, ?_⟩
  intro x f
  rw [restrictedKernelL2Evaluation_apply,
    F.ambientReflectedTimeKernel_projIcc hlu hNull Lb hb t x]

/-- The evaluation vector for the actual ambient transition at positive
time. Exterior starts use the projection already used by the kernel. -/
def reflectedRieszRow (t : ℝ≥0) (x : ℝ) : H :=
  if ht : 0 < t then
    (InnerProductSpace.toDual ℂ H).symm
      ((F.exists_reflectedL2Evaluation hlu hNull Lb hb R ht).choose x)
  else 0

local notation "q" => F.reflectedRieszRow hlu hNull Lb hb R

theorem reflectedRieszRow_eval {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (f : H) :
    inner ℂ (q t x) f = ∫ y, f y ∂K t x := by
  rw [reflectedRieszRow, dite_eq_left ht, InnerProductSpace.toDual_symm_apply]
  exact (F.exists_reflectedL2Evaluation hlu hNull Lb hb R ht).choose_spec.2 x f

theorem reflectedRieszRow_indicator {t : ℝ≥0} (ht : 0 < t) (x : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (hνA : speed A ≠ ∞) :
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) = ((K t x).real A : ℂ) := by
  rw [F.reflectedRieszRow_eval hlu hNull Lb hb R ht]
  have hAC := F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R ht x
  have hRep : (fun y => indicatorConstLp 2 hA hνA (1 : ℂ) y) =ᵐ[speed]
      A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  rw [integral_congr_ae (hAC.ae_le hRep), integral_indicator hA, setIntegral_const,
    Complex.real_smul, mul_one]

theorem reflectedRieszRow_continuous {t : ℝ≥0} (ht : 0 < t) : Continuous (q t) := by
  have hE := F.exists_reflectedL2Evaluation hlu hNull Lb hb R ht
  have he := (InnerProductSpace.toDual ℂ H).symm.continuous.comp hE.choose_spec.1
  exact he.congr (fun x => by simp only [Function.comp_apply, reflectedRieszRow, dite_eq_left ht])

theorem reflectedRieszRow_real_ae {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    (fun y => q t x y) =ᵐ[speed] fun y => (((K t x).rnDeriv speed y).toReal : ℂ) :=
  rieszEvaluation_ae_eq_rnDeriv
    (F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R ht x) (q t x)
    (F.reflectedRieszRow_indicator hlu hNull Lb hb R ht x)

include R in
theorem reflectedRieszRow_integrable {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (f : H) :
    Integrable (fun y => f y) (K t x) :=
  (rieszEvaluation_integral
    (F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R ht x) (q t x) f
    (F.reflectedRieszRow_indicator hlu hNull Lb hb R ht x)).1

/-- Advancing the physical row by a further time acts by the original
self-adjoint speed-L² operator, including for starts at either wall. -/
theorem reflectedRieszRow_add {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) (x : ℝ) :
    q (r+s) x = S s (q r x) := by
  have hrs : 0 < r+s := hr.trans_le (le_add_of_nonneg_right s.coe_nonneg)
  have hACr := F.ambientReflectedTimeKernel_absolutelyContinuous hlu hNull Lb hb R hr x
  have hSym := (F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb s).isSymmetric
  apply ext_inner_right (𝕜 := ℂ)
  intro f
  have hInt := F.reflectedRieszRow_integrable hlu hNull Lb hb R hrs x f
  have hComp := F.ambientReflectedTimeKernel_add hlu hNull Lb hb r s
  rw [hComp] at hInt
  have hF := kernelL2Operator_apply_ae speed (K s)
    (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb s)
    (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb s) f
  change (fun y => S s f y) =ᵐ[speed] fun y => ∫ z, f z ∂K s y at hF
  calc
    inner ℂ (q (r+s) x) f = ∫ y, f y ∂K (r+s) x :=
      F.reflectedRieszRow_eval hlu hNull Lb hb R hrs x f
    _ = ∫ y, (∫ z, f z ∂K s y) ∂K r x := by
      rw [hComp]
      exact Kernel.integral_comp hInt
    _ = ∫ y, S s f y ∂K r x := integral_congr_ae (hACr.ae_le hF.symm)
    _ = inner ℂ (q r x) (S s f) := (F.reflectedRieszRow_eval hlu hNull Lb hb R hr x (S s f)).symm
    _ = inner ℂ (S s (q r x)) f := (hSym _ _).symm

/-- Row vectors vary jointly in time and start at every positive time. -/
theorem reflectedRieszRow_continuousOn_positive :
    ContinuousOn (fun p : ℝ × ℝ => q p.1.toNNReal p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  let r : ℝ≥0 := (p.1 / 2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrp : (r : ℝ) < p.1 := by rw [Real.coe_toNNReal _ (by positivity)]; linarith
  let V (v : ℝ × ℝ) := S (v.1 - r).toNNReal (q r v.2)
  let w (v : ℝ × ℝ) : ℝ := v.1 - (r : ℝ)
  have hw : Continuous w := continuous_fst.sub continuous_const
  have hS0 : ContinuousAt (fun s : ℝ => S s.toNNReal) (w p) :=
    (F.reflectedL2Operator_hasDerivAt hlu hNull Lb hb R (sub_pos.mpr hrp)).continuousAt
  have hS : ContinuousAt (fun v : ℝ × ℝ => S (v.1 - r).toNNReal) p :=
    hS0.comp hw.continuousAt
  have hC : ContinuousAt V p := hS.clm_apply
    ((F.reflectedRieszRow_continuous hlu hNull Lb hb R hr).comp continuous_snd).continuousAt
  have hEqAway : V =ᶠ[𝓝 p] fun v => q v.1.toNNReal v.2 := by
    have hNear : ∀ᶠ v : ℝ × ℝ in 𝓝 p, (r : ℝ) < v.1 :=
      (continuous_fst.tendsto p).eventually (Ioi_mem_nhds hrp)
    filter_upwards [hNear] with v hv
    have hEq : r + (v.1 - r).toNNReal = v.1.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hv.le),
        Real.coe_toNNReal _ (r.coe_nonneg.trans hv.le)]
      ring
    change V v = q v.1.toNNReal v.2
    rw [← hEq, F.reflectedRieszRow_add hlu hNull Lb hb R hr]
  exact (hC.congr hEqAway).continuousWithinAt

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
