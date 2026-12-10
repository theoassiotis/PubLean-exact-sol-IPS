module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperCollision
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedKernel

/-! Alternating integration on the literal independent two-wall
reflected source paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
  (x : Fin n → Icc l u)

/-- The independent upper coordinates of the genuine two-wall scalar
families on their given vector Brownian basis. -/
def twoRegularUpperPath (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ((F i).reflected (x i)).path t ω

theorem twoRegularUpperPath_adapted : StronglyAdapted ℱ (twoRegularUpperPath F x) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (((F i).reflected (x i)).path_adapted t).measurable).stronglyMeasurable

theorem twoRegularUpperPath_initial (ω : Ω) :
    twoRegularUpperPath F x 0 ω = fun i => (x i).val := by
  funext i
  exact ((F i).reflected (x i)).path_initial E.regular (mem_univ _) (subset_univ _)
    ⟨by linarith [(x i).property.1],by linarith [(x i).property.2]⟩ ω

theorem ae_twoRegularUpperPath_continuous_mem (hlu : l < u) :
    ∀ᵐ ω ∂P, Continuous (fun t => twoRegularUpperPath F x t ω) ∧
      ∀ t i, twoRegularUpperPath F x t ω i ∈ Icc l u := by
  have hPath (i : Fin n) : ∀ᵐ ω ∂P,
      Continuous (fun t => ((F i).reflected (x i)).path t ω) ∧
        ∀ t, ((F i).reflected (x i)).path t ω ∈ Icc l u :=
    ((F i).reflected (x i)).path_regular E.regular (mem_univ _) (by linarith)
      hlu (by linarith) (subset_univ _)
  filter_upwards [ae_all_iff.mpr hPath] with ω hω
  exact ⟨continuous_pi (fun i => (hω i).1),fun t i => (hω i).2 t⟩

/-- The actual independent upper diffusion law with only collision
killing. Either physical reflecting endpoint is a live state. -/
def twoRegularUpperCollisionKilledLaw (t : ℝ≥0) : Measure (Fin n → ℝ) :=
  reflectedCollisionKilledLaw P (twoRegularUpperPath F x) t

instance isFiniteMeasure_twoRegularUpperCollisionKilledLaw (t : ℝ≥0) :
    IsFiniteMeasure (twoRegularUpperCollisionKilledLaw F x t) := by
  unfold twoRegularUpperCollisionKilledLaw
  infer_instance

/-- Signed Karlin–McGregor identity for the literal two-wall paths.
The marginals are the actual unrestricted reflected scalar laws. -/
theorem integral_twoRegularUpperCollisionKilledLaw_eq
    (hlu : l < u) (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (anchor : Fin n) (hx : StrictMono (fun i => (x i).val)) (T : ℝ≥0)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂twoRegularUpperCollisionKilledLaw F x T) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i =>
        Measure.map (((F i).reflected (x i)).path T) P) := by
  let σ (r : ℝ) := Real.sqrt (2*a r)
  obtain ⟨Ls,hs,hbc⟩ := ScalarTwoRegularSiegmundFamily.noise_and_drift_lipschitz hlu L hb E
  obtain ⟨Cs,hse,_,hsB⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Ls hs
  obtain ⟨Cb,hbe,_,hbB⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le L hbc
  let H := T+1
  let U := T+H
  have hTH : T < H := lt_add_of_pos_right T zero_lt_one
  have hTU : T ≤ U := le_self_add
  choose Z hZ using fun i => (F i).exists_picardAgreement hlu hNull L Ls Cs Cb hse hbe hsB hbB H
  choose Z' hZ' using fun i => (F i).exists_picardAgreement hlu hNull L Ls Cs Cb hse hbe hsB hbB U
  have hAgree : ∀ᵐ ω ∂P, ∀ s ≤ T,
      (fun i => (Z' i (x i)).solution.path s ω) = twoRegularUpperPath F x s ω := by
    filter_upwards [ae_all_iff.mpr (fun i => hZ' i (x i))] with ω hω s hsT
    exact funext (fun i => hω i s (hsT.trans hTU))
  rw [twoRegularUpperCollisionKilledLaw, ← reflectedCollisionKilledLaw_congr_prefix P _ _ T hAgree]
  have hAlt := integral_fixedWallCollisionKilledLaw_eq_actualScalarRows hse hbe hsB hbB hlu
    Z hNull hPaths hVector x hx (fun i => Z' i (x i)) anchor T hTH le_rfl f hf C hC hBnd
  have hRows (i : Fin n) :
      Measure.map ((Z i (x i)).solution.path T) P =
        Measure.map (((F i).reflected (x i)).path T) P :=
    Measure.map_congr ((hZ i (x i)).mono fun _ hω => hω T hTH.le)
  simpa only [hRows] using hAlt

end InterlacingDiffusions.Stochastic.ScalarStartLaw
