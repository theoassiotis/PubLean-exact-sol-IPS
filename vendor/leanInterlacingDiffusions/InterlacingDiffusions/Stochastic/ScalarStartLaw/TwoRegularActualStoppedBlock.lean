module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedBlockJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignLimit

/-! Actual compact terminal block means for the two finite regular reflecting
primal walls. On the stopped physical trace the even jet extensions give
exactly the original determinant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 4
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E₀ : ScalarTwoRegularExtension a b l u}
  (L : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E₀) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E₀.diffusion E₀.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {nx n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (δ : ℕ → ℝ) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    l u (scalarInteriorHorizon j) (lower F w δ j) (upper F w δ j) (fun i _ => x i))

set_option quotPrecheck false
local notation "Idx" => (Fin nx ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "U" => Ioo (2*l-u) (2*u-l)
local notation "mid" => ((l+u)/2)
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E₀.regular.positive c (mem_univ c)) one_pos))
local notation "phat" => actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E₀)) hNull₀ hc hkhat
local notation "p₀" => (fun (r v z : ℝ) => L.reflectedLebesgueDensity hlu hNull₀ Lb hb R r.toNNReal v z)
local notation "p" => (fun (r v z : ℝ) => twoWallNeumannEven l u (fun s x => p₀ s x z) r v)
local notation "cdf₀" => (fun (r v z : ℝ) => L.reflectedClosedRealCDF hlu r.toNNReal v z)
local notation "cdf" => (fun (r v z : ℝ) => twoWallNeumannEven l u (fun s x => cdf₀ s x z) r v)
local notation "κ" => (fun j => DualInterlacingClock.stageClock F (δ j) j)
local notation "Z" => (rawState F w δ x S)
local notation "Q₀" => (L.actualTwoRegularProductBlockTest hlu hNull₀ Lb hb R G hc)

/-- The actual tested determinant, with no extensions of the scalar entries,
has zero stopped mean increment on each earlier event. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero
    (hcross : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω) P)
    (hjoint : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω,
         (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω)) inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    let Q (r : ℝ≥0) := Q₀ μ rank f (θ-(r : ℝ))
    let Δ (ω : Ω) := cutoffTest F w δ x S Q t j ω - cutoffTest F w δ x S Q s j ω
    Integrable Δ P ∧ (∫ω in A₀, Δ ω ∂P) = 0 := by
  let H := blockTerminalBox nx (n+1) KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hμfin : μ univ < ⊤ := (hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))
  let _ : IsFiniteMeasure μ := ⟨hμfin⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hsupp : ∀ᵐ z ∂μ, z ∈ H := ae_mono hμ (ae_restrict_mem hH.measurableSet)
  have hres : μ.restrict H = μ := Measure.restrict_eq_self_of_ae_mem hsupp
  let xp (z : H) (i : Fin nx) : I := ⟨z.val (.inl i),hKXI (mem_univ_pi.mp z.property (.inl i))⟩
  let yp (z : H) (i : Fin (n+1)) : I := ⟨z.val (.inr i),hKYI (mem_univ_pi.mp z.property (.inr i))⟩
  have hxp (i : Fin nx) : Continuous (fun z => xp z i) :=
    ((continuous_apply (Sum.inl i : Idx)).comp continuous_subtype_val).subtype_mk _
  have hyp (i : Fin (n+1)) : Continuous (fun z => yp z i) :=
    ((continuous_apply (Sum.inr i : Idx)).comp continuous_subtype_val).subtype_mk _
  obtain ⟨J,hPDE,hWallL,hWallU⟩ :=
    L.exists_actualTwoRegularBlock_joint_row_families hlu hNull₀ Lb hb R G hc rank xp yp hxp hyp
  have hCDF (z : H) (k : Fin (n+1)) (r v : ℝ) (hr : 0 < r) (hv : v ∈ I) :
      HasDerivAt (fun h => cdf r h (yp z k).val) (-phat r (yp z k).val v) v :=
    L.reflectedClosedRealCDF_even_hasDerivAt_of_mem hlu hNull₀ G hc hkhat hr ⟨v,hv⟩ (yp z k)
  have hsym (r v v' : ℝ) (hr : 0 < r) (hv : v ∈ I) (hv' : v' ∈ I) :
      phat r v v' * mhat v = phat r v' v * mhat v' := by
    have h := twoRegular_dualDensity_source_speed_symmetry hNull₀ G hc
      (Real.toNNReal_pos.mpr hr) ⟨v,hv⟩ ⟨v',hv'⟩
    have hm : mid ∈ Icc l u := ⟨by linarith, by linarith⟩
    rw [E₀.scaleDensity_change_anchor hm (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hv),
      E₀.scaleDensity_change_anchor hm (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hv')]
    simpa only [actualLifetimeRegularDensityReal,mul_left_comm] using congrArg (mhat c * ·) h
  have hmean := stoppedBlock_setIntegral_increment_zero F w δ x S hcross hjoint E₀ ν rank
    p cdf phat mhat (fun z i => (xp z i).val) (fun z i => (yp z i).val) (fun z i => (yp z i).property)
    U isOpen_Ioo (twoRegular_physical_subset_even hlu) J hPDE hWallL hWallU
    (fun v _ => (scalarScaleDensity_pos a b mid one_pos v).ne') hCDF hsym
    (fun z : H => f z.val) (hf.comp continuous_subtype_val) θ s t hst htθ A₀ hA₀ j
  have hTest (r : ℝ≥0) (v : Idx → ℝ) (hX : ∀ i, v (.inl i) ∈ Icc l u)
      (hY : ∀ i, v (.inr i) ∈ I) :
      (∫ z : H, f z.val * C12Block.test rank p cdf phat mhat
        (fun i => (xp z i).val) (fun i => (yp z i).val) (θ-(r : ℝ)) v ∂ν) =
      Q₀ μ rank f (θ-(r : ℝ)) v := by
    let g (z : Idx → ℝ) := f z * C12Block.test rank p cdf phat mhat
      (fun i => z (.inl i)) (fun i => z (.inr i)) (θ-(r : ℝ)) v
    change (∫ z : H, g z.val ∂μ.comap Subtype.val) = _
    rw [integral_subtype_comap hH.measurableSet g,hres]
    unfold ScalarTwoRegularSiegmundFamily.actualTwoRegularProductBlockTest productBlockTest
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [g]
      congr 1
      rw [C12Block.test_eq_rowKernelDet]
      apply congrArg Matrix.det
      funext i k
      cases i with
      | inl i =>
        cases k with
        | inl k => exact twoWallNeumannEven_eq_of_mem (fun s x => p₀ s x (z (.inl k))) (hX i)
        | inr k =>
          simp only [productBlockMatrix,Matrix.of_apply,diffusionBlockRows]
          rw [twoWallNeumannEven_eq_of_mem (fun s x => cdf₀ s x (z (.inr k))) (hX i)]
      | inr i =>
        cases k with
        | inl k =>
          simp only [productBlockMatrix,Matrix.of_apply,diffusionBlockRows]
          congr 1
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [isOpen_Ioo.mem_nhds (hY i)] with x hx
          exact twoWallNeumannEven_eq_of_mem (fun s v => p₀ s v (z (.inl k))) (Ioo_subset_Icc_self hx)
        | inr k => rfl
  have hcap (T : ℝ≥0) (ω : Ω) :=
    hTest (min T (κ j ω)) (Z j (min T (κ j ω)) ω)
      (rawState_mem F w δ x S j ω _ (min_le_right _ _)).1
      (fun k => (E k).inside j ((rawState_mem F w δ x S j ω _ (min_le_right _ _)).2 k))
  dsimp only at hmean ⊢
  simp_rw [hcap] at hmean
  exact hmean

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
