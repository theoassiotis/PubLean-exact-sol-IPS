module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedBlockJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignLimit
public import InterlacingDiffusions.Stochastic.C12IntegratedRegularBlockMean

/-! The actual compact two-wall backward block on arbitrary joined
reflected-upper and unreflected-lower prefixes. The proof is independent
of the construction of the initial vectors and the chosen prefix clock. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 4
set_option quotPrecheck false
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (L : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u)

local notation "Interior" => Ioo l u
local notation "ClosedInterval" => Icc l u
local notation "EvenInterval" => Ioo (2*l-u) (2*u-l)
local notation "mid" => ((l+u)/2)
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "phat" => actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull₀ hc hkhat
local notation "p₀" => (fun (t x y : ℝ) => L.reflectedLebesgueDensity hlu hNull₀ Lb hb R t.toNNReal x y)
local notation "p" => (fun (t x y : ℝ) => twoWallNeumannEven l u (fun s w => p₀ s w y) t x)
local notation "cdf₀" => (fun (t x y : ℝ) => L.reflectedClosedRealCDF hlu t.toNNReal x y)
local notation "cdf" => (fun (t x y : ℝ) => twoWallNeumannEven l u (fun s w => cdf₀ s w y) t x)
local notation "bhat" => (fun x => deriv a x-b x)
local notation "σ" => (fun x => Real.sqrt (2*a x))

/-- The literal block-action increment on the actual stopped prefix
has zero mean on every earlier filtration event. At a moving contact,
the CDF derivative and dual symmetry cancel the determinant derivative.
At either physical wall the original upper Neumann jet vanishes. -/
theorem actualTwoRegular_joinedPrefix_product_block_closed_exit_setIntegral_increment_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {nx ny : ℕ}
    (brownian : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω-brownian i s ω) (fun ω => brownian k t ω-brownian k s ω) P)
    (hjoint : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω-brownian i s ω,brownian k t ω-brownian k s ω)) inferInstance) (ℱ s) P)
    (lower upper : Fin nx → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin nx → Ω → ℝ≥0) (cutY : Fin ny → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      σ b (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      σ bhat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ Interior)
    (hKY : IsCompact KY) (hKYI : KY ⊆ Interior)
    (μ : Measure ((Fin nx ⊕ Fin ny) → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : ((Fin nx ⊕ Fin ny) → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
    (hCgeom : ∀ z ∈ C, 0 < θ-z.1 ∧ (∀ i, z.2 (.inl i) ∈ ClosedInterval) ∧
      ∀ j, z.2 (.inr j) ∈ Interior)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      ((r : ℝ),Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, (X i).path r ω = lower i ω r →
      (∃ j, (X i).path r ω = (Y j).path r ω) ∨ (X i).path r ω = l ∨ (X i).path r ω = u)
    (hcontactU : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, (X i).path r ω = upper i ω r →
      (∃ j, (X i).path r ω = (Y j).path r ω) ∨ (X i).path r ω = l ∨ (X i).path r ω = u)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q (r : ℝ) := L.actualTwoRegularProductBlockTest hlu hNull₀ Lb hb R G hc μ rank f (θ-r)
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)
    let D (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable D P ∧ (∫ ω in A₀, D ω ∂P) = 0 := by
  let ι := Fin nx ⊕ Fin ny
  let H := blockTerminalBox nx ny KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hμfin : μ univ < ⊤ := (hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))
  let _ : IsFiniteMeasure μ := ⟨hμfin⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hμH : μ.restrict H = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hH.measurableSet))
  let xp (z : H) (i : Fin nx) : Interior :=
    ⟨z.val (.inl i),hKXI (mem_univ_pi.mp z.property (.inl i))⟩
  let yp (z : H) (i : Fin ny) : Interior :=
    ⟨z.val (.inr i),hKYI (mem_univ_pi.mp z.property (.inr i))⟩
  have hxp (i : Fin nx) : Continuous (fun z => xp z i) :=
    ((continuous_apply (Sum.inl i : ι)).comp continuous_subtype_val).subtype_mk _
  have hyp (i : Fin ny) : Continuous (fun z => yp z i) :=
    ((continuous_apply (Sum.inr i : ι)).comp continuous_subtype_val).subtype_mk _
  let Dom (i : ι) := Ioi (0 : ℝ) ×ˢ Sum.elim
    (fun _ : Fin nx => EvenInterval) (fun _ : Fin ny => Interior) i
  have hDom (i : ι) : IsOpen (Dom i) := by
    cases i <;> exact isOpen_Ioi.prod isOpen_Ioo
  have hCU : C ⊆ C12IntegratedBlock.domain Dom θ := by
    intro z hz
    obtain ⟨ht,hX,hY⟩ := hCgeom z hz
    refine ⟨ht,fun i => ⟨ht,?_⟩⟩
    cases i with
    | inl i => exact twoRegular_physical_subset_even hlu (hX i)
    | inr j => exact hY j
  obtain ⟨J,hPDE,hWallL,hWallU⟩ :=
    L.exists_actualTwoRegularBlock_joint_row_families hlu hNull₀ Lb hb R G hc rank xp yp hxp hyp
  let K (z : H) (i k : ι) := (J i k).jets z
  let W (r : ℝ≥0) (ω : Ω) : ι → ℝ := Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)
  have hP : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ z i k,
      (K z i k).time (θ-r) (W r ω i) =
        diffusionBlockRowCoefficient a a i (W r ω i)*(K z i k).hessian (θ-r) (W r ω i) 1 1 +
        diffusionBlockRowCoefficient b bhat i (W r ω i)*(K z i k).space (θ-r) (W r ω i) 1 := by
    filter_upwards [htrace] with ω htr r hr z i k
    obtain ⟨ht,hX,hY⟩ := hCgeom _ (htr r hr)
    cases i with
    | inl i => exact hPDE z (.inl i) k _ _ ht (hX i)
    | inr i => exact hPDE z (.inr i) k _ _ ht (hY i)
  have hContact (w : Fin nx → Ω → C(ℝ≥0, ℝ))
      (h : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, (X i).path r ω = w i ω r →
        (∃ j, (X i).path r ω = (Y j).path r ω) ∨ (X i).path r ω = l ∨ (X i).path r ω = u) :
      ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, (X i).path r ω = w i ω r →
        (∃ j, (X i).path r ω = (Y j).path r ω) ∨
          (∀ z k, (K z (.inl i) k).space (θ-r) ((X i).path r ω) 1 = 0) := by
    filter_upwards [htrace,h] with ω htr hc' r hr i hi
    have ht := (hCgeom _ (htr r hr)).1
    rcases hc' r hr i hi with hw | hw | hw
    · exact Or.inl hw
    · right
      intro z k
      rw [hw]
      exact hWallL z i k _ ht
    · right
      intro z k
      rw [hw]
      exact hWallU z i k _ ht
  have ha (v : ℝ) (hv : v ∈ ClosedInterval) : 0 ≤ a v := by
    rw [← E.diffusion_eq hv]
    exact (E.regular.positive v (mem_univ _)).le
  have hapos : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, 0 ≤ diffusionBlockRowCoefficient a a i (W r ω i) := by
    filter_upwards [htrace] with ω htr r hr i
    have hg := hCgeom _ (htr r hr)
    cases i with
    | inl i => exact ha _ (hg.2.1 i)
    | inr i => exact ha _ (Ioo_subset_Icc_self (hg.2.2 i))
  have hm : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ j, mhat ((Y j).path r ω) ≠ 0 :=
    Eventually.of_forall fun _ _ _ _ => (scalarScaleDensity_pos a b mid one_pos _).ne'
  have hCDF : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ j z k,
      HasDerivAt (fun v => cdf (θ-r) v (yp z k).val)
        (-phat (θ-r) (yp z k).val ((Y j).path r ω)) ((Y j).path r ω) := by
    filter_upwards [htrace] with ω htr r hr j z k
    have hg := hCgeom _ (htr r hr)
    exact L.reflectedClosedRealCDF_even_hasDerivAt_of_mem hlu hNull₀ G hc hkhat
      hg.1 ⟨_,hg.2.2 j⟩ (yp z k)
  have hsym (r v v' : ℝ) (hr : 0 < r) (hv : v ∈ Interior) (hv' : v' ∈ Interior) :
      phat r v v' * mhat v = phat r v' v * mhat v' := by
    have h := twoRegular_dualDensity_source_speed_symmetry hNull₀ G hc
      (Real.toNNReal_pos.mpr hr) ⟨v,hv⟩ ⟨v',hv'⟩
    have hc₀ : mid ∈ ClosedInterval := ⟨by linarith,by linarith⟩
    rw [E.scaleDensity_change_anchor hc₀ (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hv),
      E.scaleDensity_change_anchor hc₀ (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hv')]
    simpa only [actualLifetimeRegularDensityReal,mul_left_comm] using congrArg (mhat c * ·) h
  have hSym : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ j z k,
      phat (θ-r) (yp z k).val ((Y j).path r ω) * mhat (yp z k).val =
        phat (θ-r) ((Y j).path r ω) (yp z k).val * mhat ((Y j).path r ω) := by
    filter_upwards [htrace] with ω htr r hr j z k
    have hg := hCgeom _ (htr r hr)
    exact hsym _ _ _ hg.1 (yp z k).property (hg.2.2 j)
  have hσ : ContinuousOn σ ClosedInterval :=
    ((continuousOn_const.mul (E.regular.diffusion.continuousOn.mono (subset_univ _))).sqrt).congr
      (fun v hv => congrArg (fun x : ℝ => Real.sqrt (2*x)) (E.diffusion_eq hv).symm)
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hNoise (i : ι) : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      ‖diffusionBlockRowCoefficient σ σ i (W r ω i)‖ ≤ (N.toNNReal : ℝ) := by
    filter_upwards [htrace] with ω htr r hr
    have hg := hCgeom _ (htr r hr)
    cases i with
    | inl i => exact (hN _ (hg.2.1 i)).trans (Real.le_coe_toNNReal N)
    | inr j => exact (hN _ (Ioo_subset_Icc_self (hg.2.2 j))).trans (Real.le_coe_toNNReal N)
  have hmean := joinedPrefix_integrated_regular_block_closed_exit_setIntegral_increment_zero
    brownian hB ℱ hBa hind hcross hjoint a b a bhat lower upper cutX cutY X Y κ hκX hκY
    ν rank p cdf phat mhat (fun z i => (xp z i).val) (fun z j => (yp z j).val) Dom hDom K θ
    (fun i k => (J i k).value) (fun i k => (J i k).time)
    (fun i k => (J i k).space) (fun i k => (J i k).hessian)
    (fun z : H => f z.val) (hf.comp continuous_subtype_val) C hC hCU htrace hP
    (hContact lower hcontactL) (hContact upper hcontactU) hapos hm hCDF hSym
    q hqa hqc T s t hst hcut (fun _ => N.toNNReal) hNoise A₀ hA₀
  let Q (r : ℝ) := L.actualTwoRegularProductBlockTest hlu hNull₀ Lb hb R G hc μ rank f (θ-r)
  let Qe (r : ℝ) (v : ι → ℝ) :=
    ∫ z : H, f z.val * C12Block.test rank p cdf phat mhat
      (fun i => (xp z i).val) (fun i => (yp z i).val) (θ-r) v ∂ν
  have hTest (r : ℝ) (v : ι → ℝ) (hX : ∀ i, v (.inl i) ∈ ClosedInterval)
      (hY : ∀ i, v (.inr i) ∈ Interior) : Qe r v = Q r v := by
    let g (z : ι → ℝ) := f z * C12Block.test rank p cdf phat mhat
      (fun i => z (.inl i)) (fun i => z (.inr i)) (θ-r) v
    change (∫ z : H, g z.val ∂μ.comap Subtype.val) = _
    rw [integral_subtype_comap hH.measurableSet g,hμH]
    unfold Q actualTwoRegularProductBlockTest productBlockTest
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
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  have heq : (fun ω => Qe (ρ t ω) (W (ρ t ω) ω)-Qe (ρ s ω) (W (ρ s ω) ω)) =ᵐ[P]
      (fun ω => Q (ρ t ω) (W (ρ t ω) ω)-Q (ρ s ω) (W (ρ s ω) ω)) := by
    filter_upwards [htrace,hcut] with ω htr hct
    have hr (r : ℝ≥0) (hr : r ≤ κ ω) : Qe r (W r ω) = Q r (W r ω) :=
      hTest r (W r ω) (hCgeom _ (htr r hr)).2.1 (hCgeom _ (htr r hr)).2.2
    rw [hr (ρ t ω) hct,hr (ρ s ω) ((min_le_min hst le_rfl).trans hct)]
  exact ⟨hmean.1.congr heq,(integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hmean.2⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
