module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeBlockTrace
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
import Mathlib.Tactic

/-! The strict initial trace of the actual two-level block determinant
on compact interior terminal sets. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k
local notation "Fc" => F.absorbedRealCDF
local notation "hkdual" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "pd" => actualLifetimeRegularDensity G R.dual hNull hc hkdual

/-- The initial trace against a continuous compact test on the chamber.
Its compact support lies in the physical interior product. Every
coordinate of the limiting start is strictly ordered. -/
theorem tendsto_actualLifetimeBlock_initial_trace_compact_test_of_tendsto
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠ t in L, 0 < τ t)
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    (x : Fin nx → I) (y : Fin ny → I) (ξ : T → Fin nx → I) (η : T → Fin ny → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) L (𝓝 (y j)))
    (hStrict : StrictMono (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ scalarInteriorProduct I m) :
    let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
    Tendsto (fun t => ∫ z in weakChamber m, f z *
      diffusionBlockDensity s (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      L (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  let z₀ := Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk
  let K₀ := insert z₀ (tsupport f)
  let K := ⋃ i : Fin m, (fun z => z i) '' K₀
  have hzI : z₀ ∈ scalarInteriorProduct I m := by
    intro i
    rcases h : rnk i with j|j
    · simpa only [z₀,Function.comp_apply,h,Sum.elim_inl] using (x j).property
    · simpa only [z₀,Function.comp_apply,h,Sum.elim_inr] using (y j).property
  have hK₀I : K₀ ⊆ scalarInteriorProduct I m :=
    insert_subset_iff.mpr ⟨hzI,hfI⟩
  have hK : IsCompact K :=
    isCompact_iUnion (fun i => (hfC.isCompact.insert z₀).image (continuous_apply i))
  have hKI : K ⊆ I := by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
    exact hK₀I hw i
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
  let v := E.lower N
  let w := E.upper N
  have hvw : v < w := (E.lower_initial N).trans (E.upper_initial N)
  obtain ⟨M,hM⟩ := E.eventually_contains_compact (K := Icc v w) isCompact_Icc (E.inside N)
  let l := E.lower M
  let r := E.upper M
  have hlv : l < v := (hM M le_rfl ⟨le_rfl,hvw.le⟩).1
  have hwr : w < r := (hM M le_rfl ⟨hvw.le,le_rfl⟩).2
  have hK₀vw (z : Fin m → ℝ) (hz : z ∈ K₀) (i : Fin m) : z i ∈ Ioo v w :=
    hN N le_rfl (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩)
  have hz₀ (i : Fin m) : z₀ i ∈ Ioo v w := hK₀vw z₀ (mem_insert _ _) i
  have hx (i : Fin nx) : (x i).val ∈ Ioo v w := by
    simpa only [z₀,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using
      hz₀ (rnk.symm (.inl i))
  have hy (j : Fin ny) : (y j).val ∈ Ioo v w := by
    simpa only [z₀,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] using
      hz₀ (rnk.symm (.inr j))
  have hξK (i : Fin nx) : ∀ᶠ t in L, (ξ t i).val ∈ Icc v w :=
    ((continuous_subtype_val.continuousAt.tendsto.comp (hξ i)).eventually
      (Ioo_mem_nhds (hx i).1 (hx i).2)).mono (fun _ h => Ioo_subset_Icc_self h)
  have hηK (j : Fin ny) : ∀ᶠ t in L, (η t j).val ∈ Icc v w :=
    ((continuous_subtype_val.continuousAt.tendsto.comp (hη j)).eventually
      (Ioo_mem_nhds (hy j).1 (hy j).2)).mono (fun _ h => Ioo_subset_Icc_self h)
  let C := Set.univ.pi (fun _ : Fin m => Icc v w)
  let W := weakChamber m ∩ C
  have hWeak : MeasurableSet (weakChamber m) := by
    have h : IsClosed (weakChamber m) := by
      change IsClosed {z : Fin m → ℝ | ∀ i j, i ≤ j → z i ≤ z j}
      simp only [ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      apply isClosed_iInter
      intro _
      exact isClosed_le (continuous_apply i) (continuous_apply j)
    exact h.measurableSet
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hW : MeasurableSet W := hWeak.inter hC
  have hWz : W ∈ 𝓝 z₀ := by
    apply Filter.mem_of_superset
      (((isOpen_strictChamber m).inter (isOpen_scalarInteriorProduct isOpen_Ioo m)).mem_nhds
        ⟨hStrict,hz₀⟩)
    exact fun _ h => ⟨h.1.monotone,Set.mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (h.2 i)⟩
  obtain ⟨A,hA⟩ := hf.bounded_above_of_compact_support hfC
  have hAbs (z : Fin m → ℝ) : |f z| ≤ A := by simpa only [Real.norm_eq_abs] using hA z
  have h₀ : 0 ≤ A := (abs_nonneg _).trans (hAbs z₀)
  have hTrace := tendsto_actualLifetimeBlock_initial_trace_of_tendsto F G R hNull hc hk hτ hPos
    rnk hlv hvw.le hwr (E.inside M) x y ξ η hξ hη
    ((eventually_all.mpr hξK).and (eventually_all.mpr hηK))
    hStrict W hW hWz (fun _ h => h.2) (fun _ h => h.1) f hf h₀ hAbs
  apply hTrace.congr'
  apply Eventually.of_forall
  intro t
  dsimp only [W]
  rw [inter_comm,← Measure.restrict_restrict hC]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hzero : f z = 0 := by
    by_contra hne
    have hzin : z ∈ K₀ := mem_insert_of_mem _ (subset_tsupport f hne)
    exact hz (Set.mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hK₀vw z hzin i))
  rw [hzero,zero_mul]

/-- Joint strict initial trace for the actual unequal-size determinant
in equation (12), with the weak ordered terminal chamber. -/
theorem tendsto_actualLifetimeUnequalBlock_initial_trace_compact_test
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠ t in L, 0 < τ t)
    {n : ℕ} (x : Fin (n+1) → I) (y : Fin n → I)
    (ξ : T → Fin (n+1) → I) (η : T → Fin n → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) L (𝓝 (y j)))
    (hStrict : ∀ i, (x i.castSucc).val < (y i).val ∧ (y i).val < (x i.succ).val)
    (f : (Fin (2*n+1) → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ scalarInteriorProduct I (2*n+1)) :
    let rnk := unequalFlowRankEquiv n
    Tendsto (fun t => ∫ z in weakChamber (2*n+1), f z *
      BlockFormula.unequalDensity (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin (2*n+1) => (volume : Measure ℝ)))
      L (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  have h := tendsto_actualLifetimeBlock_initial_trace_compact_test_of_tendsto
    F G R hNull hc hk hτ hPos (unequalFlowRankEquiv n) x y ξ η hξ hη
    (strictMono_unequalFlowRankEquiv _ _ hStrict) f hf hfC hfI
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,
    unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight] using h

/-- Joint strict initial trace for the actual equal-size determinant
in equation (18), with the weak ordered terminal chamber. -/
theorem tendsto_actualLifetimeEqualBlock_initial_trace_compact_test
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hPos : ∀ᶠ t in L, 0 < τ t)
    {n : ℕ} (x y : Fin n → I) (ξ η : T → Fin n → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (hη : ∀ j, Tendsto (fun t => η t j) L (𝓝 (y j)))
    (hStrict₀ : ∀ i, (y i).val < (x i).val)
    (hStrict₁ : ∀ i j, i.val+1 = j.val → (x i).val < (y j).val)
    (f : (Fin (2*n) → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ scalarInteriorProduct I (2*n)) :
    let rnk := equalFlowRankEquiv n
    Tendsto (fun t => ∫ z in weakChamber (2*n), f z *
      BlockFormula.equalDensity (p (τ t)) (Fc (τ t)) (pd (τ t)) mhat
        (fun i => (ξ t i).val) (fun i => z (rnk.symm (.inl i)))
        (fun j => (η t j).val) (fun j => z (rnk.symm (.inr j))) ∂
          Measure.pi (fun _ : Fin (2*n) => (volume : Measure ℝ)))
      L (𝓝 (f (Sum.elim (fun i => (x i).val) (fun j => (y j).val) ∘ rnk))) := by
  have h := tendsto_actualLifetimeBlock_initial_trace_compact_test_of_tendsto
    F G R hNull hc hk hτ hPos (equalFlowRankEquiv n) x y ξ η hξ hη
    (strictMono_equalFlowRankEquiv _ _ hStrict₀ hStrict₁) f hf hfC hfI
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity,
    equalFlowRankEquiv_symm_val,equalFlowRankShift_upperRight] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
