module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwining
public import InterlacingDiffusions.Analysis.EqualInitialProjectionAlgebra
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedBlockPositivity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact initial-Y exhaustion for the actual equal-size source fibre.
The left density and cumulative traces discharge the sole unbounded
coordinate interval. The nonnegative determinant gives global integrability. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Initial Y in the equal convention, with all physical coordinates
in the scalar interior. -/
def equalInitialFibre {n : ℕ} (I : Set ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | equalInterlaces x y ∧ ∀ i, y i ∈ I}

theorem measurableSet_equalInitialFibre {n : ℕ} {I : Set ℝ}
    (hI : MeasurableSet I) (x : Fin n → ℝ) : MeasurableSet (equalInitialFibre I x) := by
  change MeasurableSet
    ((fun y : Fin n → ℝ => (x,y)) ⁻¹' {z | equalInterlaces z.1 z.2} ∩ scalarInteriorProduct I n)
  exact ((isClosed_equalInterlacing n).measurableSet.preimage
    (measurable_const.prodMk measurable_id)).inter (measurableSet_scalarInteriorProduct hI n)

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

set_option maxHeartbeats 1600000 in
/-- The equal weighted determinant integrates to the actual upper
determinant and terminal speed product at strictly merged terminal
configurations. The source's equal-size lower atom is kept in F. -/
theorem integral_actual_weighted_equalDensity_of_compact_cutoffs {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ equalFlowRankEquiv (n+1)))
    (hTraceP : ∀ j, Tendsto (fun m => p t (E.lower m) (xp j)) atTop (𝓝 0))
    (hTraceF : ∀ j, Tendsto (fun m => F.absorbedRealCDF t (E.lower m) (yp j)) atTop (𝓝 1)) :
    let d := fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, d y) =
        (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  intro d
  let J := equalInitialFibre I x
  let μ : Measure (Fin (n+1) → ℝ) := volume.restrict J
  let l (m : ℕ) : Fin (n+1) → ℝ :=
    Fin.cons (min (E.lower m) (x 0)) (fun i => x i.castSucc)
  let K (m : ℕ) : Set (Fin (n+1) → ℝ) := Icc (l m) x
  have hLeft (m : ℕ) : E.lower m ∈ I :=
    E.inside m (left_mem_Icc.mpr ((E.lower_initial m).trans (E.upper_initial m)).le)
  have hLI (m : ℕ) (i : Fin (n+1)) : l m i ∈ I := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change min (E.lower m) (x 0) ∈ I
      rcases le_total (E.lower m) (x 0) with h | h
      · rw [min_eq_left h]; exact hLeft m
      · rw [min_eq_right h]; exact hx 0
    · exact hx _
  have hOrderK (m : ℕ) (i : Fin (n+1)) : l m i ≤ x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact min_le_right _ _
    · exact hOrder j.castSucc_lt_succ.le
  have hSub (m : ℕ) : K m ⊆ J := by
    intro y hy
    change l m ≤ y ∧ y ≤ x at hy
    refine ⟨⟨hy.2,fun i j hij => ?_⟩,fun i => R.ordConnected.out (hLI m i) (hx i)
      ⟨hy.1 i,hy.2 i⟩⟩
    revert hij
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro hij
      have hi : i = j.castSucc := Fin.ext (by simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff] using hij)
      rw [hi]
      exact hy.1 j.succ
  have hRestr (m : ℕ) : μ.restrict (K m) = volume.restrict (K m) :=
    Measure.restrict_restrict_of_subset (hSub m)
  have hCover : AECover μ atTop K := by
    refine ⟨(ae_restrict_mem (measurableSet_equalInitialFibre R.isOpen.measurableSet x)).mono
      (fun y hy => ?_),fun m => measurableSet_Icc⟩
    obtain ⟨m,hm⟩ := E.covers (y 0) (hy.2 0)
    filter_upwards [eventually_ge_atTop m] with j hj
    change l j ≤ y ∧ y ≤ x
    refine ⟨?_,hy.1.1⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (min_le_left _ _).trans ((E.lower_antitone hj).trans hm.1.le)
    · exact hy.1.2 i.castSucc i.succ rfl
  let bI : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => if i.val < j.val then 1 else 0
  let hData (m : ℕ) := actual_diffusionProjectionLocalData_of_nonregular F G R hNull hc hk hv
    (Or.inr hLower) (Or.inl hUpper) ht xp yp (l m) x hxp hyp (hOrderK m)
    (fun i => R.ordConnected.out (hLI m i) (hx i))
  have hPos : ∀ᵐ y ∂μ, 0 ≤ d y := by
    filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre R.isOpen.measurableSet x)] with y hy
    have hd := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv
      (Or.inr hLower) (Or.inl hUpper) (equalFlowRankEquiv (n+1)) ht x xp y yp hx hxp hy.2 hyp
      (monotone_equalFlowRankEquiv hy.1) hTerminal
    have hd' : 0 ≤ BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
      simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity, equalFlowRankEquiv_symm_val,
        equalFlowRankShift_upperRight] using hd
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk _).le)) hd'
  have hFin (m : ℕ) : IntegrableOn d (K m) μ := by
    rw [IntegrableOn,hRestr m]
    simpa only [IntegrableOn, d, K, bI, BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      integrableOn_weighted_diffusionBlockDensity_rectangle bI (p t) (F.absorbedRealCDF t) (phat t)
        mhat x xp yp (l m) x (hData m).integrable_lowerRows
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := BlockFormula.A (p t) x xp
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => F.absorbedRealCDF t (x i) (yp j))
  let w (j : Fin (n+1)) := mhat (yp j)
  let Bm : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => w j * (U i j - bI i j)
  let Ccut (m : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => p t (l m i) (xp j) - p t (x i) (xp j)
  let Dcut (m : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => w j * (F.absorbedRealCDF t (l m i) (yp j) - F.absorbedRealCDF t (x i) (yp j))
  have hEventually : ∀ᶠ m in atTop, l m 0 = E.lower m := by
    obtain ⟨m,hm⟩ := E.covers (x 0) (hx 0)
    filter_upwards [eventually_ge_atTop m] with j hj
    change min (E.lower j) (x 0) = E.lower j
    exact min_eq_left ((E.lower_antitone hj).trans hm.1.le)
  have hC (i j : Fin (n+1)) : Tendsto (fun m => Ccut m i j) atTop (𝓝 (equalInitialProjectionC A i j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := hTraceP j
      have ht' : Tendsto (fun m => p t (l m 0) (xp j)) atTop (𝓝 0) :=
        h.congr' (hEventually.mono fun _ hm => congrArg (fun u => p t u (xp j)) hm.symm)
      simpa only [Ccut, equalInitialProjectionC, Matrix.of_apply, Fin.cons_zero,
        A, BlockFormula.A, zero_sub] using
        ht'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => p t (x 0) (xp j)) atTop (𝓝 (p t (x 0) (xp j))))
    · exact tendsto_const_nhds
  have hD (i j : Fin (n+1)) : Tendsto (fun m => Dcut m i j) atTop
      (𝓝 (equalInitialProjectionD U w i j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := hTraceF j
      have ht' : Tendsto (fun m => F.absorbedRealCDF t (l m 0) (yp j)) atTop (𝓝 1) :=
        h.congr' (hEventually.mono fun _ hm => congrArg (fun u => F.absorbedRealCDF t u (yp j)) hm.symm)
      simpa only [Dcut, equalInitialProjectionD, Matrix.of_apply, Fin.cons_zero, U] using
        (ht'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => F.absorbedRealCDF t (x 0) (yp j))
          atTop (𝓝 (F.absorbedRealCDF t (x 0) (yp j))))).const_mul (w j)
    · exact tendsto_const_nhds
  have hMat : Tendsto (fun m => Matrix.fromBlocks A Bm (Ccut m) (Dcut m)) atTop
      (𝓝 (Matrix.fromBlocks A Bm (equalInitialProjectionC A) (equalInitialProjectionD U w))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i <;> cases j
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hC _ _
    · exact hD _ _
  have hIntCut : Tendsto (fun m => ∫ y in K m, d y ∂μ) atTop
      (𝓝 ((Matrix.fromBlocks A Bm (equalInitialProjectionC A) (equalInitialProjectionD U w)).det)) := by
    apply ((continuous_id.matrix_det).continuousAt.tendsto.comp hMat).congr'
    apply Eventually.of_forall
    intro m
    change (Matrix.fromBlocks A Bm (Ccut m) (Dcut m)).det = ∫ y in K m, d y ∂μ
    rw [hRestr m]
    simpa only [d, K, A, Bm, U, Ccut, Dcut, w, bI, Matrix.of_apply,
      BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      (integral_weighted_diffusionBlockDensity_rectangle_of_local bI (p t) (F.absorbedRealCDF t)
        (phat t) mhat x xp yp (l m) x (hData m)).symm
  have hInt := hCover.integrable_of_integral_tendsto_of_nonneg_ae _ hFin hPos hIntCut
  refine ⟨hInt, (hCover.integral_eq_of_tendsto _ hInt hIntCut).trans ?_⟩
  exact det_diffusionBlock_equal_initial_rows A U w

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
