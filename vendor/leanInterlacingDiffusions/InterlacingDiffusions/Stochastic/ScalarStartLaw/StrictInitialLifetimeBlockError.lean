module

public import InterlacingDiffusions.Kernel.StrictBlockInitialError
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensitySmallTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeAbsorbedBlockBEstimates
import Mathlib.Tactic

/-! The non-identity-permutation contribution of the exact two-level
block density is uniformly (O(t)) on compact interior terminal sets
uniformly for starts with a fixed lower gap bound. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k
local notation "Fc" => F.absorbedRealCDF
local notation "κ" => (1/(a c*k))
local notation "hkdual" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "pd" => actualLifetimeRegularDensity G R.dual hNull hc hkdual

/-- Uniform strict initial off-diagonal error on fixed compact
interior windows and positive lower bounds on the start gaps. -/
theorem actualLifetimeBlock_compact_initial_error_of_gap
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l v w r : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r) (hJ : Icc l r ⊆ I)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (x : Fin nx → ℝ) (y : Fin ny → ℝ),
      (∀ i, x i ∈ Icc v w) → (∀ i, y i ∈ Icc v w) →
      (∀ i j : Fin m, i < j → 2*δ < Sum.elim x y (rnk j)-Sum.elim x y (rnk i)) →
      ∀ (xp : Fin nx → ℝ) (yp : Fin ny → ℝ),
      (∀ i, xp i ∈ Icc v w) → (∀ i, yp i ∈ Icc v w) → Monotone (Sum.elim xp yp ∘ rnk) →
      let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
      |diffusionBlockDensity s (p t) (Fc t) (pd t) mhat x xp y yp -
        (∏ i, p t (x i) (xp i))*(∏ j, pd t (y j) (yp j))| ≤ C*(t:ℝ) := by
  have hK : Icc v w ⊆ I := (Icc_subset_Icc hlv.le hwr.le).trans hJ
  obtain ⟨A,hA,AC,hAC,hPrime⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    F R hNull hc hk hlv hvw hwr hJ hδ
  obtain ⟨D,hD,DC,hDC,hDual⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    G R.dual hNull hc hkdual hlv hvw hwr hJ hδ
  obtain ⟨B₀,hB₀,BC,hBC,hUpper,hUpperS⟩ :=
    absorbedRealCDF_B_entry_bounds F R hc (k := k) hvw hK hδ
  let H := A+D+B₀
  let d := 2*(m-1)+1
  let S := AC d+DC d+BC d
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hS : 0 ≤ S := by dsimp [S]; exact add_nonneg (add_nonneg (hAC _) (hDC _)) (hBC _)
  have hAH : A ≤ H := by dsimp [H]; linarith
  have hDH : D ≤ H := by dsimp [H]; linarith
  have hBH : B₀ ≤ H := by dsimp [H]; linarith
  have hAS : AC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  have hDS : DC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  have hBS : BC d ≤ S := by dsimp [S]; linarith only [hAC d,hDC d,hBC d]
  refine ⟨m.factorial * (H^(m-1)*S),by positivity,?_⟩
  intro t ht ht₁ x y hx hy hGap xp yp hxp hyp hMon
  let δ₀ : ℝ := t
  have hT : 0 < δ₀ := NNReal.coe_pos.mpr ht
  have hT₁ : δ₀ ≤ 1 := by exact_mod_cast ht₁
  let L := H/δ₀^2
  let N := S*δ₀^d
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hBL : B₀ ≤ L := by
    apply (le_div_iff₀ (pow_pos hT 2)).mpr
    exact (mul_le_of_le_one_right hB₀ (pow_le_one₀ hT.le hT₁)).trans hBH
  have hAEntry (i j : Fin nx) : |p t (x i) (xp j)| ≤ L := by
    have h := (hPrime t ht ht₁ ⟨x i,hK (hx i)⟩ ⟨xp j,hK (hxp j)⟩ (hx i) (hxp j)).1
    exact h.trans (div_le_div_of_nonneg_right hAH (by positivity))
  have hBEntry (i : Fin nx) (j : Fin ny) (e : ℝ) (he : e=0 ∨ e=1) :
      |mhat (yp j)*(Fc t (x i) (yp j)-e)| ≤ L :=
    (hUpper t ⟨x i,hK (hx i)⟩ (hx i) (yp j) (hyp j) e he).trans hBL
  have hCEntry (i : Fin ny) (j : Fin nx) :
      |BlockFormula.C (p t) mhat y xp i j| ≤ L := by
    have h := (hPrime t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨xp j,hK (hxp j)⟩ (hy i) (hxp j)).2.1
    have h' : |BlockFormula.C (p t) mhat y xp i j| ≤ A/(t:ℝ)^2 := by
      simpa only [BlockFormula.C,scalarBlockCEntry,Real.toNNReal_coe] using h
    exact h'.trans (div_le_div_of_nonneg_right hAH (by positivity))
  have hDEntry (i j : Fin ny) : |pd t (y i) (yp j)| ≤ L := by
    have h := (hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨yp j,hK (hyp j)⟩ (hy i) (hyp j)).1
    exact h.trans (div_le_div_of_nonneg_right hDH (by positivity))
  have hAsep (i j : Fin nx) (hsep : δ ≤ |xp j-x i|) : |p t (x i) (xp j)| ≤ N := by
    have h := ((hPrime t ht ht₁ ⟨x i,hK (hx i)⟩ ⟨xp j,hK (hxp j)⟩
      (hx i) (hxp j)).2.2 hsep d).1
    exact h.trans (mul_le_mul_of_nonneg_right hAS (by positivity))
  have hBsep (i : Fin nx) (j : Fin ny) (hsep : δ ≤ |yp j-x i|) :
      |mhat (yp j)*(Fc t (x i) (yp j)-(if x i ≤ yp j then 1 else 0))| ≤ N :=
    (hUpperS t ⟨x i,hK (hx i)⟩ (hx i) (yp j) (hyp j) hsep d).trans
      (mul_le_mul_of_nonneg_right hBS (by positivity))
  have hCsep (i : Fin ny) (j : Fin nx) (hsep : δ ≤ |xp j-y i|) :
      |BlockFormula.C (p t) mhat y xp i j| ≤ N := by
    have h := ((hPrime t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨xp j,hK (hxp j)⟩
      (hy i) (hxp j)).2.2 hsep d).2
    have h' : |BlockFormula.C (p t) mhat y xp i j| ≤ AC d*(t:ℝ)^d := by
      simpa only [BlockFormula.C,scalarBlockCEntry,Real.toNNReal_coe] using h
    exact h'.trans (mul_le_mul_of_nonneg_right hAS (by positivity))
  have hDsep (i j : Fin ny) (hsep : δ ≤ |yp j-y i|) : |pd t (y i) (yp j)| ≤ N := by
    have h := ((hDual t ht ht₁ ⟨y i,hK (hy i)⟩ ⟨yp j,hK (hyp j)⟩
      (hy i) (hyp j)).2.2 hsep d).1
    exact h.trans (mul_le_mul_of_nonneg_right hDS (by positivity))
  have hEstimate := abs_diffusionBlockDensity_sub_diagonal_le_of_rank rnk
    (p t) (Fc t) (pd t) mhat x xp y yp hδ.le hL hN hMon hGap
    hAEntry hBEntry hCEntry hDEntry hAsep hBsep hCsep hDsep
  refine hEstimate.trans_eq ?_
  dsimp [L,N,d]
  rw [div_pow,← pow_mul,pow_add,pow_one]
  field_simp [hT.ne']
  ring

/-- Strict initial off-diagonal error for the literal actual killed L
and Siegmund-dual scalar densities and the full L CDF. The same source
rank formulation serves both block-size conventions. -/
theorem actualLifetimeBlock_compact_initial_error
    {nx ny m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin ny)
    {l v w r : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r) (hJ : Icc l r ⊆ I)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hx : ∀ i, x i ∈ Icc v w) (hy : ∀ i, y i ∈ Icc v w)
    (hStrict : StrictMono (Sum.elim x y ∘ rnk)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (xp : Fin nx → ℝ) (yp : Fin ny → ℝ),
      (∀ i, xp i ∈ Icc v w) → (∀ i, yp i ∈ Icc v w) → Monotone (Sum.elim xp yp ∘ rnk) →
      let s := fun i j => flowRankShift (fun z => (rnk.symm z).val) (.inl i) (.inr j)
      |diffusionBlockDensity s (p t) (Fc t) (pd t) mhat x xp y yp -
        (∏ i, p t (x i) (xp i))*(∏ j, pd t (y j) (yp j))| ≤ C*(t:ℝ) := by
  obtain ⟨δ,hδ,hGap⟩ := strictMono_exists_small_separation _ hStrict
  obtain ⟨C,hC,hBound⟩ := actualLifetimeBlock_compact_initial_error_of_gap
    F G R hNull hc hk rnk hlv hvw hwr hJ hδ
  exact ⟨C,hC,fun t ht ht₁ => hBound t ht ht₁ x y hx hy hGap⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
