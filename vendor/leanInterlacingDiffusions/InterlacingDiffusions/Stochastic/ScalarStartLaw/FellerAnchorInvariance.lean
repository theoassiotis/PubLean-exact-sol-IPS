module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
import Mathlib.Tactic

/-! Divergence of the Appendix 6 N tests is independent of the interior
anchor, including at finite or infinite physical endpoints. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

private theorem setLIntegral_ofReal_lt_top_of_continuousOn_compact
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} (hf : ContinuousOn f K) :
    (∫⁻ z in K, ENNReal.ofReal (f z)) < ⊤ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  have h : ∀ᵐ z ∂volume.restrict K, ENNReal.ofReal (f z) ≤ ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hM z hz))
  apply (lintegral_mono_ae h).trans_lt
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem setLIntegral_ofReal_lt_top_of_tail_comparison
    {U V K J : Set ℝ} (hU : U ⊆ V ∪ K) (hV : V ⊆ J) (hVm : MeasurableSet V)
    {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ z ∈ V, f z ≤ C*g z)
    (hJ : (∫⁻ z in J, ENNReal.ofReal (g z)) < ⊤)
    (hK : (∫⁻ z in K, ENNReal.ofReal (f z)) < ⊤) :
    (∫⁻ z in U, ENNReal.ofReal (f z)) < ⊤ := by
  have hTail : (∫⁻ z in V, ENNReal.ofReal (f z)) ≤
      ENNReal.ofReal C * ∫⁻ z in J, ENNReal.ofReal (g z) := by
    have h' : ∀ᵐ z ∂volume.restrict V, ENNReal.ofReal (f z) ≤ ENNReal.ofReal C * ENNReal.ofReal (g z) := by
      filter_upwards [ae_restrict_mem hVm] with z hz
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (h z hz)
    calc
      _ ≤ ∫⁻ z in V, ENNReal.ofReal C * ENNReal.ofReal (g z) := lintegral_mono_ae h'
      _ = ENNReal.ofReal C * ∫⁻ z in V, ENNReal.ofReal (g z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set hV) bot_le
  exact ((lintegral_mono_set hU).trans (lintegral_union_le _ _ _)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hTail.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ), hK⟩)

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

private theorem fellerLowerN_lt_top_of_anchor {c k p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hp : p ∈ I) (hq : q ∈ I)
    (hN : scalarFellerLowerN a b I c k p < ⊤) :
    scalarFellerLowerN a b I c k q < ⊤ := by
  let s := scalarScalePrimitive a b c k
  let m := scalarSpeedDensity a b c k
  have hmin : min p q ∈ I := by
    rcases le_total p q with h | h
    · simpa only [min_eq_left h] using hp
    · simpa only [min_eq_right h] using hq
  obtain ⟨l,u,hl,hu,hSeg⟩ := scalar_open_interval_margin R.isOpen hmin
  have hlI : l ∈ I := hSeg ⟨le_rfl,(hl.trans hu).le⟩
  have hlp : l < p := hl.trans_le (min_le_left _ _)
  have hlq : l < q := hl.trans_le (min_le_right _ _)
  let d := s p-s l
  let B := max (s q-s p) 0
  let C := 1+B/d
  have hd : 0 < d := sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk hlI hp hlp)
  have hB : 0 ≤ B := le_max_right _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (z : ℝ) := (s q-s z)*m z
  let g (z : ℝ) := (s p-s z)*m z
  have hU : I ∩ Iic q ⊆ (I ∩ Iic l) ∪ Icc l q := by
    intro z hz
    by_cases hz' : z ≤ l
    · exact Or.inl ⟨hz.1,hz'⟩
    · exact Or.inr ⟨(lt_of_not_ge hz').le,hz.2⟩
  have hV : I ∩ Iic l ⊆ I ∩ Iic p := fun _ hz => ⟨hz.1,hz.2.trans hlp.le⟩
  have hCompare (z : ℝ) (hz : z ∈ I ∩ Iic l) : f z ≤ C*g z := by
    have hdZ : d ≤ s p-s z := sub_le_sub_left
      ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn hz.1 hlI hz.2) _
    have hBZ : B ≤ (B/d)*(s p-s z) := by
      calc
        B = (B/d)*d := (div_mul_cancel₀ B hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hdZ (div_nonneg hB hd.le)
    have hBase : s q-s z ≤ C * (s p-s z) := by
      dsimp [C]
      rw [add_mul, one_mul]
      have h' : s q-s p ≤ B := le_max_left _ _
      linarith only [h',hBZ]
    exact (mul_le_mul_of_nonneg_right hBase (R.speedDensity_pos hk hz.1).le).trans_eq
      (mul_assoc _ _ _)
  have hs : ContinuousOn s I :=
    fun _ hz => (R.hasDerivAt_scalePrimitive hc hz k).continuousAt.continuousWithinAt
  have hf : ContinuousOn f I := (continuousOn_const.sub hs).mul (R.speedDensity_continuousOn hc hk)
  exact setLIntegral_ofReal_lt_top_of_tail_comparison hU hV
    (R.isOpen.measurableSet.inter measurableSet_Iic) hC hCompare hN
    (setLIntegral_ofReal_lt_top_of_continuousOn_compact isCompact_Icc (hf.mono (R.ordConnected.out hlI hq)))

private theorem fellerUpperN_lt_top_of_anchor {c k p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hp : p ∈ I) (hq : q ∈ I)
    (hN : scalarFellerUpperN a b I c k p < ⊤) :
    scalarFellerUpperN a b I c k q < ⊤ := by
  let s := scalarScalePrimitive a b c k
  let m := scalarSpeedDensity a b c k
  have hmax : max p q ∈ I := by
    rcases le_total p q with h | h
    · simpa only [max_eq_right h] using hq
    · simpa only [max_eq_left h] using hp
  obtain ⟨l,u,hl,hu,hSeg⟩ := scalar_open_interval_margin R.isOpen hmax
  have huI : u ∈ I := hSeg ⟨(hl.trans hu).le,le_rfl⟩
  have hpu : p < u := (le_max_left _ _).trans_lt hu
  have hqu : q < u := (le_max_right _ _).trans_lt hu
  let d := s u-s p
  let B := max (s p-s q) 0
  let C := 1+B/d
  have hd : 0 < d := sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk hp huI hpu)
  have hB : 0 ≤ B := le_max_right _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (z : ℝ) := m z*(s z-s q)
  let g (z : ℝ) := m z*(s z-s p)
  have hU : I ∩ Ici q ⊆ (I ∩ Ici u) ∪ Icc q u := by
    intro z hz
    by_cases hz' : u ≤ z
    · exact Or.inl ⟨hz.1,hz'⟩
    · exact Or.inr ⟨hz.2,(lt_of_not_ge hz').le⟩
  have hV : I ∩ Ici u ⊆ I ∩ Ici p := fun _ hz => ⟨hz.1,hpu.le.trans hz.2⟩
  have hCompare (z : ℝ) (hz : z ∈ I ∩ Ici u) : f z ≤ C*g z := by
    have hdZ : d ≤ s z-s p := sub_le_sub_right
      ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn huI hz.1 hz.2) _
    have hBZ : B ≤ (B/d)*(s z-s p) := by
      calc
        B = (B/d)*d := (div_mul_cancel₀ B hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hdZ (div_nonneg hB hd.le)
    have hBase : s z-s q ≤ C * (s z-s p) := by
      dsimp [C]
      rw [add_mul, one_mul]
      have h' : s p-s q ≤ B := le_max_left _ _
      linarith only [h',hBZ]
    exact (mul_le_mul_of_nonneg_left hBase (R.speedDensity_pos hk hz.1).le).trans_eq (by ring)
  have hs : ContinuousOn s I :=
    fun _ hz => (R.hasDerivAt_scalePrimitive hc hz k).continuousAt.continuousWithinAt
  have hf : ContinuousOn f I := (R.speedDensity_continuousOn hc hk).mul (hs.sub continuousOn_const)
  exact setLIntegral_ofReal_lt_top_of_tail_comparison hU hV
    (R.isOpen.measurableSet.inter measurableSet_Ici) hC hCompare hN
    (setLIntegral_ofReal_lt_top_of_continuousOn_compact isCompact_Icc (hf.mono (R.ordConnected.out hq huI)))

/-- The lower endpoint N test diverges at one interior anchor exactly when
it diverges at any other interior anchor. -/
theorem fellerLowerN_eq_top_iff_anchor {c k p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hp : p ∈ I) (hq : q ∈ I) :
    scalarFellerLowerN a b I c k p = ⊤ ↔ scalarFellerLowerN a b I c k q = ⊤ := by
  rw [← not_lt_top_iff, ← not_lt_top_iff]
  exact not_congr ⟨R.fellerLowerN_lt_top_of_anchor hc hk hp hq, R.fellerLowerN_lt_top_of_anchor hc hk hq hp⟩

/-- The corresponding upper endpoint anchor equivalence. -/
theorem fellerUpperN_eq_top_iff_anchor {c k p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hp : p ∈ I) (hq : q ∈ I) :
    scalarFellerUpperN a b I c k p = ⊤ ↔ scalarFellerUpperN a b I c k q = ⊤ := by
  rw [← not_lt_top_iff, ← not_lt_top_iff]
  exact not_congr ⟨R.fellerUpperN_lt_top_of_anchor hc hk hp hq, R.fellerUpperN_lt_top_of_anchor hc hk hq hp⟩

end InterlacingDiffusions.ScalarDiffusionRegularOn
