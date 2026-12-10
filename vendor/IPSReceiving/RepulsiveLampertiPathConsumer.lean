import RepulsiveLampertiDriftConsumer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Same-driver uniqueness for the exact additive Lamperti increments of
(25), with continuity from a weakly ordered initial row. -/

open Set Filter MeasureTheory InterlacingDiffusions
open scoped Topology Interval

noncomputable section
namespace ExactSolIPS

private theorem lampertiRepulsiveDrift_continuousOn {N : ℕ} {I U : Set ℝ}
    {C : Coefficients} {c : ℝ} (R : ScalarDiffusionRegularOn C.a C.b I) (hc : c ∈ I)
    {X : ℝ → Fin N → ℝ} (hX : ContinuousOn X U) (hInside : ∀ t ∈ U, ∀ i, X t i ∈ I)
    (hOrder : ∀ t ∈ U, StrictMono (X t)) (i : Fin N) :
    ContinuousOn (fun t => lampertiRepulsiveDrift C c i (X t)) U := by
  let φ := scalarLampertiPrimitive C.a c
  have hCoord (j : Fin N) : ContinuousOn (fun t => X t j) U :=
    (continuous_apply j).comp_continuousOn hX
  have hA : ContinuousOn C.a I := R.diffusion.continuousOn
  have hB : ContinuousOn C.b I := R.drift
  have hφ := R.lampertiPrimitive_contDiffOn hc
  have h1 : ContinuousOn (deriv φ) I := hφ.continuousOn_deriv_of_isOpen R.isOpen (by norm_num)
  have h2 : ContinuousOn (deriv (deriv φ)) I :=
    (hφ.deriv_of_isOpen R.isOpen (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hD : ContinuousOn (fun t => ∑ j ∈ Finset.univ.erase i, 1/(X t i-X t j)) U := by
    apply continuousOn_finsetSum
    intro j hj
    exact continuousOn_const.div ((hCoord i).sub (hCoord j)) fun t ht =>
      sub_ne_zero.mpr ((hOrder t ht).injective.ne (Finset.ne_of_mem_erase hj).symm)
  have hAi := hA.comp (hCoord i) (fun t ht => hInside t ht i)
  have hBi := hB.comp (hCoord i) (fun t ht => hInside t ht i)
  have h1i := h1.comp (hCoord i) (fun t ht => hInside t ht i)
  have h2i := h2.comp (hCoord i) (fun t ht => hInside t ht i)
  exact (hAi.mul h2i).add (h1i.mul (hBi.add ((continuousOn_const.mul hAi).mul hD)))

/-- Two continuous paths with identical additive drivers and the drift
from (25) agree over a common compact time horizon. Only positive-time
increment identities are needed, so the initial row may have ties. -/
theorem eqOn_of_common_lampertiRepulsiveIncrements {N : ℕ} {I : Set ℝ}
    {C : Coefficients} {c T : ℝ} (R : ScalarDiffusionRegularOn C.a C.b I) (hc : c ∈ I)
    (hT : 0 < T) {X Y W : ℝ → Fin N → ℝ}
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hInit : X 0 = Y 0)
    (hXInside : ∀ t ∈ Icc 0 T, ∀ i, X t i ∈ I) (hYInside : ∀ t ∈ Icc 0 T, ∀ i, Y t i ∈ I)
    (hXOrder : ∀ t ∈ Ioo 0 T, StrictMono (X t)) (hYOrder : ∀ t ∈ Ioo 0 T, StrictMono (Y t))
    (hXEq : ∀ s t, 0 < s → s ≤ t → t < T → ∀ i,
      scalarLampertiPrimitive C.a c (X t i)-scalarLampertiPrimitive C.a c (X s i) =
        W t i-W s i+∫ r in s..t, lampertiRepulsiveDrift C c i (X r))
    (hYEq : ∀ s t, 0 < s → s ≤ t → t < T → ∀ i,
      scalarLampertiPrimitive C.a c (Y t i)-scalarLampertiPrimitive C.a c (Y s i) =
        W t i-W s i+∫ r in s..t, lampertiRepulsiveDrift C c i (Y r)) :
    EqOn X Y (Icc 0 T) := by
  by_cases hN : N = 0
  · subst N
    intro t _
    funext i
    exact Fin.elim0 i
  let φ := scalarLampertiPrimitive C.a c
  let S := (⋃ i : Fin N, (fun t => X t i) '' Icc 0 T) ∪ (⋃ i : Fin N, (fun t => Y t i) '' Icc 0 T)
  have hS : IsCompact S := by
    apply IsCompact.union
    · exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ((continuous_apply i).comp_continuousOn hX)
    · exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ((continuous_apply i).comp_continuousOn hY)
  have hXMem (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) : X t i ∈ S :=
    Or.inl (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)
  have hYMem (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) : Y t i ∈ S :=
    Or.inr (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)
  have hSI : S ⊆ I := by
    rintro z (hz | hz)
    · obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hz
      exact hXInside t ht i
    · obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hz
      exact hYInside t ht i
  obtain ⟨i₀⟩ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
  have hSE : S.Nonempty := ⟨X 0 i₀,hXMem 0 ⟨le_rfl,hT.le⟩ i₀⟩
  obtain ⟨l,hl⟩ := hS.exists_isLeast hSE
  obtain ⟨u,hu⟩ := hS.exists_isGreatest hSE
  have hChart : Icc l u ⊆ I := fun _ hz => R.ordConnected.out (hSI hl.1) (hSI hu.1) hz
  have hXJ (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) : X t i ∈ Icc l u :=
    ⟨hl.2 (hXMem t ht i),hu.2 (hXMem t ht i)⟩
  have hYJ (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) : Y t i ∈ Icc l u :=
    ⟨hl.2 (hYMem t ht i),hu.2 (hYMem t ht i)⟩
  obtain ⟨K,_,hK⟩ := exists_lampertiRepulsiveCorrection_energy_bound (N := N) R hc (hl.2 hu.1) hChart
  let Xφ (t : ℝ) (i : Fin N) := φ (X t i)
  let Yφ (t : ℝ) (i : Fin N) := φ (Y t i)
  let β (t : ℝ) (i : Fin N) := lampertiRepulsiveCorrection C c i (X t)-lampertiRepulsiveCorrection C c i (Y t)
  have hφ := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hXm (i : Fin N) : ContinuousOn (fun t => Xφ t i) (Icc 0 T) :=
    hφ.comp ((continuous_apply i).comp_continuousOn hX) (fun t ht => hXInside t ht i)
  have hYm (i : Fin N) : ContinuousOn (fun t => Yφ t i) (Icc 0 T) :=
    hφ.comp ((continuous_apply i).comp_continuousOn hY) (fun t ht => hYInside t ht i)
  have hMono := R.lampertiPrimitive_strictMonoOn hc
  have hStrict (t : ℝ) (ht : t ∈ Ioo 0 T) : StrictMono (Xφ t) ∧ StrictMono (Yφ t) := by
    constructor
    · intro i j hij
      exact hMono (hXInside t (Ioo_subset_Icc_self ht) i) (hXInside t (Ioo_subset_Icc_self ht) j) (hXOrder t ht hij)
    · intro i j hij
      exact hMono (hYInside t (Ioo_subset_Icc_self ht) i) (hYInside t (Ioo_subset_Icc_self ht) j) (hYOrder t ht hij)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 T) (i : Fin N) :
      HasDerivAt (fun r => Xφ r i-Yφ r i)
        (β t i+(reciprocalGapDrift (Xφ t) i-reciprocalGapDrift (Yφ t) i)) t := by
    let s := t/2
    have hs : 0 < s := half_pos ht.1
    have hst : s < t := half_lt_self ht.1
    have hI : uIcc s t ⊆ Ioo 0 T := by
      rw [uIcc_of_le hst.le]
      exact fun _ hz => ⟨hs.trans_le hz.1,hz.2.trans_lt ht.2⟩
    let dX (r : ℝ) := lampertiRepulsiveDrift C c i (X r)
    let dY (r : ℝ) := lampertiRepulsiveDrift C c i (Y r)
    have hCX : ContinuousOn dX (Ioo 0 T) := lampertiRepulsiveDrift_continuousOn R hc
      (hX.mono Ioo_subset_Icc_self) (fun r hr => hXInside r (Ioo_subset_Icc_self hr)) hXOrder i
    have hCY : ContinuousOn dY (Ioo 0 T) := lampertiRepulsiveDrift_continuousOn R hc
      (hY.mono Ioo_subset_Icc_self) (fun r hr => hYInside r (Ioo_subset_Icc_self hr)) hYOrder i
    have htN := isOpen_Ioo.mem_nhds ht
    have hFX := intervalIntegral.integral_hasDerivAt_right (hCX.mono hI).intervalIntegrable
      (hCX.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hCX.continuousAt htN)
    have hFY := intervalIntegral.integral_hasDerivAt_right (hCY.mono hI).intervalIntegrable
      (hCY.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hCY.continuousAt htN)
    have he : (fun r => Xφ s i-Yφ s i+(∫ v in s..r,dX v)-(∫ v in s..r,dY v)) =ᶠ[𝓝 t]
        (fun r => Xφ r i-Yφ r i) := by
      filter_upwards [Ioo_mem_nhds hst ht.2] with r hr
      have hEX := hXEq s r hs hr.1.le hr.2 i
      have hEY := hYEq s r hs hr.1.le hr.2 i
      change Xφ r i-Xφ s i = W r i-W s i+(∫ v in s..r,dX v) at hEX
      change Yφ r i-Yφ s i = W r i-W s i+(∫ v in s..r,dY v) at hEY
      linarith only [hEX,hEY]
    have hd : dX t-dY t = β t i+(reciprocalGapDrift (Xφ t) i-reciprocalGapDrift (Yφ t) i) := by
      dsimp [dX,dY,β]
      rw [lampertiRepulsiveDrift_eq_gap_add_correction R hc hChart (hXOrder t ht) (hXJ t (Ioo_subset_Icc_self ht)),
          lampertiRepulsiveDrift_eq_gap_add_correction R hc hChart (hYOrder t ht) (hYJ t (Ioo_subset_Icc_self ht))]
      dsimp [Xφ,Yφ,φ]
      ring
    rw [← hd]
    exact ((hFX.const_add (Xφ s i-Yφ s i)).sub hFY).congr_of_eventuallyEq he.symm
  have hSame : EqOn Xφ Yφ (Icc 0 T) := eq_of_reciprocalGapDrift_difference hT hXm hYm
    (by dsimp [Xφ,Yφ]; rw [hInit]) hStrict hDeriv
    (fun t ht => hK (X t) (Y t) (hXJ t (Ioo_subset_Icc_self ht)) (hYJ t (Ioo_subset_Icc_self ht)))
  intro t ht
  funext i
  exact hMono.injOn (hXInside t ht i) (hYInside t ht i) (congrFun (hSame ht) i)

#print axioms eqOn_of_common_lampertiRepulsiveIncrements

end ExactSolIPS
