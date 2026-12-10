module

public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Analysis.DiffusionDriftExtension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The drift in the scalar Lamperti chart admits a bounded globally
Lipschitz representative of its compact restriction when both source
drifts satisfy the Lipschitz part of (YW). -/

@[expose] public section
noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The drift normalization after the genuine unit-noise Lamperti change. -/
theorem lamperti_generator_eq {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) x =
      (b x - deriv a x / 2) * scalarLampertiSlope a x := by
  have hDiff := R.diffusion.contDiffAt (R.isOpen.mem_nhds hx)
  have ha : HasDerivAt a (deriv a x) x := (hDiff.differentiableAt (by norm_num)).hasDerivAt
  have h2 : 0 < 2 * a x := mul_pos (by norm_num) (R.positive x hx)
  let s := Real.sqrt (2 * a x)
  have hs : 0 < s := Real.sqrt_pos.mpr h2
  have hSqrt := ((ha.const_mul 2).sqrt h2.ne').inv hs.ne'
  have hSlope : HasDerivAt (scalarLampertiSlope a)
      (-(2 * deriv a x / (2 * s)) / s ^ 2) x := hSqrt
  have hNh : ∀ᶠ z in 𝓝 x, z ∈ I := R.isOpen.mem_nhds hx
  have hEq : deriv (scalarLampertiPrimitive a c) =ᶠ[𝓝 x] scalarLampertiSlope a :=
    hNh.mono fun z hz => (R.hasDerivAt_lampertiPrimitive hc hz).deriv
  rw [scalarDiffusionGenerator, hEq.deriv_eq, hSlope.deriv,
    (R.hasDerivAt_lampertiPrimitive hc hx).deriv]
  change a x * (-(2 * deriv a x / (2 * s)) / s ^ 2) + b x * s⁻¹ = (b x - deriv a x / 2) * s⁻¹
  have haEq : a x = s ^ 2 / 2 := by
    change a x = (Real.sqrt (2 * a x)) ^ 2 / 2
    rw [Real.sq_sqrt h2.le]
    ring
  rw [haEq]
  field_simp
  ring

private theorem sourceLampertiDrift_lipschitz_on_compact {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {l u : ℝ} (hJ : Icc l u ⊆ I) :
    ∃ K, LipschitzOnWith K (fun z => (b z - deriv a z / 2) * scalarLampertiSlope a z) (Icc l u) := by
  let H (z : ℝ) := b z - deriv a z / 2
  let w := scalarLampertiSlope a
  have hH : LipschitzOnWith (Cb + Cd) H I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hb' := (hb.sub hd).dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq] at hb' ⊢
    have hDiff : H x - H y = ((b x - (deriv a x - b x)) - (b y - (deriv a y - b y))) / 2 := by
      dsimp [H]
      ring
    rw [hDiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hHalf : ∀ r : ℝ, |r| / 2 ≤ |r| := fun r => by linarith only [abs_nonneg r]
    exact (hHalf _).trans hb'
  obtain ⟨Kw, hKw⟩ := (R.lampertiSlope_contDiffOn.mono hJ).exists_lipschitzOnWith
    (by norm_num) (convex_Icc l u) isCompact_Icc
  obtain ⟨Bh, hBh⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH.continuousOn.mono hJ)
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hKw.continuousOn
  refine ⟨Bh.toNNReal * Kw + (Cb + Cd) * Bw.toNNReal, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have h1 := hKw.dist_le_mul x hx y hy
  have h2 := hH.dist_le_mul x (hJ hx) y (hJ hy)
  rw [Real.dist_eq, Real.dist_eq] at h1 h2 ⊢
  change |H x * w x - H y * w y| ≤ _
  have hDecomp : H x * w x - H y * w y = H x * (w x - w y) + (H x - H y) * w y := by ring
  have hb1 : |H x| ≤ (Bh.toNNReal : ℝ) :=
    (Real.norm_eq_abs _ ▸ hBh x hx).trans (Real.le_coe_toNNReal Bh)
  have hb2 : |w y| ≤ (Bw.toNNReal : ℝ) :=
    (Real.norm_eq_abs _ ▸ hBw y hy).trans (Real.le_coe_toNNReal Bw)
  rw [hDecomp]
  calc
    _ ≤ |H x| * |w x - w y| + |H x - H y| * |w y| := by
      simpa only [abs_mul] using abs_add_le (H x * (w x - w y)) ((H x - H y) * w y)
    _ ≤ (Bh.toNNReal : ℝ) * ((Kw : ℝ) * |x - y|) + ((↑(Cb + Cd) : ℝ) * |x - y|) * (Bw.toNNReal : ℝ) :=
      add_le_add (mul_le_mul hb1 h1 (abs_nonneg _) (NNReal.coe_nonneg _))
        (mul_le_mul h2 hb2 (abs_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

/-- Both source (YW) drift bounds give an actual bounded global Lipschitz
coefficient in each compact Lamperti chart, with the same physical drift
at every chart point. -/
theorem exists_bounded_lipschitz_lamperti_drift {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hJ : Icc l u ⊆ I) :
    ∃ (β : ℝ → ℝ) (L M : ℝ≥0), LipschitzWith L β ∧ (∀ s, |β s| ≤ (M : ℝ)) ∧
      ∀ z ∈ Icc l u,
        β (scalarLampertiPrimitive a c z) = scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z := by
  let φ := scalarLampertiPrimitive a c
  let J := Icc l u
  let w := scalarLampertiSlope a
  have hWPos (x : ℝ) (hx : x ∈ I) : 0 < w x :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive x hx)))
  have hCont : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hMono : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex hCont
    intro x hx
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hx)).deriv]
    exact hWPos _ (interior_subset hx)
  have hMonoJ : StrictMonoOn φ J := hMono.mono hJ
  have hImage : φ '' J = Icc (φ l) (φ u) :=
    ContinuousOn.image_Icc_of_monotoneOn hlu (hCont.mono hJ) hMonoJ.monotoneOn
  obtain ⟨z, hz, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu)
    (R.lampertiSlope_contDiffOn.continuousOn.mono hJ)
  let m : ℝ≥0 := ⟨w z, (hWPos _ (hJ hz)).le⟩
  have hm : 0 < (m : ℝ) := hWPos _ (hJ hz)
  have hDiff (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) (hxy : x ≤ y) :
      (m : ℝ) * (y - x) ≤ φ y - φ x := by
    rcases hxy.eq_or_lt with h | h
    · subst y
      simp
    have hSub : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
    obtain ⟨r, hr, hDer⟩ := exists_hasDerivAt_eq_slope φ w h (hCont.mono (hSub.trans hJ))
      (fun r hr => R.hasDerivAt_lampertiPrimitive hc (hJ (hSub (Ioo_subset_Icc_self hr))))
    have hLower : (m : ℝ) ≤ w r := (isMinOn_iff.mp hMin) _ (hSub (Ioo_subset_Icc_self hr))
    exact (mul_le_mul_of_nonneg_right hLower (sub_nonneg.mpr h.le)).trans_eq
      ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hDer)
  have hDist (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
      (m : ℝ) * dist x y ≤ dist (φ x) (φ y) := by
    rcases le_total x y with hxy | hyx
    · rw [dist_comm x y, dist_comm (φ x) (φ y), Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (hMonoJ.monotoneOn hx hy hxy))]
      exact hDiff x hx y hy hxy
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr (hMonoJ.monotoneOn hy hx hyx))]
      exact hDiff y hy x hx hyx
  let inv := Function.invFunOn φ J
  have hInvMaps : MapsTo inv (φ '' J) J := fun _ hx => Function.invFunOn_mem hx
  have hInvLip : LipschitzOnWith m⁻¹ inv (φ '' J) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hCmp := hDist _ (hInvMaps hx) _ (hInvMaps hy)
    rw [show φ (inv x) = x from Function.invFunOn_eq hx,
      show φ (inv y) = y from Function.invFunOn_eq hy] at hCmp
    rw [NNReal.coe_inv, ← div_eq_inv_mul]
    exact (le_div_iff₀ hm).2 (by simpa only [mul_comm] using hCmp)
  obtain ⟨K, hK⟩ := sourceLampertiDrift_lipschitz_on_compact R hb hd hJ
  let g (s : ℝ) := (b (inv s) - deriv a (inv s) / 2) * w (inv s)
  have hgLip : LipschitzOnWith (K * m⁻¹) g (Icc (φ l) (φ u)) := by
    rw [← hImage]
    exact hK.comp hInvLip hInvMaps
  have hlu' : φ l ≤ φ u := hMonoJ.monotoneOn ⟨le_rfl, hlu⟩ ⟨hlu, le_rfl⟩ hlu
  obtain ⟨M, hLip, hEq, hBound⟩ := Analysis.bounded_lipschitz_drift_extension_Icc g (φ l) (φ u) hlu' _ hgLip
  refine ⟨Analysis.retractCoefficient g (φ l) (φ u) hlu', K * m⁻¹, M, hLip,
    fun s => by simpa only [Real.norm_eq_abs] using hBound s, ?_⟩
  intro x hx
  have hx' : φ x ∈ Icc (φ l) (φ u) := by rw [← hImage]; exact ⟨x, hx, rfl⟩
  rw [hEq _ hx', R.lamperti_generator_eq hc (hJ hx)]
  dsimp only [g]
  have hInv : inv (φ x) = x := hMonoJ.injOn.leftInvOn_invFunOn hx
  rw [hInv]

end InterlacingDiffusions.ScalarDiffusionRegularOn
