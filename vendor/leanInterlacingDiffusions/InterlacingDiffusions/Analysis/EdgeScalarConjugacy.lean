module

public import InterlacingDiffusions.Analysis.CompactDirichletResolvent

/-! The scalar generator and compact resolvent conjugacies used in
equation (54) of *Interlacing Diffusions*, arXiv:1607.07182v3. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace InterlacingDiffusions

/-- The change of weight in §4 is the reciprocal of the primal scale
density, equivalently the reciprocal of the normalized dual speed density. -/
def edgeInverseScale (a b : ℝ → ℝ) (anchor scale : ℝ) (x : ℝ) : ℝ :=
  (scalarScaleDensity a b anchor scale x)⁻¹

theorem edgeInverseScale_pos (a b : ℝ → ℝ) (anchor : ℝ)
    {scale : ℝ} (hscale : 0 < scale) (x : ℝ) :
    0 < edgeInverseScale a b anchor scale x :=
  inv_pos.mpr (scalarScaleDensity_pos a b anchor hscale x)

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- Adding the derivative of the diffusion coefficient preserves (R). -/
theorem edgeShift : ScalarDiffusionRegularOn a (fun x => deriv a x + b x) I where
  isOpen := R.isOpen
  ordConnected := R.ordConnected
  diffusion := R.diffusion
  positive := R.positive
  drift := (R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl).add R.drift

theorem hasDerivAt_edgeInverseScale {anchor scale x : ℝ} (hanchor : anchor ∈ I)
    (hscale : 0 < scale) (hx : x ∈ I) :
    HasDerivAt (edgeInverseScale a b anchor scale)
      (b x / a x * edgeInverseScale a b anchor scale x) x := by
  have hs := (scalarScaleDensity_pos a b anchor hscale x).ne'
  unfold edgeInverseScale
  convert (R.hasDerivAt_scaleDensity hanchor hx scale).inv hs using 1
  field_simp

theorem edgeInverseScale_contDiffOn (hb : ContDiffOn ℝ 1 b I)
    {anchor scale : ℝ} (hanchor : anchor ∈ I) (hscale : 0 < scale) :
    ContDiffOn ℝ 2 (edgeInverseScale a b anchor scale) I := by
  let h := edgeInverseScale a b anchor scale
  have h₁ : ContDiffOn ℝ 1 h I := by
    exact (R.scaleDensity_contDiffOn hanchor scale).inv
      (fun x _ => (scalarScaleDensity_pos a b anchor hscale x).ne')
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨h₁.differentiableOn one_ne_zero, by simp, ?_⟩
  refine ((hb.div R.diffusion fun x hx => (R.positive x hx).ne').mul h₁).congr ?_
  intro x hx
  exact (R.hasDerivAt_edgeInverseScale hanchor hscale hx).deriv

/-- Multiplication by the inverse scale conjugates the dual differential
expression. The additive term is exactly the derivative of the primal
drift. In §4 this derivative is the constant belonging to the upper rank. -/
theorem edgeInverseScale_conjugates_generator
    (hb : ContDiffOn ℝ 1 b I) {anchor scale x : ℝ}
    (hanchor : anchor ∈ I) (hscale : 0 < scale) (hx : x ∈ I)
    {v : ℝ → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    let h := edgeInverseScale a b anchor scale
    scalarDiffusionGenerator a (fun z => deriv a z - b z) (h * v) x =
      h x * (scalarDiffusionGenerator a (fun z => deriv a z + b z) v x +
        deriv b x * v x) := by
  let h := edgeInverseScale a b anchor scale
  let q : ℝ → ℝ := fun z => b z / a z
  have hxI : I ∈ 𝓝 x := R.isOpen.mem_nhds hx
  have ha₁ := ((R.diffusion.contDiffAt hxI).differentiableAt one_ne_zero).hasDerivAt
  have hb₁ := ((hb.contDiffAt hxI).differentiableAt one_ne_zero).hasDerivAt
  have ha0 := (R.positive x hx).ne'
  have hq := hb₁.div ha₁ ha0
  have hh : HasDerivAt h (q x * h x) x := R.hasDerivAt_edgeInverseScale hanchor hscale hx
  have hd : deriv h =ᶠ[𝓝 x] q * h :=
    Filter.Eventually.mono hxI fun z hz => (R.hasDerivAt_edgeInverseScale hanchor hscale hz).deriv
  have hh₂ : HasDerivAt (deriv h)
      (((deriv b x * a x - b x * deriv a x) / a x ^ 2) * h x + q x * (q x * h x)) x :=
    ((hq.mul hh).congr_of_eventuallyEq hd)
  have hv₁ := (hv.differentiableAt (by norm_num)).hasDerivAt
  have hv₂ := ((hv.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hp' : deriv (h * v) x = q x * h x * v x + h x * deriv v x :=
    (hh.mul hv₁).deriv
  have he : deriv (h * v) =ᶠ[𝓝 x] deriv h * v + h * deriv v := by
    filter_upwards [((R.edgeInverseScale_contDiffOn hb hanchor hscale).contDiffAt hxI).eventually (n := 2)
      (by norm_num), hv.eventually (n := 2) (by norm_num)] with z hzH hzV
    exact (((hzH.differentiableAt (by norm_num)).hasDerivAt).mul
      ((hzV.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hp'' := ((((hh₂.mul hv₁).add (hh.mul hv₂)).congr_of_eventuallyEq he)).deriv
  change scalarDiffusionGenerator a (fun z => deriv a z - b z) (h * v) x = _
  simp only [scalarDiffusionGenerator, hp', hp'', hh.deriv]
  dsimp only [q]
  field_simp
  ring

/-- Positive-discount inverse-scale conjugacy for the genuinely constructed
compact Dirichlet resolvents. Killing uses the same two interior endpoints
for both operators. -/
theorem edgeInverseScale_compactDirichletResolvent
    (hb : ContDiffOn ℝ 1 b I) {anchor scale A l u C rate c : ℝ}
    (hanchor : anchor ∈ I) (hscale : 0 < scale)
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hRate : 0 < rate) (hShift : 0 < rate - c)
    (hconstant : ∀ z ∈ Icc l u, deriv b z = c)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    let h := edgeInverseScale a b anchor scale
    let hh := R.edgeInverseScale_contDiffOn hb hanchor hscale
    EqOn (R.dual.compactDirichletResolvent hAl hlu huC hseg hRate (h * f)
      (hh.continuousOn.mul hf))
      (h * R.edgeShift.compactDirichletResolvent hAl hlu huC hseg hShift f hf) (Icc l u) := by
  dsimp only
  let h := edgeInverseScale a b anchor scale
  have hh := R.edgeInverseScale_contDiffOn hb hanchor hscale
  let v := R.dual.compactDirichletResolvent hAl hlu huC hseg hRate (h * f) (hh.continuousOn.mul hf)
  let w := R.edgeShift.compactDirichletResolvent hAl hlu huC hseg hShift f hf
  obtain ⟨hv,hvEq,hvl,hvu⟩ := R.dual.compactDirichletResolvent_spec
    hAl hlu huC hseg hRate (h * f) (hh.continuousOn.mul hf)
  obtain ⟨hw,hwEq,hwl,hwu⟩ := R.edgeShift.compactDirichletResolvent_spec
    hAl hlu huC hseg hShift f hf
  have hJ : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  have hsmall : Icc l u ⊆ Ioo A C := fun z hz => ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩
  change EqOn v (h * w) (Icc l u)
  refine R.dual.compact_dirichlet_poisson_unique hAl hlu huC hseg hRate
    hv ((hh.mono hJ).mul hw) hvEq ?_ hvl hvu ?_ ?_
  · intro z hz
    have he := R.edgeInverseScale_conjugates_generator hb hanchor hscale
      (hJ (hsmall hz)) ((hw.contDiffAt (isOpen_Ioo.mem_nhds (hsmall hz))))
    change scalarDiffusionGenerator a (fun x => deriv a x - b x) (h * w) z =
      h z * (scalarDiffusionGenerator a (fun x => deriv a x + b x) w z + deriv b z * w z) at he
    rw [he,hconstant z hz]
    have hSource := hwEq z hz
    change (rate - c) * w z - scalarDiffusionGenerator a (fun x => deriv a x + b x) w z =
      f z at hSource
    change rate * (h z * w z) - _ = h z * f z
    rw [← hSource]
    ring
  · change h l * w l = 0
    have he : w l = 0 := hwl
    rw [he,mul_zero]
  · change h u * w u = 0
    have he : w u = 0 := hwu
    rw [he,mul_zero]

end ScalarDiffusionRegularOn

end InterlacingDiffusions
