module

public import ExactSolIPS.Kernels
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

open Set Filter
open scoped NNReal ENNReal Topology

namespace ExactSolIPS

noncomputable section

private theorem realPowerSeries_complexBall {f : ℝ → ℝ} {x : ℝ} {r : ℝ≥0}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesOnBall f p x r) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (x : ℂ) r) ∧
      ∀ y ∈ Metric.ball x r, g (y : ℂ) = (f y : ℂ) := by
  let P : FormalMultilinearSeries ℂ ℂ ℂ := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n : ℂ)
  have hnorm (n : ℕ) : ‖P n‖ = ‖p n‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef (p := p)]
    exact (ContinuousMultilinearMap.norm_mkPiRing _).trans (Complex.norm_real _)
  have hRad : P.radius = p.radius := by
    simp only [FormalMultilinearSeries.radius, hnorm]
  have hPos : 0 < P.radius := hRad.symm ▸ hp.radius_pos
  let g (z : ℂ) := P.sum (z - (x : ℂ))
  refine ⟨g,?_,?_⟩
  · intro z hz
    have hz' : z - (x : ℂ) ∈ Metric.eball 0 P.radius := by
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← edist_eq_enorm_sub]
      have hd : edist z (x : ℂ) < (r : ℝ≥0∞) := by
        exact Metric.mem_eball.mp (by rwa [Metric.eball_coe] : z ∈ Metric.eball (x:ℂ) r)
      exact hd.trans_le (hp.r_le.trans_eq hRad.symm)
    exact (P.analyticOnNhd _ hz').comp (f := fun w : ℂ => w-(x:ℂ)) (by fun_prop)
  · intro y hy
    have ha : y ∈ Metric.eball x r := by rwa [Metric.eball_coe]
    have hz : (y : ℂ) - (x : ℂ) ∈ Metric.eball 0 P.radius := by
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← edist_eq_enorm_sub,
        Complex.isometry_ofReal.edist_eq]
      exact (Metric.mem_eball.mp ha).trans_le (hp.r_le.trans_eq hRad.symm)
    have hReal := Complex.hasSum_ofReal.mpr (hp.hasSum_sub ha)
    have hSum := (P.hasFPowerSeriesOnBall hPos).hasSum hz
    simp only [zero_add] at hSum
    change HasSum (fun n : ℕ => P n (fun _ => (y:ℂ)-(x:ℂ))) (g (y:ℂ)) at hSum
    have hTerms (n : ℕ) : P n (fun _ => (y:ℂ)-(x:ℂ)) =
        ((p n (fun _ => y-x) : ℝ) : ℂ) := by
      simp only [P, ContinuousMultilinearMap.mkPiRing_apply,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      push_cast
      rfl
    exact hSum.unique (by simpa only [hTerms] using hReal)

private theorem realProjection_mem_real_ball {x r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (x:ℂ) r) : z.re ∈ Metric.ball x r := by
  have hd : dist z.re x ≤ dist z (x : ℂ) := by
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(x:ℂ))
  exact Metric.mem_ball.mpr (hd.trans_lt (Metric.mem_ball.mp hz))

private theorem realCenteredBall_agree {f : ℝ → ℝ} {g h : ℂ → ℂ} {x y r s : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (x:ℂ) r))
    (hh : AnalyticOnNhd ℂ h (Metric.ball (y:ℂ) s))
    (hgR : ∀ u ∈ Metric.ball x r, g (u : ℂ) = (f u : ℂ))
    (hhR : ∀ u ∈ Metric.ball y s, h (u : ℂ) = (f u : ℂ)) :
    EqOn g h (Metric.ball (x:ℂ) r ∩ Metric.ball (y:ℂ) s) := by
  intro z hz
  let U := Metric.ball (x:ℂ) r ∩ Metric.ball (y:ℂ) s
  let w : ℂ := (z.re : ℂ)
  have hU : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hw : w ∈ U := by
    constructor
    · exact Metric.mem_ball.mpr (Complex.isometry_ofReal.dist_eq _ _ ▸
        Metric.mem_ball.mp (realProjection_mem_real_ball hz.1))
    · exact Metric.mem_ball.mpr (Complex.isometry_ofReal.dist_eq _ _ ▸
        Metric.mem_ball.mp (realProjection_mem_real_ball hz.2))
  have hReal (u : ℝ) (hu : (u : ℂ) ∈ U) : g (u : ℂ) = h (u : ℂ) := by
    rw [hgR u (by simpa only [Complex.ofReal_re] using realProjection_mem_real_ball hu.1),
      hhR u (by simpa only [Complex.ofReal_re] using realProjection_mem_real_ball hu.2)]
  have hAccum : w ∈ closure ({u | g u = h u} \ {w}) := by
    rw [mem_closure_iff]
    intro V hV hwV
    let W : Set ℝ := Complex.ofReal ⁻¹' (V ∩ U)
    have hW : IsOpen W := (hV.inter hU).preimage Complex.continuous_ofReal
    have hwW : z.re ∈ W := ⟨hwV,hw⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW z.re hwW
    let u := z.re + ε/2
    have hu : u ∈ Metric.ball z.re ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [u]
      rw [show z.re+ε/2-z.re = ε/2 by ring, abs_of_pos (by positivity)]
      linarith
    have hu' : (u : ℂ) ∈ V ∩ U := hball hu
    refine ⟨(u : ℂ),hu'.1,hReal u hu'.2,?_⟩
    intro hEq
    have he : u = z.re := Complex.ofReal_injective hEq
    dsimp [u] at he
    linarith
  exact (hg.mono inter_subset_left).eqOn_of_preconnected_of_mem_closure
    (hh.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    hw hAccum hz

private theorem glue_realCenteredBalls {U : Set ℝ} (f : ℝ → ℝ) (r : U → ℝ≥0)
    (g : U → ℂ → ℂ) (hr : ∀ x, 0 < r x)
    (hg : ∀ x, AnalyticOnNhd ℂ (g x) (Metric.ball (x.val : ℂ) (r x)))
    (hReal : ∀ (x : U) (y : ℝ), y ∈ Metric.ball x.val (r x) → g x (y : ℂ) = (f y : ℂ)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (⋃ x : U, Metric.ball (x.val : ℂ) (r x)) ∧
      ∀ x ∈ U, G (x : ℂ) = (f x : ℂ) := by
  classical
  let W (x : U) := Metric.ball (x.val : ℂ) (r x)
  let V : Set ℂ := ⋃ x : U, W x
  let G (z : ℂ) := if hz : z ∈ V then g (mem_iUnion.mp hz).choose z else 0
  have hG (x : U) : EqOn G (g x) (W x) := by
    intro z hz
    have hzV : z ∈ V := mem_iUnion.mpr ⟨x,hz⟩
    have hRead : z ∈ W (mem_iUnion.mp hzV).choose := (mem_iUnion.mp hzV).choose_spec
    change (if hz : z ∈ V then g (mem_iUnion.mp hz).choose z else 0) = g x z
    rw [dite_eq_left hzV]
    exact realCenteredBall_agree (hg _) (hg x) (hReal _) (hReal x) ⟨hRead,hz⟩
  refine ⟨G,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    exact (AnalyticOnNhd.congr Metric.isOpen_ball (hg x) (hG x).symm) z hx
  · intro x hx
    let X : U := ⟨x,hx⟩
    have hxX : (x:ℂ) ∈ W X := Metric.mem_ball_self (NNReal.coe_pos.mpr (hr X))
    exact (hG X hxX).trans (hReal X x (Metric.mem_ball_self (NNReal.coe_pos.mpr (hr X))))

/-- Real power series with radii shared by an indexed family give one
open complex region for all its holomorphic extensions. -/
theorem exists_common_holomorphic_neighbourhood_of_powerSeries {U : Set ℝ} {Y : Type*}
    (f : Y → ℝ → ℝ)
    (hf : ∀ x ∈ U, ∃ r : ℝ≥0, 0 < r ∧ ∀ y : Y,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f y) p x r) :
    ∃ V : Set ℂ, IsOpen V ∧ (∀ x ∈ U, (x : ℂ) ∈ V) ∧
      ∀ y : Y, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G V ∧ ∀ x ∈ U, G (x : ℂ) = (f y x : ℂ) := by
  classical
  have hR (x : U) := hf x.val x.property
  choose r hr hp using hR
  let V : Set ℂ := ⋃ x : U, Metric.ball (x.val : ℂ) (r x)
  refine ⟨V,isOpen_iUnion (fun _ => Metric.isOpen_ball),?_,?_⟩
  · intro x hx
    let X : U := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨X,Metric.mem_ball_self (NNReal.coe_pos.mpr (hr X))⟩
  · intro y
    have hLocal (x : U) := realPowerSeries_complexBall (hp x y).choose_spec
    choose g hg hgReal using hLocal
    exact glue_realCenteredBalls (f y) r g hr hg hgReal

/-- A real-analytic function on an open real set extends holomorphically
to an open complex neighbourhood containing the whole set. -/
theorem exists_holomorphic_neighbourhood_of_realAnalyticOn {U : Set ℝ}
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f U) :
    ∃ V : Set ℂ, IsOpen V ∧ ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G V ∧
      ∀ x ∈ U, (x : ℂ) ∈ V ∧ G (x : ℂ) = (f x : ℂ) := by
  have hR (x : ℝ) (hx : x ∈ U) : ∃ r : ℝ≥0, 0 < r ∧ ∀ _ : Unit,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall f p x r := by
    obtain ⟨p,a,hp⟩ := hf x hx
    obtain ⟨r,hr,hra⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    exact ⟨r,ENNReal.coe_pos.mp hr,fun _ => ⟨p,hp.mono hr hra.le⟩⟩
  obtain ⟨V,hV,hIncl,h⟩ := exists_common_holomorphic_neighbourhood_of_powerSeries
    (fun _ : Unit => f) hR
  obtain ⟨G,hG,hReal⟩ := h ()
  exact ⟨V,hV,G,hG,fun x hx => ⟨hIncl x hx,hReal x hx⟩⟩

/-- Pointwise real analyticity is sufficient for the contour input.
The complex region can depend on the observation time and terminal point. -/
theorem nonempty_densityExtension_of_analyticOnNhd {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C)
    (hp : ∀ t > 0, ∀ y ∈ I.carrier, AnalyticOnNhd ℝ (fun x => p.density t x y) I.carrier) :
    Nonempty (DensityExtension p) := by
  classical
  have he (t y : ℝ) : ∃ V : Set ℂ, ∃ G : ℂ → ℂ,
      (0 < t → y ∈ I.carrier →
        (IsOpen V ∧ AnalyticOnNhd ℂ G V) ∧
        ∀ x ∈ I.carrier, (x:ℂ) ∈ V ∧ G (x:ℂ) = (p.density t x y : ℂ)) := by
    by_cases ht : 0 < t
    · by_cases hy : y ∈ I.carrier
      · obtain ⟨V,hV,G,hG,hReal⟩ := exists_holomorphic_neighbourhood_of_realAnalyticOn
          (fun x => p.density t x y) (hp t ht y hy)
        exact ⟨V,G,fun _ _ => ⟨⟨hV,hG⟩,hReal⟩⟩
      · exact ⟨∅,0,fun _ h => (hy h).elim⟩
    · exact ⟨∅,0,fun h _ => (ht h).elim⟩
  choose V G h using he
  exact ⟨{ density := fun t z y => G t y z
           region := V
           analytic := fun t ht y hy => (h t y ht hy).1
           restricts := fun t ht y hy => (h t y ht hy).2 }⟩

#print axioms nonempty_densityExtension_of_analyticOnNhd

end
end ExactSolIPS
