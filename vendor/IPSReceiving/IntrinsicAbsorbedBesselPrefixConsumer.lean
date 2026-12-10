import IntrinsicScalarLampertiStoppedConsumer
import IntrinsicReflectedEndpointsConsumer

/-! Normalize the actual intrinsic absorbed squared-Bessel process on each
compact positive chart. The clock stops before any boundary-degenerate
variance or discontinuity in the received drift. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- The literal compact residual is a continuous path, zero initially and
constant past the same chart clock. Continuity only uses the Lamperti data
on the closed positive chart traversed by the stopped path. -/
theorem intrinsicCompactLamperti_residual_path
    {Ω : Type*} {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x l u : ℝ} (hx : x ∈ I) (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I)
    (T : ℝ≥0) (hT : 0 < T) (X : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ ω, Continuous (X · ω)) (hX0 : ∀ ω, X 0 ω = x) :
    let τ := scalarInteriorExit X l u T
    let φ := scalarLampertiPrimitive a x
    let L := scalarDiffusionGenerator a b φ
    let U := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
    (∀ ω, U 0 ω = 0) ∧ (∀ ω, Continuous (U · ω)) ∧
      ∀ t ω, U (min t (τ ω)) ω = U t ω := by
  intro τ φ L U
  refine ⟨fun ω => ?_,fun ω => ?_,fun t ω => ?_⟩
  · simp [U,vandermondeTimePrimitive]
  · let Y (t : ℝ≥0) := X (min t (τ ω)) ω
    have hY : Continuous Y := (hXc ω).comp (continuous_id.min continuous_const)
    have hYi (t : ℝ≥0) : Y t ∈ I := hseg (scalarInteriorExit_bounds X l u T ω (hXc ω) hT
      (by rwa [hX0]) (by rwa [hX0]) (min_le_right t (τ ω)))
    have hφ : Continuous (φ ∘ Y) :=
      (R.lampertiPrimitive_contDiffOn hx).continuousOn.comp_continuous hY hYi
    have hL : Continuous (L ∘ Y) := (R.lamperti_generator_continuousOn hx).comp_continuous hY hYi
    let J (t : ℝ≥0) := ∫ r in (0 : ℝ)..(t : ℝ), L (Y r.toNNReal)
    have hJ : Continuous J := by
      have he : Continuous (fun t : ℝ => L (Y t.toNNReal)) := hL.comp continuous_real_toNNReal
      exact (intervalIntegral.continuous_primitive he.intervalIntegrable 0).comp NNReal.continuous_coe
    have hEq (t : ℝ≥0) : U t ω = φ (Y t) - φ (X 0 ω) - J (min t (τ ω)) := by
      dsimp only [U,Y,J,vandermondeTimePrimitive]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc 0 ((min t (τ ω) : ℝ≥0) : ℝ) :=
        uIcc_of_le (min t (τ ω)).coe_nonneg ▸ hr
      have hrt : r.toNNReal ≤ τ ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hr'.2).trans (min_le_right _ _)
      simp only [min_eq_left hrt]
    simp_rw [hEq]
    exact (hφ.sub continuous_const).sub (hJ.comp (continuous_id.min continuous_const))
  · simp only [U,min_assoc,min_self]

/-- Exact bounded Lamperti martingales from an arbitrary supplied killed
BESQ transition realization. Absorption is retained on the original
positional path law. -/
theorem exists_absorbedBessel_intrinsic_compactLamperti_stops
    {δ x : ℝ} (hx : 0 < x) (q : KilledBesselTransitions δ) :
    let P := q.law x
    let Q := P.onCompletedNullAugmentation
    ∃ X : ℝ≥0 → NullMeasurableSpace ScalarSample P.law → ℝ,
      StronglyAdapted Q.filtration X ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ ω, X 0 ω = x) ∧
      (∀ᵐ ω ∂Q.law, ∀ t, X t ω = Q.path t ω 0) ∧
      (∀ ω, (∀ t, 0 ≤ X t ω) ∧ ∀ s t, s ≤ t → X s ω = 0 → X t ω = 0) ∧
      ∀ {l u : ℝ}, 0 < l → l < x → x < u → ∀ T : ℝ≥0, 0 < T →
        let τ := scalarInteriorExit X l u T
        let φ := scalarLampertiPrimitive (bessel δ).a x
        let L := scalarDiffusionGenerator (bessel δ).a (bessel δ).b φ
        let U := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
          vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
        Martingale U Q.filtration Q.law ∧
          Martingale (fun t ω => U t ω*U t ω - ((min t (τ ω) : ℝ≥0):ℝ))
            Q.filtration Q.law := by
  classical
  intro P Q
  let Ωc := NullMeasurableSpace ScalarSample P.law
  let : IsProbabilityMeasure Q.law := Q.probabilityLaw
  let Y (t : ℝ≥0) (ω : Ωc) := Q.path t ω 0
  let Good (ω : Ωc) : Prop :=
    Continuous (Y · ω) ∧ Y 0 ω = x ∧ (∀ t, 0 ≤ Y t ω) ∧
      ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0
  let Bad : Set Ωc := {ω | ¬Good ω}
  have hGood : ∀ᵐ ω ∂Q.law, Good ω := by
    have hAbsorb : ∀ᵐ ω ∂Q.law, Y 0 ω = x ∧ (∀ t, 0 ≤ Y t ω) ∧
        ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0 := q.absorbedAtZero x hx
    filter_upwards [Q.continuous,hAbsorb] with ω hC hZ
    exact ⟨(continuous_apply _).comp hC,hZ⟩
  have hNull (S : Set Ωc) (hS : Q.law S = 0) : MeasurableSet[Q.filtration 0] S :=
    P.completedNullAugmentation_null_initial S hS
  have hBad : MeasurableSet[Q.filtration 0] Bad := hNull Bad (ae_iff.mp hGood)
  let X (t : ℝ≥0) : Ωc → ℝ := Bad.piecewise (fun _ => x) (Y t)
  have hYa : StronglyAdapted Q.filtration Y := fun t =>
    (continuous_apply (0 : Fin 1)).comp_stronglyMeasurable (Q.adapted t)
  have hXa : StronglyAdapted Q.filtration X := fun t =>
    StronglyMeasurable.piecewise (Q.filtration.mono bot_le _ hBad) stronglyMeasurable_const (hYa t)
  have hXY : ∀ᵐ ω ∂Q.law, ∀ t, X t ω = Y t ω :=
    hGood.mono fun ω h t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn h)
  have hX (ω : Ωc) : Continuous (X · ω) ∧ X 0 ω = x ∧ (∀ t, 0 ≤ X t ω) ∧
      ∀ s t, s ≤ t → X s ω = 0 → X t ω = 0 := by
    by_cases hb : ω ∈ Bad
    · have he (t : ℝ≥0) : X t ω = x := piecewise_eq_of_mem Bad _ _ hb
      simp only [he]
      exact ⟨continuous_const,trivial,fun _ => hx.le,fun _ _ _ he => he⟩
    · have he (t : ℝ≥0) : X t ω = Y t ω := piecewise_eq_of_notMem Bad _ _ hb
      have hg : Good ω := not_not.mp hb
      simpa only [he] using hg
  obtain ⟨M₀,hM,hMe,hComp⟩ := Process.hasDynamics_onCompletedNullAugmentation P (q.dynamics x hx)
  let M := M₀ 0
  let a := (bessel δ).a
  let b := (bessel δ).b
  have hMa : StronglyAdapted Q.filtration M := (hM 0).1
  have hMc : ∀ᵐ ω ∂Q.law, Continuous (M · ω) := hMe.mono fun _ h => (h 0).2.1
  have hMl : IsLocalMartingale Q.law Q.filtration M := (hM 0).2
  have hMY : IsLocalMartingale Q.law Q.filtration (fun t ω => M t ω*M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*a (Y r ξ)) t ω) := by
    simpa only [M,Y,a,vandermondeTimePrimitive,ite_true] using hComp 0 0
  have hMX : IsLocalMartingale Q.law Q.filtration (fun t ω => M t ω*M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ)) t ω) := by
    apply hMY.congr_indistinguishable hNull
    filter_upwards [hXY] with ω hω t
    have he (r : ℝ≥0) : X r ω = Y r ω := hω r
    simp only [vandermondeTimePrimitive,he]
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ)
    (fun z hz => bessel_diffusion_positive δ z (positiveHalfLine_mem_iff.mp hz))
  have ha : Continuous a := ((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const
  have hb : Continuous b := (continuous_const.mul continuous_id).add continuous_const
  refine ⟨X,hXa,fun ω => (hX ω).1,fun ω => (hX ω).2.1,hXY,
    fun ω => (hX ω).2.2,?_⟩
  intro l u hl hlx hxu T hT
  have hseg : Icc l u ⊆ positiveHalfLine.carrier :=
    fun y hy => positiveHalfLine_mem_iff.mpr (hl.trans_le hy.1)
  let τ := scalarInteriorExit X l u T
  have hEq : ∀ᵐ ω ∂Q.law, ∀ t ≤ τ ω, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω+M t ω) := by
    filter_upwards [hXY,hMe] with ω he hMω t ht
    have he' (s : ℝ≥0) : X s ω = Q.path s ω 0 := he s
    have hpos (s : ℝ≥0) (hs : s ≤ τ ω) : 0 < X s ω := by
      have hr := scalarInteriorExit_bounds X l u T ω (hX ω).1 hT
        (by rwa [(hX ω).2.1]) (by rwa [(hX ω).2.1]) hs
      exact hl.trans_le hr.1
    have hEq' : (∫ r in (0 : ℝ)..(t:ℝ), if 0 < Q.path r.toNNReal ω 0 then δ else 0) =
        vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω := by
      unfold vandermondeTimePrimitive
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc 0 (t : ℝ) := uIcc_of_le t.coe_nonneg ▸ hr
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr'.2
      have h := hpos r.toNNReal (hrt.trans ht)
      change (if 0 < Q.path r.toNNReal ω 0 then δ else 0) = b (X r.toNNReal ω)
      rw [← he',ite_eq_left h]
      simp [b,bessel,Coefficients.b]
    have hh := ((hMω 0).2.2 t).2
    change Q.path t ω 0 = Q.path 0 ω 0+M t ω+
       (∫ r in (0:ℝ)..(t:ℝ), if 0 < Q.path r.toNNReal ω 0 then δ else 0)+0 at hh
    rw [hEq',add_zero] at hh
    rw [he' t,he' 0,hh]
    ring
  exact intrinsicScalar_lamperti_stopped_martingales_of_prefix R ha hb
    (positiveHalfLine_mem_iff.mpr hx) hlx hxu hseg T hT
    hNull hXa (fun ω => (hX ω).1) (fun ω => (hX ω).2.1) hMa hMc hMl hMX hEq

#print axioms intrinsicCompactLamperti_residual_path
#print axioms exists_absorbedBessel_intrinsic_compactLamperti_stops

end ExactSolIPS
