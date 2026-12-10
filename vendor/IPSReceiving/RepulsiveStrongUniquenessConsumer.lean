import RepulsiveLampertiSDEConsumer

/-! The pathwise uniqueness part of Proposition 5.2, for the actual
canonical Brownian equation with the literal drift and variance in (25). -/

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal
open scoped NNReal Interval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- The deterministic Lamperti equation determines a continuous chamber
path on any finite prefix of its driver. Initial ties are permitted. -/
theorem repulsiveRows_eqOn_of_lampertiEquation {N : ℕ} {I : Set ℝ} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I) {c : ℝ} (hc : c ∈ I)
    {T : ℝ≥0} (hT : 0 < T)
    {X Y W : ℝ≥0 → Fin N → ℝ} (hX : Continuous X) (hY : Continuous Y) (hInit : X 0 = Y 0)
    (hXInside : ∀ t ≤ T, ∀ i, X t i ∈ I) (hYInside : ∀ t ≤ T, ∀ i, Y t i ∈ I)
    (hXOrder : ∀ t, 0 < t → t < T → StrictMono (X t))
    (hYOrder : ∀ t, 0 < t → t < T → StrictMono (Y t))
    (hXInt : ∀ i (t : ℝ≥0), t ≤ T →
      IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (X r.toNNReal)) volume 0 ↑t)
    (hYInt : ∀ i (t : ℝ≥0), t ≤ T →
      IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (Y r.toNNReal)) volume 0 ↑t)
    (hXEq : ∀ t ≤ T, ∀ i,
      scalarLampertiPrimitive C.a c (X t i)-scalarLampertiPrimitive C.a c (X 0 i) =
        W t i-W 0 i+∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (X r.toNNReal))
    (hYEq : ∀ t ≤ T, ∀ i,
      scalarLampertiPrimitive C.a c (Y t i)-scalarLampertiPrimitive C.a c (Y 0 i) =
        W t i-W 0 i+∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (Y r.toNNReal)) :
    EqOn X Y (Iic T) := by
  let φ := scalarLampertiPrimitive C.a c
  have hInc (Z : ℝ≥0 → Fin N → ℝ)
      (hInt : ∀ i (t : ℝ≥0), t ≤ T →
        IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (Z r.toNNReal)) volume 0 ↑t)
      (hEq : ∀ t ≤ T, ∀ i, φ (Z t i)-φ (Z 0 i) =
        W t i-W 0 i+∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (Z r.toNNReal))
      (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < (T : ℝ)) (i : Fin N) :
      φ (Z t.toNNReal i)-φ (Z s.toNNReal i) = W t.toNNReal i-W s.toNNReal i +
        ∫ r in s..t, lampertiRepulsiveDrift C c i (Z r.toNNReal) := by
    have hsT := Real.toNNReal_le_iff_le_coe.mpr (hst.trans ht.le)
    have htT := Real.toNNReal_le_iff_le_coe.mpr ht.le
    have hx := hEq s.toNNReal hsT i
    have hy := hEq t.toNNReal htT i
    have hxs := hInt i s.toNNReal hsT
    have hys := hInt i t.toNNReal htT
    rw [Real.coe_toNNReal _ hs.le] at hx hxs
    rw [Real.coe_toNNReal _ (hs.le.trans hst)] at hy hys
    rw [← intervalIntegral.integral_of_le hs.le] at hx
    rw [← intervalIntegral.integral_of_le (hs.le.trans hst)] at hy
    rw [← intervalIntegral.integral_interval_sub_left hys hxs]
    linarith only [hx,hy]
  have he := eqOn_of_common_lampertiRepulsiveIncrements R hc (NNReal.coe_pos.mpr hT)
    (X := X ∘ Real.toNNReal) (Y := Y ∘ Real.toNNReal) (W := W ∘ Real.toNNReal)
    (hX.comp continuous_real_toNNReal).continuousOn (hY.comp continuous_real_toNNReal).continuousOn
    (by simpa only [Function.comp_apply,Real.toNNReal_zero] using hInit)
    (fun t ht => hXInside _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (fun t ht => hYInside _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (fun t ht => hXOrder _ (Real.toNNReal_pos.mpr ht.1) (by exact_mod_cast
      (show (t.toNNReal : ℝ) < ↑T from (Real.coe_toNNReal _ ht.1.le).symm ▸ ht.2)))
    (fun t ht => hYOrder _ (Real.toNNReal_pos.mpr ht.1) (by exact_mod_cast
      (show (t.toNNReal : ℝ) < ↑T from (Real.coe_toNNReal _ ht.1.le).symm ▸ ht.2)))
    (hInc X hXInt hXEq) (hInc Y hYInt hYEq)
  intro t ht
  simpa only [Function.comp_apply,Real.toNNReal_coe] using
    he (show (t : ℝ) ∈ Icc 0 ↑T from ⟨t.coe_nonneg,by exact_mod_cast ht⟩)

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) μ)
    (F : Filtration ℝ≥0 mΩ) (hWa : ∀ i, StronglyAdapted F (W i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W i t ω-W i s ω) inferInstance) (F s) μ)

/-- The Brownian equations in (25) on a given basis, with ordinary
locally integrable drift at zero as well as after zero. -/
def HasCanonicalRepulsiveSDE (C : Coefficients) (X : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (X · ω)) : Prop :=
  ∀ i, (∀ᵐ ω ∂μ, ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (X r.toNNReal ω)) volume s t) ∧
    ∀ t, (fun ω => X t ω i-X 0 ω i - ∫ r in Ioc (0 : ℝ) (t : ℝ), repulsiveDrift C i (X r.toNNReal ω)) =ᵐ[μ]
      continuousLocalIto (hW i) F (hWa i) (hind i) (fun t ω => repulsiveNoise C i (X t ω))
        (repulsiveNoise_stronglyAdapted F i hXa) (repulsiveNoise_continuous_ae i hXc) t

/-- Proposition 5.2 pathwise uniqueness on the same Brownian basis. The
strict chamber property is required at positive times, with equality of
weakly ordered interior starting rows. -/
theorem HasCanonicalRepulsiveSDE.indistinguishable {I : Set ℝ} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I) {c : ℝ} (hc : c ∈ I) {x : Fin N → ℝ}
    (hx : ∀ i, x i ∈ I) {X Y : ℝ≥0 → Ω → Fin N → ℝ}
    {hXa : StronglyAdapted F X} {hYa : StronglyAdapted F Y}
    {hXc : ∀ᵐ ω ∂μ, Continuous (X · ω)} {hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)}
    (hX : HasCanonicalRepulsiveSDE hW F hWa hind C X hXa hXc)
    (hY : HasCanonicalRepulsiveSDE hW F hWa hind C Y hYa hYc)
    (hXGeom : ∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ t > 0, (∀ i, X t ω i ∈ I) ∧ StrictMono (X t ω))
    (hYGeom : ∀ᵐ ω ∂μ, Y 0 ω = x ∧ ∀ t > 0, (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  have hIn (Z : ℝ≥0 → Ω → Fin N → ℝ)
      (h : ∀ᵐ ω ∂μ, Z 0 ω = x ∧ ∀ t > 0, (∀ i, Z t ω i ∈ I) ∧ StrictMono (Z t ω)) :
      ∀ᵐ ω ∂μ, ∀ t i, Z t ω i ∈ I := by
    filter_upwards [h] with ω hh t i
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
    · rw [← h,hh.1]
      exact hx i
    · exact (hh.2 t h).1 i
  have hXI := hIn X hXGeom
  have hYI := hIn Y hYGeom
  have hxe (i : Fin N) := lampertiRepulsiveEquation_of_canonicalSDE (hW i) F (hWa i) (hind i)
    R hc i hXa hXc (hXI.mono fun _ h t => h t i) (hX i).1 (hX i).2
  have hye (i : Fin N) := lampertiRepulsiveEquation_of_canonicalSDE (hW i) F (hWa i) (hind i)
    R hc i hYa hYc (hYI.mono fun _ h t => h t i) (hY i).1 (hY i).2
  filter_upwards [hXc,hYc,hXI,hYI,hXGeom,hYGeom,ae_all_iff.mpr hxe,ae_all_iff.mpr hye,
    ae_all_iff.mpr (fun i => (hX i).1),ae_all_iff.mpr (fun i => (hY i).1)]
    with ω hXcω hYcω hXIn hYIn hXG hYG hXE hYE hXT hYT
  intro t
  let T := t+1
  have hT : 0 < T := by dsimp [T]; positivity
  exact repulsiveRows_eqOn_of_lampertiEquation R hc hT (W := fun t i => W i t ω) hXcω hYcω
    (hXG.1.trans hYG.1.symm) (fun r _ => hXIn r) (fun r _ => hYIn r)
    (fun r hr _ => (hXG.2 r hr).2) (fun r hr _ => (hYG.2 r hr).2)
    (fun i r _ => intervalIntegrable_lampertiRepulsiveDrift_of_physical R hc i hXcω (fun s => hXIn s i) (hXT i 0 ↑r))
    (fun i r _ => intervalIntegrable_lampertiRepulsiveDrift_of_physical R hc i hYcω (fun s => hYIn s i) (hYT i 0 ↑r))
    (fun r _ i => hXE i r) (fun r _ i => hYE i r) (show t ≤ T from le_add_of_nonneg_right zero_le)

end Brownian

#print axioms repulsiveRows_eqOn_of_lampertiEquation
#print axioms HasCanonicalRepulsiveSDE.indistinguishable

end ExactSolIPS
