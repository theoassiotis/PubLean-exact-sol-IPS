import Section6EdgeEntryContinuity
import Section6InversePinnedGibbs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The reflected semigroup acts continuously on compact tests on the physical interval.
This supplies the weak-chamber continuity used in (104). -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

private theorem continuousOn_det_of_entries {X : Type*} [TopologicalSpace X]
    {m : ℕ} {s : Set X} (M : X → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, ContinuousOn (fun z => M z i j) s) :
    ContinuousOn (fun z => (M z).det) s := by
  classical
  simp only [Matrix.det_apply']
  apply continuousOn_finsetSum
  intro σ _
  exact continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hM (σ i) i)

private theorem reflectedTransitionDeterminant_continuousOn_of_entries
    {I : Interval} {C : Coefficients} {N : ℕ} (p : LevelTransitions I C N)
    (d : Direction) (t : ℝ)
    (hEntry : ∀ i j : Fin N, ContinuousOn (fun z : ℝ × ℝ =>
      reflectedDifferintegral d I j.val i.val ((p i).density t z.1) z.2)
      (I.carrier ×ˢ I.carrier)) :
    ContinuousOn (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      reflectedTransitionDeterminant d p t z.1 z.2)
      ({x | ∀ i, x i ∈ I.carrier} ×ˢ {y | ∀ i, y i ∈ I.carrier}) := by
  let M (z : (Fin N → ℝ) × (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => reflectedDifferintegral d I j.val i.val
      ((p i).density t (z.1 i)) (z.2 j)
  change ContinuousOn (fun z => (M z).det) _
  refine continuousOn_det_of_entries M fun i j => ?_
  have hMap : MapsTo (fun z : (Fin N → ℝ) × (Fin N → ℝ) => (z.1 i,z.2 j))
      ({x | ∀ i, x i ∈ I.carrier} ×ˢ {y | ∀ i, y i ∈ I.carrier}) (I.carrier ×ˢ I.carrier) :=
    fun z hz => ⟨hz.1 i,hz.2 j⟩
  exact (hEntry i j).comp
    (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd)).continuousOn hMap

/-- The full split-level reflected determinant is jointly continuous in
its two configuration arguments throughout the physical interval. -/
theorem section6_reflectedDeterminant_continuousOn
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (d : Direction) (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (fun z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) =>
      reflectedTransitionDeterminant d (ipsEdge_constructedLevelTransitions h) t z.1 z.2)
      ({x | ∀ i, x i ∈ I.carrier} ×ˢ {y | ∀ i, y i ∈ I.carrier}) :=
  reflectedTransitionDeterminant_continuousOn_of_entries (ipsEdge_constructedLevelTransitions h)
    d t (section6_reflectedEntry_continuousOn h d t ht)

set_option maxHeartbeats 800000 in
/-- Pointwise convergence of probability densities gives convergence of their
integrals against every bounded measurable test. -/
private theorem tendsto_integral_mul_of_probabilityDensities
    {X Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {l : Filter X}
    [l.IsCountablyGenerated] {ρ : X → Y → ℝ} {ρ₀ f : Y → ℝ}
    (hρ₀ : Integrable ρ₀ ν) (hρ₀pos : ∀ y, 0 ≤ ρ₀ y)
    (hρ₀mass : ∫ y, ρ₀ y ∂ν = 1)
    (hρ : ∀ᶠ x in l, Integrable (ρ x) ν ∧ (∀ y, 0 ≤ ρ x y) ∧ (∫ y, ρ x y ∂ν) = 1)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun x => ρ x y) l (𝓝 (ρ₀ y)))
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun x => ∫ y, ρ x y * f y ∂ν) l (𝓝 (∫ y, ρ₀ y * f y ∂ν)) := by
  let m (x : X) (y : Y) := min (ρ x y) (ρ₀ y)
  have hm : Tendsto (fun x => ∫ y, m x y ∂ν) l (𝓝 (1 : ℝ)) := by
    rw [← hρ₀mass]
    apply tendsto_integral_filter_of_dominated_convergence ρ₀
    · exact hρ.mono fun x hx => hx.1.aestronglyMeasurable.inf hρ₀.aestronglyMeasurable
    · refine hρ.mono fun x hx => Eventually.of_forall fun y => ?_
      change ‖min (ρ x y) (ρ₀ y)‖ ≤ ρ₀ y
      rw [Real.norm_of_nonneg (le_min (hx.2.1 y) (hρ₀pos y))]
      exact min_le_right _ _
    · exact hρ₀
    · refine hlim.mono fun y hy => ?_
      simpa only [m, min_self] using hy.min (tendsto_const_nhds (x := ρ₀ y))
  have hDifference : ∀ᶠ x in l,
      ‖(∫ y, ρ x y * f y ∂ν) - (∫ y, ρ₀ y * f y ∂ν)‖
        ≤ B * (2 - 2 * ∫ y, m x y ∂ν) := by
    filter_upwards [hρ] with x hx
    have hmInt : Integrable (m x) ν := hx.1.inf hρ₀
    have hxf := hx.1.mul_bdd hf (Eventually.of_forall hB)
    have h₀f := hρ₀.mul_bdd hf (Eventually.of_forall hB)
    have hDiffInt := (hx.1.sub hρ₀).norm
    have hDiffEq (y : Y) : ‖ρ x y - ρ₀ y‖ = ρ x y + ρ₀ y - 2 * m x y := by
      rw [Real.norm_eq_abs]
      change |ρ x y - ρ₀ y| = ρ x y + ρ₀ y - 2 * min (ρ x y) (ρ₀ y)
      rcases le_total (ρ x y) (ρ₀ y) with hy | hy
      · rw [abs_of_nonpos (sub_nonpos.mpr hy), min_eq_left hy]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hy), min_eq_right hy]
        ring
    calc
      ‖(∫ y, ρ x y * f y ∂ν) - (∫ y, ρ₀ y * f y ∂ν)‖
          ≤ ∫ y, ‖ρ x y * f y - ρ₀ y * f y‖ ∂ν := by
            rw [← integral_sub hxf h₀f]
            exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * ‖ρ x y - ρ₀ y‖ ∂ν := by
        apply integral_mono (hxf.sub h₀f).norm (hDiffInt.const_mul B)
        intro y
        change ‖ρ x y * f y - ρ₀ y * f y‖ ≤ B * ‖ρ x y - ρ₀ y‖
        rw [← sub_mul, norm_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
      _ = B * (2 - 2 * ∫ y, m x y ∂ν) := by
        simp_rw [hDiffEq]
        rw [integral_const_mul]
        apply congrArg (B * ·)
        calc
          _ = (∫ y, ρ x y + ρ₀ y ∂ν) - (∫ y, 2 * m x y ∂ν) :=
            integral_sub (hx.1.add hρ₀) (hmInt.const_mul 2)
          _ = _ := by
            rw [integral_add hx.1 hρ₀, integral_const_mul, hx.2.2, hρ₀mass, one_add_one_eq_two]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hDifference
  have hAffine : Continuous (fun u : ℝ => B * (2 - 2 * u)) := by fun_prop
  have hZero := (hAffine.tendsto 1).comp hm
  simpa [Function.comp_def] using hZero

set_option maxHeartbeats 800000 in
private theorem continuousOn_integral_withDensity_of_probabilityDensities
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace Y]
    {ν : Measure Y} {W : Set X} {q : X → Y → ℝ}
    (hRows : ∀ x ∈ W, AEMeasurable (q x) ν)
    (hColumns : ∀ᵐ y ∂ν, ContinuousOn (fun x => q x y) W)
    (hMass : ∀ x ∈ W, (ν.withDensity (fun y => ENNReal.ofReal (q x y))) univ = 1)
    {f : Y → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    ContinuousOn (fun x => ∫ y, f y ∂ν.withDensity (fun y => ENNReal.ofReal (q x y))) W := by
  let g (x : X) (y : Y) := ENNReal.ofReal (q x y)
  let ρ (x : X) (y : Y) := (g x y).toReal
  have hg (x : X) (hx : x ∈ W) : AEMeasurable (g x) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hRows x hx)
  have hFinite (x : X) : ∀ᵐ y ∂ν, g x y < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hLin (x : X) (hx : x ∈ W) : ∫⁻ y, g x y ∂ν = 1 := by
    simpa only [g, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hMass x hx
  have hρInt (x : X) (hx : x ∈ W) : Integrable (ρ x) ν := by
    apply (integrable_toReal_iff (hg x hx) ((hFinite x).mono fun _ hy => hy.ne)).mpr
    rw [hLin x hx]
    exact ENNReal.one_ne_top
  have hρpos (x : X) (y : Y) : 0 ≤ ρ x y := ENNReal.toReal_nonneg
  have hρmass (x : X) (hx : x ∈ W) : ∫ y, ρ x y ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hρpos x))
      (hρInt x hx).aestronglyMeasurable]
    have hReal (y : Y) : ENNReal.ofReal (ρ x y) = g x y :=
      ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
    simp_rw [hReal, hLin x hx, ENNReal.toReal_one]
  have hAction : ContinuousOn (fun x => ∫ y, ρ x y * f y ∂ν) W := by
    intro x hx
    have hW : ∀ᶠ z in 𝓝[W] x, z ∈ W := self_mem_nhdsWithin
    refine tendsto_integral_mul_of_probabilityDensities (hρInt x hx) (hρpos x) (hρmass x hx)
      (hW.mono fun z hz => ⟨hρInt z hz, hρpos z, hρmass z hz⟩) ?_ hf hB
    refine hColumns.mono fun y hy => ?_
    have hc : ContinuousOn (fun z => ρ z y) W := by
      simpa only [ρ, g, ENNReal.toReal_ofReal'] using
        hy.sup (show ContinuousOn (fun _ : X => (0 : ℝ)) W from continuousOn_const)
    exact hc x hx
  refine hAction.congr fun x hx => ?_
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hg x hx) (hFinite x) f]
  rfl

private theorem reflectedAction_continuousOn_boundedTest_of_jointDensity
    {I : Interval} {n : ℕ} (d : Direction) (t : ℝ≥0)
    (S : MarkovTransitionFamily (GTPhysicalRow n))
    (q : GTPhysicalRow n → GTPhysicalRow n → ℝ)
    (hS : ∀ x, d.chamber I x →
      S.kernel 0 t x = (reflectedTransitionMeasure d I (n+1)).withDensity (fun y => ENNReal.ofReal (q x y)))
    (hcQ : ContinuousOn (fun z : GTPhysicalRow n × GTPhysicalRow n => q z.1 z.2)
      ({x | ∀ i, x i ∈ I.carrier} ×ˢ {y | ∀ i, y i ∈ I.carrier}))
    (f : GTPhysicalRow n → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    ContinuousOn (fun x => ∫ y, f y ∂S.kernel 0 t x) {x | d.chamber I x} := by
  let X := GTPhysicalRow n
  let W := {x : X | d.chamber I x}
  let A := {x : X | ∀ i, x i ∈ I.carrier}
  let T := strictReflectedTransitionChamber d I (n+1)
  let ν : Measure X := volume.restrict T
  have hT : MeasurableSet T := measurableSet_strictReflectedTransitionChamber d I (n+1)
  change ContinuousOn (fun z : X × X => q z.1 z.2) (A ×ˢ A) at hcQ
  have hRows (x : X) (hx : x ∈ W) : AEMeasurable (q x) ν := by
    have hMap : MapsTo (fun y : X => (x,y)) T (A ×ˢ A) := fun _ hy => ⟨hx.1,hy.1⟩
    have hProd : Continuous (fun y : X => (x,y)) := continuous_const.prodMk continuous_id
    have hc : ContinuousOn (q x) T := hcQ.comp hProd.continuousOn hMap
    exact hc.aemeasurable hT
  have hColumns : ∀ᵐ y ∂ν, ContinuousOn (fun x => q x y) W := by
    filter_upwards [ae_restrict_mem hT] with y hy
    have hMap : MapsTo (fun x : X => (x,y)) W (A ×ˢ A) := fun _ hx => ⟨hx.1,hy.1⟩
    have hProd : Continuous (fun x : X => (x,y)) := continuous_id.prodMk continuous_const
    exact hcQ.comp hProd.continuousOn hMap
  have hKernel (x : X) (hx : x ∈ W) :
      S.kernel 0 t x = ν.withDensity (fun y => ENNReal.ofReal (q x y)) := by
    rw [hS x hx, reflectedTransitionMeasure_eq_strict]
  have hMass (x : X) (hx : x ∈ W) :
      (ν.withDensity (fun y => ENNReal.ofReal (q x y))) univ = 1 := by
    rw [← hKernel x hx, measure_univ]
  have hc := continuousOn_integral_withDensity_of_probabilityDensities hRows hColumns hMass
    hf.aemeasurable.aestronglyMeasurable hB
  exact hc.congr fun x hx => by rw [hKernel x hx]

/-- The actual positive-lag reflected determinant gives a continuous action
on the weak starting chamber for every bounded measurable terminal test. -/
theorem section6_reflectedAction_continuousOn_boundedTest
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (d : Direction) (t : ℝ≥0) (ht : 0 < t)
    (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hS : ∀ x, d.chamber I x →
      S.kernel 0 t x = (reflectedTransitionMeasure d I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
          (ipsEdge_constructedLevelTransitions h) t x y)))
    (f : GTPhysicalRow n → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    ContinuousOn (fun x => ∫ y, f y ∂S.kernel 0 t x) {x | d.chamber I x} :=
  reflectedAction_continuousOn_boundedTest_of_jointDensity d t S
    (reflectedTransitionDeterminant d (ipsEdge_constructedLevelTransitions h) t)
    hS (section6_reflectedDeterminant_continuousOn h d t ht) f hf hB

/-- The continuity required in Lemma 6.6 and equation (104) holds for every
compactly supported continuous test of the actual reflected law. -/
theorem section6_reflectedAction_continuousOn_compactTest
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (d : Direction) (t : ℝ≥0) (ht : 0 < t)
    (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hS : ∀ x, d.chamber I x →
      S.kernel 0 t x = (reflectedTransitionMeasure d I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
          (ipsEdge_constructedLevelTransitions h) t x y)))
    (f : GTPhysicalRow n → ℝ) (hf : Continuous f) (hCompact : HasCompactSupport f) :
    ContinuousOn (fun x => ∫ y, f y ∂S.kernel 0 t x) {x | d.chamber I x} := by
  obtain ⟨B,hB⟩ := hCompact.exists_bound_of_continuous hf
  exact section6_reflectedAction_continuousOn_boundedTest h d t ht S hS f hf.measurable hB

set_option maxHeartbeats 800000 in
/-- Equation (104) with the canonical reflected determinant law. The remaining
intertwining hypothesis is (98) of Proposition 6.5. -/
theorem section6_equation104_of_reflectedLaw
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (u : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j u) = InterlacingDiffusions.brownianMeasure u.val)
    (P : MarkovTransitionFamily (GTInteriorRow I.carrier n))
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (t : ℝ≥0)
    (hS : 0 < t → ∀ x, Direction.up.chamber I x →
      S.kernel 0 t x = (reflectedTransitionMeasure .up I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant .up
          (ipsEdge_constructedLevelTransitions h) t x y)))
    (hInter : section6EdgeLink (lowerRowsLink link n) .up ∘ₖ P.kernel 0 t =
      S.kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) .up)
    (f : GTPhysicalRow n → ℝ) (hf : Continuous f) (hCompact : HasCompactSupport f)
    (x : GTInteriorRow I.carrier n) :
    section6RightEdgeInverse (fun z => by
      classical
      exact if hz : strictChamber I z then
        ∫ y, f y ∂(section6EdgeLink (lowerRowsLink link n) .up ∘ₖ P.kernel 0 t) ⟨z,hz.2,hz.1⟩
      else 0) x.val = ∫ y, f y ∂S.kernel 0 t x.val := by
  apply section6_equation104_of_continuousAction I n link hLink P S t hInter f hf hCompact
    _ x
  by_cases ht : 0 < t
  · exact section6_reflectedAction_continuousOn_compactTest h .up t ht S (hS ht) f hf hCompact
  · obtain rfl : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    simpa only [S.identity 0, Kernel.id_apply, integral_dirac] using
      (hf.continuousOn : ContinuousOn f {z | Direction.up.chamber I z})

end ExactSolIPS.Reuse
