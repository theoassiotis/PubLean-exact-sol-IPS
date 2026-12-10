module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactReflectedVectorLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedAutonomousScalarComparison
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.PathExitStop

/-! Joint laws of the actual stopped autonomous coordinates. The lower
initial row, both driving arrays, and any other encoded observations can be
kept in the input history. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarWeakLaw (RealPath pathExit pathExit_eq
  pathExit_measurable pathStop pathStop_eq pathStop_measurable)

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem compactAutonomousReadout_eq {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) :
    let w := fun t => X (min t T) ω
    (pathExit l u T w,pathStop l u T w) =
      (scalarInteriorExit X l u T ω,fun t => X (min t (scalarInteriorExit X l u T ω)) ω) := by
  dsimp only
  let w := fun t => X (min t T) ω
  have hw : Continuous w := hX.comp (continuous_id.min continuous_const)
  let e := scalarInteriorExit X l u T ω
  have he : scalarInteriorExit (fun t (v : RealPath) => v t) l u T w = e := by
    change boundedClosedExitTime (scalarInteriorSensor (fun t (v : RealPath) => v t) l u) T w =
      boundedClosedExitTime (scalarInteriorSensor X l u) T ω
    unfold boundedClosedExitTime
    congr 1
    ext t
    constructor <;> rintro (ht | ht)
    · exact Or.inl ⟨ht.1,by
        simpa only [scalarInteriorSensor,w,min_eq_left ht.1] using ht.2⟩
    · exact Or.inr ht
    · exact Or.inl ⟨ht.1,by
        simpa only [scalarInteriorSensor,w,min_eq_left ht.1] using ht.2⟩
    · exact Or.inr ht
  have heT : e ≤ T := boundedClosedExitTime_le _ _ _
  refine Prod.ext ((pathExit_eq l u T w hw).trans he) (funext fun t => ?_)
  change pathStop l u T w t = X (min t e) ω
  rw [pathStop_eq l u T t w hw,he]
  exact congrArg (fun r => X r ω) (min_eq_left ((min_le_right _ _).trans heT))

/-- Two supplied finite autonomous rows retain the same joint law of their
actual compact exits and stopped paths if their retained input histories
have the same law. Each coordinate uses the original interior coefficients
and a padded chart only for the reference equation. -/
theorem suppliedAutonomousVector_joint_identDistrib_on_Icc
    {Ω Ω' ι κ : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {Bs : ι → ℝ≥0 → Ω → ℝ} {Cs : ι → ℝ≥0 → Ω' → ℝ}
    (hBs : ∀ i, IsBrownianReal (Bs i) P) (hBsa : ∀ i, StronglyAdapted ℱ (Bs i))
    (hBsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Bs i t ω - Bs i s ω) inferInstance) (ℱ s) P)
    (hCs : ∀ i, IsBrownianReal (Cs i) Q) (hCsa : ∀ i, StronglyAdapted 𝒢 (Cs i))
    (hCsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Cs i t ω - Cs i s ω) inferInstance) (𝒢 s) Q)
    (driver : ι → ℝ≥0 → κ) (initial : ι → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = Bs i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = Cs i t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    {σ b : ℝ → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {A l u C : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Icc A C)) (hσ : ContinuousOn σ (Icc A C))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc A C, ∀ y ∈ Icc A C, x ≠ y →
      (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hStart : ∀ i ω, W ω (initial i) ∈ Ioo l u)
    (hStart' : ∀ i ω, W' ω (initial i) ∈ Ioo l u)
    (S : ∀ i, RandomInitialInteriorPrefix P (Bs i) (hBs i) ℱ (hBsa i) (hBsi i) σ b
      l u (fun ω => W ω (initial i)) T)
    (S' : ∀ i, RandomInitialInteriorPrefix Q (Cs i) (hCs i) 𝒢 (hCsa i) (hCsi i) σ b
      l u (fun ω => W' ω (initial i)) T)
    (hLaw : IdentDistrib W W' P Q) :
    IdentDistrib
      (fun ω => (W ω,fun i => (scalarInteriorExit (S i).path l u T ω,
        fun t => (S i).path (min t (scalarInteriorExit (S i).path l u T ω)) ω)))
      (fun ω => (W' ω,fun i => (scalarInteriorExit (S' i).path l u T ω,
        fun t => (S' i).path (min t (scalarInteriorExit (S' i).path l u T ω)) ω))) P Q := by
  choose R hR0 hRc _ hR using fun i =>
    exists_suppliedAutonomousScalar_reflectedComparison (S i) hnull
      hAl hlu huC hT (hStart i) L hb hσ hρ K hnoise
  choose R' hR'0 hR'c _ hR' using fun i =>
    exists_suppliedAutonomousScalar_reflectedComparison (S' i) hnull'
      hAl hlu huC hT (hStart' i) L hb hσ hρ K hnoise
  have hAC := hAl.trans (hlu.trans huC)
  have hcap := movingWallCappedVector_joint_identDistrib_on_Icc hBs hBsa hBsi hCs hCsa hCsi
    driver W W' hW hW' hnull hnull' A C hAC.le L hb hσ hρ K hnoise
    (fun _ _ => ContinuousMap.const _ A) (fun _ _ => ContinuousMap.const _ C)
    (fun _ _ => ContinuousMap.const _ A) (fun _ _ => ContinuousMap.const _ C)
    (fun i ω => W ω (initial i)) (fun i ω => W' ω (initial i))
    (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun _ _ _ _ => hAC) (fun _ _ _ _ => hAC)
    (fun _ _ _ _ => ⟨le_rfl,le_rfl⟩) (fun _ _ _ _ => ⟨le_rfl,le_rfl⟩)
    (fun i => (funext (S i).initial) ▸ (S i).adapted 0)
    (fun i => (funext (S' i).initial) ▸ (S' i).adapted 0)
    (fun i ω => (hAl.trans (hStart i ω).1).le)
    (fun i ω => ((hStart i ω).2.trans huC).le)
    (fun i ω => (hAl.trans (hStart' i ω).1).le)
    (fun i ω => ((hStart' i ω).2.trans huC).le)
    R R' (fun i => Eventually.of_forall (hR0 i)) (fun i => Eventually.of_forall (hR'0 i))
    (fun i (w : κ → ℝ) => ((fun _ : ℝ≥0 => A),(fun _ : ℝ≥0 => C),w (initial i)))
    (fun i => measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply (initial i))))
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl) hLaw
  let read := fun p : (κ → ℝ) × (ι → RealPath) =>
    (p.1,fun i => (pathExit l u T (p.2 i),pathStop l u T (p.2 i)))
  have hm : Measurable read := measurable_fst.prodMk
    (Measurable.of_eval fun i =>
      (((pathExit_measurable l u T).prodMk (pathStop_measurable l u T)).comp
        ((measurable_pi_apply i).comp measurable_snd)))
  have h := hcap.comp hm
  have hP : (read ∘ fun ω => (W ω,fun i t => (R i).path (min t T) ω)) =ᵐ[P]
      (fun ω => (W ω,fun i => (scalarInteriorExit (S i).path l u T ω,
        fun t => (S i).path (min t (scalarInteriorExit (S i).path l u T ω)) ω))) := by
    filter_upwards [ae_all_iff.mpr hR] with ω hω
    refine Prod.ext rfl (funext fun i => ?_)
    exact (compactAutonomousReadout_eq (R i).path l u T ω (hRc i ω)).trans
      (Prod.ext (hω i).1.symm (funext (hω i).2).symm)
  have hQ : (read ∘ fun ω => (W' ω,fun i t => (R' i).path (min t T) ω)) =ᵐ[Q]
      (fun ω => (W' ω,fun i => (scalarInteriorExit (S' i).path l u T ω,
        fun t => (S' i).path (min t (scalarInteriorExit (S' i).path l u T ω)) ω))) := by
    filter_upwards [ae_all_iff.mpr hR'] with ω hω
    refine Prod.ext rfl (funext fun i => ?_)
    exact (compactAutonomousReadout_eq (R' i).path l u T ω (hR'c i ω)).trans
      (Prod.ext (hω i).1.symm (funext (hω i).2).symm)
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hP).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd hQ))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
