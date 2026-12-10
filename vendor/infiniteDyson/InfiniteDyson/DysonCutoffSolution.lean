module

public import InfiniteDyson.DysonCutoffDrift
public import InfiniteDyson.FiniteDysonInputs
public import InfiniteDyson.BrownianTerminal
public import MatrixBougerol.GeneralL2PicardSDE
public import Mathlib.Data.Fintype.EquivFin

/-! Actual finite cutoff solutions for the finite Dyson equation (1.1).
The globally Lipschitz coefficients are supplied by `DysonCutoffDrift` and
existence is obtained from the pinned Matrix global Picard theorem. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The canonical terminal integral of a constant is that constant times
the Brownian increment. In particular this includes both unit and zero inputs. -/
theorem exists_brownian_terminal_const {B : Time → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (c : ℝ) (T : Time) :
    ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => c) T ∧
      (fun ω => c * (B T ω - B 0 ω)) =ᵐ[P] itoTerminalIsometry hB F hBa hind H := by
  obtain ⟨H, hH, hI⟩ := exists_brownian_terminal_one hB F hBa hind T
  refine ⟨c • H, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c H.val, hH] with z hz hh
    change ((c • H.val : (ℝ × Ω) →₂[volume.prod P] ℝ) : ℝ × Ω → ℝ) z = _
    rw [hz, Pi.smul_apply, smul_eq_mul, hh]
    by_cases ht : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, ht]
  · have hm := Lp.coeFn_smul c (itoTerminalIsometry hB F hBa hind H)
    filter_upwards [hI, hm] with ω hi hm
    rw [map_smul, hm, Pi.smul_apply, smul_eq_mul, hi]

/-- Prefix bounded agreement identifies the actual canonical continuous
local integral of a constant coefficient simultaneously at every time. -/
theorem continuousLocalIto_of_constant {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (K : Time → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (c : ℝ) (hK : ∀ t ω, K t ω = c) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB F hBa hind K hKa hKc T ω = c * (B T ω - B 0 ω) := by
  have h := continuousLocalIto_prefix_bounded_agreement hB F hBa hind K hKa hKc
    (fun _ _ => c) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) ‖c‖₊
    (Eventually.of_forall fun _ _ => le_rfl)
    (fun t ω => c * (B t ω - B 0 ω))
    (hB.cont.mono fun ω hc => continuous_const.mul (hc.sub continuous_const))
    (fun T => exists_brownian_terminal_const hB.toIsPreBrownianReal F hBa hind c T)
  filter_upwards [h] with ω hω
  intro T
  exact hω T (fun s _ => hK s ω) T le_rfl

/-- Global finite-dimensional cutoff existence with the actual additive
Brownian equation, obtained from the pinned global Picard theorem. The
moment cap is retained for later stopping and localization arguments. -/
theorem exists_dysonCutoff_fin (n : ℕ) (β δ : ℝ) (hδ : 0 < δ)
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (F : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) P)
    (x : Fin n → ℝ) :
    ∃ X : Time → Ω → Fin n → ℝ,
      StronglyAdapted F X ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ i, ∀ s t : ℝ,
        IntervalIntegrable (fun r => dysonCutoffDrift β δ (X r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) := by
  classical
  obtain ⟨Lb, Lσ, Cb, Cσ, hbL, hσL, hb, hσ⟩ := dysonCutoff_picard_coefficients n β δ hδ
  obtain ⟨X, hXa, hXc, J, hX2, hX0, hcap, _hJ, hXeq⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde n n B hB F hBa hind
      (dysonCutoffDrift β δ) dysonUnitDiffusion Lb Lσ Cb Cσ hbL hσL hb hσ
      (fun _ => x) stronglyMeasurable_const (memLp_const x)
  have hconst (i j : Fin n) := continuousLocalIto_of_constant (hB j) F (hBa j) (hind j)
    (fun t ω => dysonUnitDiffusion (X t ω) i j)
    (fun t => (hσL i j).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ h => (hσL i j).continuous.comp h)
    (if i = j then 1 else 0) (fun _ _ => rfl)
  refine ⟨X, hXa, hXc, hX2, hcap, ?_, ?_⟩
  · filter_upwards [hXc] with ω hc
    intro i s t
    exact (((hbL i).continuous.comp hc).comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [hXeq, hX0, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hconst i)),
      ae_all_iff.mpr (fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero)]
      with ω he hz hi hzero
    intro T i
    have h := he T i
    have hs : (∑ j, continuousLocalIto (hB j) F (hBa j) (hind j)
        (fun t ω => dysonUnitDiffusion (X t ω) i j)
        (fun t => (hσL i j).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (hσL i j).continuous.comp h) T ω) = B i T ω := by
      simp_rw [hi]
      simp [hzero]
    rw [hs, congrFun hz i, ← intervalIntegral.integral_of_le T.coe_nonneg] at h
    linarith

/-- The cutoff drift is independent of the chosen finite relabelling. -/
theorem dysonCutoffDrift_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (β δ : ℝ) (z : κ → ℝ) (i : ι) :
    dysonCutoffDrift β δ (fun j => z (e j)) i = dysonCutoffDrift β δ z (e i) := by
  unfold dysonCutoffDrift
  congr 1
  exact e.sum_comp (fun k => jacobiGapRegularization δ (z (e i) - z k))

/-- An actual adapted finite cutoff solution for arbitrary active integer
labels and deterministic initial positions. Inactive labels remain constant.
This asserts global existence for the regularized equation only. -/
theorem exists_dysonCutoff_adapted {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) (I : Finset ℤ) (β δ : ℝ) (hδ : 0 < δ)
    (x : ℤ → ℝ) :
    ∃ X : Particles Ω,
      (∀ i, StronglyAdapted F (X i)) ∧
      (∀ i t, MemLp (X i t) 2 P) ∧
      (∀ i, i ∉ I → ∀ t ω, X i t ω = x i) ∧
      (∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i : I, ∀ s t : ℝ,
        IntervalIntegrable (fun r => dysonCutoffDrift β δ
          (fun j : I => X j r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ (i : I) T, X i T ω = x i + B i T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ
          (fun j : I => X j r.toNNReal ω) i) := by
  classical
  let e := I.equivFin
  obtain ⟨Z, hZa, hZc, hZ2, _hcap, hZi, hZe⟩ := exists_dysonCutoff_fin I.card β δ hδ
    (fun k => B (e.symm k)) (fun k => (hB.1 (e.symm k)).1) F
    (fun k => hB.stronglyAdapted (e.symm k))
    (fun k => hB.increment_indep_past (e.symm k)) (fun k => x (e.symm k))
  let X : Particles Ω := fun i t ω => if hi : i ∈ I then Z t ω (e ⟨i, hi⟩) else x i
  have hactive (i : I) (t : Time) (ω : Ω) : X i t ω = Z t ω (e i) := by
    simp only [X, dite_eq_left i.property]
  have hdrift (i : I) (t : Time) (ω : Ω) :
      dysonCutoffDrift β δ (fun j : I => X j t ω) i = dysonCutoffDrift β δ (Z t ω) (e i) := by
    simp_rw [hactive]
    exact dysonCutoffDrift_equiv e β δ (Z t ω) i
  refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    by_cases hi : i ∈ I
    · simpa only [X, dite_eq_left hi] using
        (continuous_apply (e ⟨i, hi⟩)).comp_stronglyMeasurable (hZa t)
    · simpa only [X, dite_eq_right hi] using
        (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => x i))
  · intro i t
    by_cases hi : i ∈ I
    · simpa only [X, dite_eq_left hi] using (hZ2 t).eval (e ⟨i, hi⟩)
    · simpa only [X, dite_eq_right hi] using (memLp_const (x i) : MemLp (fun _ : Ω => x i) 2 P)
  · intro i hi t ω
    simp only [X, dite_eq_right hi]
  · filter_upwards [hZc] with ω hc
    intro i
    by_cases hi : i ∈ I
    · simpa only [X, dite_eq_left hi, Function.comp_def] using (continuous_apply (e ⟨i, hi⟩)).comp hc
    · simpa only [X, dite_eq_right hi] using (continuous_const : Continuous (fun _ : Time => x i))
  · filter_upwards [hZi] with ω hi
    intro i s t
    simpa only [hdrift] using hi (e i) s t
  · filter_upwards [hZe] with ω he
    intro i T
    simp only [hactive]
    simp_rw [dysonCutoffDrift_equiv]
    convert! he T (e i) using 1
    simp only [Equiv.symm_apply_apply]

omit [IsProbabilityMeasure P] in
/-- The actual joint natural filtration of a supplied Brownian family.
It is generated by every integer driver at every past time. -/
def BrownianFamily.jointNaturalFiltration {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) : Filtration Time mΩ :=
  Filtration.natural (fun t ω i => B i t ω) (fun t =>
    (Measurable.of_eval fun i => ((hB.1 i).2 t).mono (F.le t) le_rfl).stronglyMeasurable)

omit [IsProbabilityMeasure P] in
/-- The joint natural filtration is exactly the unaugmented past already
used in the project's definition of a strong solution. -/
theorem BrownianFamily.jointNaturalFiltration_eq_brownianPast
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B) (t : Time) :
    hB.jointNaturalFiltration t = brownianPast B t := by
  change (⨆ j, ⨆ (_ : j ≤ t), MeasurableSpace.comap (fun ω i => B i j ω) inferInstance) = _
  simp only [brownianPast, iSup_subtype']
  rfl

omit [IsProbabilityMeasure P] in
/-- The actual joint Brownian natural filtration lies in any common
filtration to which the supplied family is adapted. -/
theorem BrownianFamily.jointNaturalFiltration_le
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B) (t : Time) :
    hB.jointNaturalFiltration t ≤ F t := by
  change (⨆ j, ⨆ (_ : j ≤ t), MeasurableSpace.comap (fun ω i => B i j ω) inferInstance) ≤ F t
  refine iSup₂_le fun j hj => ?_
  have hm : @Measurable Ω (ℤ → ℝ) (F j) inferInstance (fun ω i => B i j ω) := by
    let : MeasurableSpace Ω := F j
    exact Measurable.of_eval fun i => (hB.1 i).2 j
  exact hm.comap_le.trans (F.mono hj)

omit [IsProbabilityMeasure P] in
/-- The same supplied family is Brownian for its actual joint natural
filtration; the common-past increment independence is inherited. -/
theorem BrownianFamily.on_jointNaturalFiltration
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B) :
    BrownianFamily P hB.jointNaturalFiltration B := by
  refine ⟨fun i => ⟨(hB.1 i).1, ?_⟩, hB.2.1, ?_⟩
  · have h (t : Time) : StronglyMeasurable[hB.jointNaturalFiltration t] (B i t) :=
      (continuous_apply i).comp_stronglyMeasurable (Filtration.stronglyAdapted_natural
        (fun t => (Measurable.of_eval fun i =>
          ((hB.1 i).2 t).mono (F.le t) le_rfl).stronglyMeasurable) t)
    exact fun t => (h t).measurable
  · intro s t hst
    exact indep_of_indep_of_le_left (hB.2.2 s t hst) (hB.jointNaturalFiltration_le s)

omit [IsProbabilityMeasure P] in
/-- The joint natural Brownian filtration lies in the project's augmented
right-continuous Brownian past. No completeness assumption is needed. -/
theorem BrownianFamily.jointNaturalFiltration_le_augmentedBrownianPast
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B) (t : Time) :
    hB.jointNaturalFiltration t ≤ augmentedBrownianPast P B t := by
  apply le_iInf
  intro u
  exact ((hB.jointNaturalFiltration.mono u.property.le).trans
    (by rw [hB.jointNaturalFiltration_eq_brownianPast]; exact le_sup_left))

/-- The finite cutoff equation has an actual continuous strong solution
for the given Brownian family and deterministic row. Picard is run in the
actual joint natural Brownian filtration, then adaptation is transported to
both the supplied common filtration and the exact `StrongFor` past. -/
theorem exists_dysonCutoff_strong {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) (I : Finset ℤ) (β δ : ℝ) (hδ : 0 < δ)
    (x : ℤ → ℝ) :
    ∃ X : Particles Ω,
      StrongFor P B X ∧
      (∀ i, StronglyAdapted F (X i)) ∧
      (∀ i t, MemLp (X i t) 2 P) ∧
      (∀ i, i ∉ I → ∀ t ω, X i t ω = x i) ∧
      (∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i : I, ∀ s t : ℝ,
        IntervalIntegrable (fun r => dysonCutoffDrift β δ
          (fun j : I => X j r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ (i : I) T, X i T ω = x i + B i T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ
          (fun j : I => X j r.toNNReal ω) i) := by
  obtain ⟨X, hXa, hX2, hpad, hXc, hXi, hXe⟩ :=
    exists_dysonCutoff_adapted hB.on_jointNaturalFiltration I β δ hδ x
  refine ⟨X, ?_, ?_, hX2, hpad, hXc, hXi, hXe⟩
  · intro i t
    exact ((hXa i t).measurable).mono
      (hB.jointNaturalFiltration_le_augmentedBrownianPast t) le_rfl
  · intro i t
    exact (hXa i t).mono (hB.jointNaturalFiltration_le t)

end
end InfiniteDyson
