module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarFixedWallScale
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallRestart

/-! Exact natural-scale transport of the physical compact one-wall
solution, including its actual artificial lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {A l u C c : ℝ}
  (R : ScalarDiffusionRegularOn a b univ)
  (M : ScalarWeakLaw.RegularScaleModel a b univ A C c)

local notation "p" => scalarScalePrimitive a b c 1

variable {isLower : Bool} {ξ : Ω → ℝ}

private theorem oneWallSensor_comp_strictMono (f : ℝ → ℝ) (hf : StrictMono f)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    halfLineSensor (!isLower) (if isLower then f u else f l) (fun r ω => f (X r ω)) t ω ≤ 0 ↔
      halfLineSensor (!isLower) (if isLower then u else l) X t ω ≤ 0 := by
  cases isLower
  · change f (X t ω) - f l ≤ 0 ↔ X t ω - l ≤ 0
    simp only [sub_nonpos,hf.le_iff_le]
  · change f u - f (X t ω) ≤ 0 ↔ u - X t ω ≤ 0
    simp only [sub_nonpos,hf.le_iff_le]

/-- Increasing coordinate changes preserve the first hit of the opposite
cutoff through the fixed horizon. -/
theorem compactScalarOneWallExit_comp_strictMono (f : ℝ → ℝ) (hf : StrictMono f)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    compactScalarOneWallExit isLower (f l) (f u) (fun t ω => f (X t ω)) T =
      compactScalarOneWallExit isLower l u X T := by
  funext ω
  simp only [compactScalarOneWallExit,halfLineExitClock,boundedClosedExitTime,
    oneWallSensor_comp_strictMono f hf]

/-- The uncapped one-wall clock is preserved by the same change. -/
theorem compactScalarOneWallLifetime_comp_strictMono (f : ℝ → ℝ) (hf : StrictMono f)
    (X : ℝ≥0 → Ω → ℝ) :
    compactScalarOneWallLifetime isLower (f l) (f u) (fun t ω => f (X t ω)) =
      compactScalarOneWallLifetime isLower l u X := by
  funext ω
  simp only [compactScalarOneWallLifetime,halfLineLifetime,oneWallSensor_comp_strictMono f hf]

include R in
set_option maxHeartbeats 800000 in
/-- The actual compact solution becomes a zero-drift compact solution
with the same cutoff and the original push multiplied by the wall's
positive scale derivative. -/
theorem exists_compactScalarOneWallScale
    (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hξ : ∀ ω, ξ ω ∈ Icc l u)
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun x => Real.sqrt (2*a x)) b isLower l u ξ) :
    ∃ Q : CompactScalarOneWallSolution P B hB ℱ hBa hind
      M.noise (fun _ => 0) isLower (p l) (p u) (p ∘ ξ),
      (∀ ω t, Q.path ω t = p (S.path ω t)) ∧
        compactScalarOneWallLifetime isLower (p l) (p u) (fun t ω => Q.path ω t) =
          compactScalarOneWallLifetime isLower l u (fun t ω => S.path ω t) := by
  obtain ⟨hp,hMono,hDeriv,hNoise,hDrift⟩ := fixedCompact_scaleCoefficients R M hAl huC
  let w := if isLower then l else u
  have hw : w ∈ Icc l u := by cases isLower <;> simp [w,hlu.le]
  let α : ℝ≥0 := (deriv p w).toNNReal
  let L (ω : Ω) := α • S.push ω
  have hL (ω : Ω) (t : ℝ≥0) : L ω t = deriv p w * S.push ω t := by
    change (α : ℝ) * S.push ω t = _
    rw [Real.coe_toNNReal _ (hDeriv w).le]
  let X (t : ℝ≥0) (ω : Ω) := p (S.path ω t)
  let Z (ω : Ω) : C(ℝ≥0,ℝ) := ⟨fun t => X t ω,hp.continuous.comp (S.path ω).continuous⟩
  have hClock (T : ℝ≥0) : compactScalarOneWallExit isLower (p l) (p u) X T =
      compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T :=
    compactScalarOneWallExit_comp_strictMono p hMono _ T
  have hLife : compactScalarOneWallLifetime isLower (p l) (p u) X =
      compactScalarOneWallLifetime isLower l u (fun t ω => S.path ω t) :=
    compactScalarOneWallLifetime_comp_strictMono p hMono _
  refine ⟨{
    path := Z
    push := L
    adapted := fun t => hp.continuous.comp_stronglyMeasurable (S.adapted t)
    initial := fun ω => congrArg p (S.initial ω)
    push_adapted := ?_
    push_continuous := fun ω => continuous_const.mul (S.push_continuous ω)
    push_zero := fun ω => by rw [hL,S.push_zero,mul_zero]
    wall_bound := ?_
    contact := ?_
    prefix_equation := ?_ },fun _ _ => rfl,hLife⟩
  · intro t
    change StronglyMeasurable[ℱ t] (fun ω => L ω t)
    simp_rw [hL]
    exact stronglyMeasurable_const.mul (S.push_adapted t)
  · filter_upwards [S.wall_bound] with ω h t
    cases isLower <;> exact hMono.monotone (h t)
  · filter_upwards [S.contact] with ω h
    change ∀ᵐ t ∂(α • S.push ω).measure,
      p (S.path ω t) = (if isLower then p l else p u)
    rw [StieltjesFunction.measure_smul]
    exact Measure.ae_smul_measure (h.mono fun _ ht => by
      rw [ht]
      cases isLower <;> rfl) α
  · intro T
    let X₀ (t : ℝ≥0) (ω : Ω) := S.path ω t
    let τ := compactScalarOneWallExit isLower l u X₀ T
    obtain ⟨V,hV,hVL⟩ := S.prefix_equation T
    have hMem : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, V.path t ω ∈ Icc l u := by
      filter_upwards [S.wall_bound] with ω h t ht
      rw [hV]
      have hStart : X₀ 0 ω ∈ Icc l u := by
        simpa only [X₀,S.initial] using hξ ω
      exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous hStart h ht
    have hWall : compactScalarOneWall isLower l u (Ω := Ω) = scalarConstantWall w := by
      cases isLower <;> rfl
    let V' : OneWallPrefixEquation P B hB ℱ hBa hind
        (fun x => Real.sqrt (2*a x)) b isLower (scalarConstantWall w) τ := hWall ▸ V
    have hV'p : V'.path = V.path := by
      generalize hWall = h
      cases h
      rfl
    have hV'L : V'.push = V.push := by
      generalize hWall = h
      cases h
      rfl
    obtain ⟨U,hU,hUL⟩ := V'.exists_fixedWall_C2_transform _ hp
      (hMono.monotone.monotoneOn _) hw (hDeriv w).le (hV'p.symm ▸ hMem)
      M.noise (fun _ => 0) hNoise hDrift
    have hWall' : scalarConstantWall (p w) (Ω := Ω) =
        compactScalarOneWall isLower (p l) (p u) := by cases isLower <;> rfl
    have hPath : U.path = X := by rw [hU,hV'p,hV]
    have hPush : U.push = L := by
      funext ω
      ext t
      rw [hUL,hV'L,hVL,hL]
    change ∃ U : OneWallPrefixEquation P B hB ℱ hBa hind
      M.noise (fun _ => 0) isLower (compactScalarOneWall isLower (p l) (p u))
      (compactScalarOneWallExit isLower (p l) (p u) X T), U.path = X ∧ U.push = L
    rw [hClock,← hWall']
    exact ⟨U,hPath,hPush⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
