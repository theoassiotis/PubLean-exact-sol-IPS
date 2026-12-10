module

public import InterlacingDiffusions.Stochastic.FixedWallScaleUniqueness
public import InterlacingDiffusions.Stochastic.ScalarOneWallFamily
public import InterlacingDiffusions.Stochastic.FellerOneWallChart

/-! Original-coordinate uniqueness and consistency across regular
one-wall charts, using natural scale on the common closed compact trace. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

namespace OneWallPrefixEquation

variable {σ b : ℝ → ℝ} {isLower : Bool} {wall : Ω → C(ℝ≥0,ℝ)} {τ : Ω → ℝ≥0}

def congrCoefficients
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ) (σ' b' : ℝ → ℝ)
    (hσ : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, σ (S.path t ω) = σ' (S.path t ω))
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, b (S.path t ω) = b' (S.path t ω)) :
    OneWallPrefixEquation P B hB ℱ hBa hind σ' b' isLower wall τ := by
  exact {
    S with
    noise_prefix := by
      filter_upwards [S.noise_prefix,hσ] with ω h₁ h₂ t ht
      exact (h₁ t ht).trans (h₂ t ht)
    drift_prefix := by
      filter_upwards [S.drift_prefix,hb] with ω h₁ h₂ t ht
      exact (h₁ t ht).trans (h₂ t ht)
  }

theorem congrCoefficients_path
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ) (σ' b' : ℝ → ℝ)
    (hσ : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, σ (S.path t ω) = σ' (S.path t ω))
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, b (S.path t ω) = b' (S.path t ω)) :
    (S.congrCoefficients σ' b' hσ hb).path = S.path := rfl

theorem congrCoefficients_push
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ) (σ' b' : ℝ → ℝ)
    (hσ : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, σ (S.path t ω) = σ' (S.path t ω))
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, b (S.path t ω) = b' (S.path t ω)) :
    (S.congrCoefficients σ' b' hσ hb).push = S.push := rfl

theorem path_push_consistent_of_regular_chart
    {a b : ℝ → ℝ} {w l u : ℝ} {θ : Ω → ℝ≥0}
    (S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (scalarConstantWall w) τ)
    (U : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (scalarConstantWall w) θ)
    (R : ScalarDiffusionRegularOn a b univ) (hw : w ∈ Icc l u)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (q · ω))
    (hτ : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ τ ω)
    (hθ : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ θ ω)
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, S.path t ω ∈ Icc l u)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, U.path t ω ∈ Icc l u)
    (hInit : S.path 0 =ᵐ[P] U.path 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      S.path t ω = U.path t ω ∧ S.push ω t = U.push ω t :=
  (S.restrictPrefix (boundedClosedExitTime q T) hτ).path_push_unique_on_regular_chart
    (U.restrictPrefix (boundedClosedExitTime q T) hθ) R hw hqa hqc hS hU hInit

end OneWallPrefixEquation

namespace CompactScalarOneWallSolution

variable {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ} {ξ : Ω → ℝ}
  (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)

def congrCoefficients (hInit : ∀ ω, ξ ω ∈ Icc l u)
    (σ' b' : ℝ → ℝ) (hσ : EqOn σ σ' (Icc l u)) (hb : EqOn b b' (Icc l u)) :
    CompactScalarOneWallSolution P B hB ℱ hBa hind σ' b' isLower l u ξ := by
  refine { S with prefix_equation := ?_ }
  intro T
  obtain ⟨U,hU,hP⟩ := S.prefix_equation T
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω,
      U.path t ω ∈ Icc l u := by
    rw [hU]
    filter_upwards [S.wall_bound] with ω hWall t ht
    have hX0 : S.path ω 0 ∈ Icc l u := by
      rw [S.initial]
      exact hInit ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous hX0 hWall ht
  exact ⟨U.congrCoefficients σ' b'
    (hRange.mono fun _ h t ht => hσ (h t ht)) (hRange.mono fun _ h t ht => hb (h t ht)),hU,hP⟩

end CompactScalarOneWallSolution

section Nested

variable {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {ξ : Ω → ℝ}

/-- Original-coordinate compact consistency for nested cutoffs from
possibly different chart exhaustions. -/
theorem compactScalarOneWall_cross_consistency_of_regular_chart
    {G : ScalarOneWallExhaustion I isLower wall} {n m : ℕ} (hnm : n ≤ m)
    (hOut : if isLower then E.cutoff n ≤ G.cutoff m else G.cutoff m ≤ E.cutoff n)
    (A : ScalarTwoRegularExtension a b (G.lower m) (G.upper m))
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (E.lower n) (E.upper n) ξ)
    (U : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (G.lower m) (G.upper m) ξ)
    (hξS : ∀ ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hξU : ∀ ω, ξ ω ∈ Icc (G.lower m) (G.upper m)) :
    ∀ᵐ ω ∂P, scalarOneWallClock E n (fun t ω => S.path ω t) ω ≤
        scalarOneWallClock G m (fun t ω => U.path ω t) ω ∧
      ∀ t ≤ scalarOneWallClock E n (fun t ω => S.path ω t) ω,
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => U.path ω t
  let q := halfLineSensor (!isLower) (E.cutoff n) X
  let r := halfLineSensor (!isLower) (G.cutoff m) Y
  let κ := scalarOneWallClock E n X
  let θ := scalarOneWallClock G m Y
  let T := scalarInteriorHorizon n
  let V := scalarInteriorHorizon m
  let g := fun t ω => min (q t ω) (r t ω)
  let η := boundedClosedExitTime g (min T V)
  let w := scalarConstantWall (Ω := Ω) wall
  let σ' (z : ℝ) := Real.sqrt (2 * A.diffusion z)
  have hNested : Icc (E.lower n) (E.upper n) ⊆ Icc (G.lower m) (G.upper m) := by
    cases isLower
    · exact Icc_subset_Icc hOut le_rfl
    · exact Icc_subset_Icc le_rfl hOut
  have hw : wall ∈ Icc (G.lower m) (G.upper m) := by
    cases isLower
    · exact ⟨(G.lower_lt_upper m).le,le_rfl⟩
    · exact ⟨le_rfl,(G.lower_lt_upper m).le⟩
  have hσ : EqOn (fun z => Real.sqrt (2 * a z)) σ' (Icc (G.lower m) (G.upper m)) := by
    intro z hz
    dsimp only [σ']
    rw [A.diffusion_eq hz]
  let S' := S.congrCoefficients hξS σ' A.drift (hσ.mono hNested) (A.drift_eq.symm.mono hNested)
  let U' := U.congrCoefficients hξU σ' A.drift hσ A.drift_eq.symm
  obtain ⟨J,hJ,hJp⟩ : ∃ J : OneWallPrefixEquation P B hB ℱ hBa hind σ' A.drift isLower w κ,
      J.path = X ∧ J.push = S.push := by cases isLower <;> exact S'.prefix_equation T
  obtain ⟨K,hK,hKp⟩ : ∃ K : OneWallPrefixEquation P B hB ℱ hBa hind σ' A.drift isLower w θ,
      K.path = Y ∧ K.push = U.push := by cases isLower <;> exact U'.prefix_equation V
  have hκ : κ = boundedClosedExitTime q T := scalarOneWallClock_eq_closedExit E n X
  have hθ : θ = boundedClosedExitTime r V := scalarOneWallClock_eq_closedExit G m Y
  have hη (ω : Ω) : η ω = min (κ ω) (θ ω) := by
    rw [hκ,hθ]
    exact boundedClosedExitTime_min_sensor_horizon q r T V ω
  have hηκ (ω : Ω) : η ω ≤ κ ω := (hη ω).trans_le (min_le_left _ _)
  have hηθ (ω : Ω) : η ω ≤ θ ω := (hη ω).trans_le (min_le_right _ _)
  have hqc (ω : Ω) : Continuous (q · ω) :=
    halfLineSensor_continuous (!isLower) (E.cutoff n) X ω (S.path ω).continuous
  have hrc (ω : Ω) : Continuous (r · ω) :=
    halfLineSensor_continuous (!isLower) (G.cutoff m) Y ω (U.path ω).continuous
  have hga : StronglyAdapted ℱ g := by
    have hqa := halfLineSensor_stronglyAdapted S.adapted (!isLower) (E.cutoff n)
    have hra := halfLineSensor_stronglyAdapted U.adapted (!isLower) (G.cutoff m)
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hJdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, J.path t ω ∈ Icc (G.lower m) (G.upper m) := by
    rw [hJ]
    filter_upwards [S.wall_bound] with ω hW t ht
    have h0 : X 0 ω ∈ Icc (E.lower n) (E.upper n) := by
      simpa only [X,S.initial] using hξS ω
    exact hNested (compactScalarOneWallExit_prefix_mem isLower _ _ (S.path ω).continuous h0 hW
      (ht.trans (hηκ ω)))
  have hKdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, K.path t ω ∈ Icc (G.lower m) (G.upper m) := by
    rw [hK]
    filter_upwards [U.wall_bound] with ω hW t ht
    have h0 : Y 0 ω ∈ Icc (G.lower m) (G.upper m) := by
      simpa only [Y,U.initial] using hξU ω
    exact compactScalarOneWallExit_prefix_mem isLower _ _ (U.path ω).continuous h0 hW (ht.trans (hηθ ω))
  have hInit : J.path 0 =ᵐ[P] K.path 0 := by
    rw [hJ,hK]
    exact Eventually.of_forall fun ω => (S.initial ω).trans (U.initial ω).symm
  have hAgree := J.path_push_consistent_of_regular_chart K A.regular hw g (min T V) hga
    (Eventually.of_forall fun ω => (hqc ω).min (hrc ω))
    (Eventually.of_forall hηκ) (Eventually.of_forall hηθ) hJdom hKdom hInit
  rw [hJ,hK,hJp,hKp] at hAgree
  filter_upwards [hAgree] with ω hAgree
  have hle : κ ω ≤ θ ω := by
    by_contra! hlt
    have hcap : κ ω ≤ V := by
      rw [hκ]
      exact (boundedClosedExitTime_le _ _ _).trans (scalarInteriorHorizon_monotone hnm)
    have htouch : r (θ ω) ω ≤ 0 := by
      have ht := hlt.trans_le hcap
      rw [hθ] at ht ⊢
      exact boundedClosedExitTime_touch r _ ω (hrc ω) ht
    have hBefore : 0 < q (θ ω) ω := boundedClosedExitTime_before q T ω _ (hκ ▸ hlt)
    have he : θ ω ≤ η ω := (le_min hlt.le le_rfl).trans_eq (hη ω).symm
    have hxy := (hAgree _ he).1
    have hproj : q (θ ω) ω ≤ r (θ ω) ω := by
      cases isLower
      · change X (θ ω) ω - E.cutoff n ≤ Y (θ ω) ω - G.cutoff m
        rw [hxy]
        exact sub_le_sub_left hOut _
      · change E.cutoff n - X (θ ω) ω ≤ G.cutoff m - Y (θ ω) ω
        rw [hxy]
        exact sub_le_sub_right hOut _
    exact not_le_of_gt hBefore (hproj.trans htouch)
  exact ⟨hle, fun t ht => hAgree t ((le_min ht (ht.trans hle)).trans_eq (hη ω).symm)⟩

theorem compactScalarOneWall_nested_consistency_of_regular_chart {n m : ℕ} (hnm : n ≤ m)
    (A : ScalarTwoRegularExtension a b (E.lower m) (E.upper m))
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (E.lower n) (E.upper n) ξ)
    (U : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      isLower (E.lower m) (E.upper m) ξ)
    (hξS : ∀ ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hξU : ∀ ω, ξ ω ∈ Icc (E.lower m) (E.upper m)) :
    ∀ᵐ ω ∂P, scalarOneWallClock E n (fun t ω => S.path ω t) ω ≤
        scalarOneWallClock E m (fun t ω => U.path ω t) ω ∧
      ∀ t ≤ scalarOneWallClock E n (fun t ω => S.path ω t) ω,
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t :=
  compactScalarOneWall_cross_consistency_of_regular_chart hnm (E.ordered n m hnm) A S U hξS hξU

end Nested
end InterlacingDiffusions.Stochastic
