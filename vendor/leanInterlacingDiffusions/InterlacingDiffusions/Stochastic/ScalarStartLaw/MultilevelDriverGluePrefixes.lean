module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPath
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! Lift original real-valued causal readouts to the strict-chamber
observations and to the whole continuous physical upper path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

/-- Local causal readouts of the original positions and both named
pushes, through every deterministic closed prefix. -/
def HasOriginalReflectedRowReadouts {Ω ι κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ : Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (X LP UP : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ) : Prop :=
  ∀ t, ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (κ → ℝ) t → Iic t → (ι → ℝ × ℝ × ℝ),
    Measurable F ∧ ∀ᵐ ω ∂μ, ∀ s : Iic t,
      (fun i => (X s.val ω i,LP s.val ω i,UP s.val ω i)) =
        F (reflectedRowHistory ξ (reflectedRowDriver B) Y t ω) s

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {I : Set ℝ}

local notation "L" => Fin (n+1) → ℝ
local notation "U" => Fin (n+2) → ℝ
local notation "ΩL" => ↥(interiorStrictChamber I (n+1))
local notation "ΩU" => ↥(interiorStrictChamber I (n+2))

/-- The whole lower history remains a true physical readout. The upper
typed observations can use the interior observation at every time, even
if the original upper row visits a terminal regular wall. -/
theorem typed_prefix_readouts_of_original
    (hI : IsOpen I) (zL : ΩL) (zU : ΩU) (ξ : Ω → ΩU)
    (B : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (X LP UP : ℝ≥0 → Ω → U) (Y : ℝ≥0 → Ω → L)
    (hInit : ∀ᵐ ω ∂μ, X 0 ω = (ξ ω).val)
    (hLower : ∀ᵐ ω ∂μ, ∀ s, Y s ω ∈ (interiorStrictChamber I (n+1) : Set L))
    (hRead : HasOriginalReflectedRowReadouts μ (fun ω => (ξ ω).val) B X LP UP Y) :
    ∀ t, ∃ f : (Iic t → ΩL) × (ΩU × (Iic t → U)) → (Iic t → ΩU),
      Measurable f ∧
      (fun ω => f ((fun s : Iic t => observationIn zL id (Y s.val ω)),
        observationIn zU id (X 0 ω),fun s : Iic t => reflectedRowDriver B s.val ω)) =ᵐ[μ]
        fun ω (s : Iic t) => observationIn zU id (X s.val ω) := by
  intro t
  obtain ⟨F,hF,he⟩ := hRead t
  let prepare (h : (Iic t → ΩL) × (ΩU × (Iic t → U))) :
      ReflectedRowHistory U U L t := (h.2.1.val,h.2.2,fun s => (h.1 s).val)
  have hPrepare : Measurable prepare :=
    (measurable_subtype_coe.comp measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk
        (Measurable.of_eval fun s => measurable_subtype_coe.comp
          ((measurable_pi_apply s).comp measurable_fst)))
  let f (h : (Iic t → ΩL) × (ΩU × (Iic t → U))) (s : Iic t) : ΩU :=
    observationIn zU id (fun i => (F (prepare h) s i).1)
  have hObs : Measurable (observationIn zU id) :=
    measurable_observationIn (isOpen_interiorStrictChamber hI (n+2)).measurableSet zU measurable_id
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro s
    apply hObs.comp
    exact Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s).comp (hF.comp hPrepare)))
  refine ⟨f,hf,?_⟩
  filter_upwards [hInit,hLower,he] with ω hi hl hFω
  have h0 : (observationIn zU id (X 0 ω)).val = (ξ ω).val :=
    (observationIn_coe_of_mem zU id _ (hi.symm ▸ (ξ ω).property)).trans hi
  have h1 : (fun s : Iic t => (observationIn zL id (Y s.val ω)).val) =
      fun s : Iic t => Y s.val ω :=
    funext fun s => observationIn_coe_of_mem zL id _ (hl s.val)
  funext s
  change observationIn zU id
    (fun i => (F ((observationIn zU id (X 0 ω)).val,
      (fun u : Iic t => reflectedRowDriver B u.val ω),
      fun u : Iic t => (observationIn zL id (Y u.val ω)).val) s i).1) =
      observationIn zU id (X s.val ω)
  rw [h0,h1]
  apply congrArg (observationIn zU id)
  exact funext fun i => congrArg Prod.fst (congrFun (hFω s).symm i)

/-- The same original prefix readouts give the entire physical upper path
from the continuous lower path, actual initial row and continuous driver. -/
theorem continuous_path_factor_of_original_readouts
    (ξ : Ω → ΩU) (B : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (X LP UP : ℝ≥0 → Ω → U) (Y : ℝ≥0 → Ω → L)
    (hXC : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hRead : HasOriginalReflectedRowReadouts μ (fun ω => (ξ ω).val) B X LP UP Y)
    (β : Ω → C(ℝ≥0,U)) (lower : Ω → C(ℝ≥0,L)) (upper : Ω → C(ℝ≥0,U))
    (hβ : ∀ᵐ ω ∂μ, ∀ t, β ω t = reflectedRowDriver B t ω)
    (hL : ∀ᵐ ω ∂μ, ∀ t, lower ω t = Y t ω)
    (hU : ∀ᵐ ω ∂μ, ∀ t, upper ω t = X t ω) :
    ∃ f : C(ℝ≥0,L) × (ΩU × C(ℝ≥0,U)) → C(ℝ≥0,U), Measurable f ∧
      (fun ω => f (lower ω,ξ ω,β ω)) =ᵐ[μ] upper := by
  have hp (t : ℝ≥0) : ∃ F : ReflectedRowHistory U U L t → Iic t → U,
      Measurable F ∧ ∀ᵐ ω ∂μ, ∀ s : Iic t,
        X s.val ω = F (reflectedRowHistory (fun v => (ξ v).val) (reflectedRowDriver B) Y t ω) s := by
    obtain ⟨G,hG,he⟩ := hRead t
    refine ⟨fun v s i => (G v s i).1,?_,?_⟩
    · exact Measurable.of_eval fun s => Measurable.of_eval fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp hG))
    · filter_upwards [he] with ω h s
      exact funext fun i => congrArg Prod.fst (congrFun (h s) i)
  obtain ⟨g,hg,he⟩ := exists_measurable_reflectedRow_continuousInputReadout μ
    (fun v => (ξ v).val) (reflectedRowDriver B) Y X hXC hp β lower hβ hL
  let prepare (z : C(ℝ≥0,L) × (ΩU × C(ℝ≥0,U))) :
      ReflectedRowContinuousHistory U U L := (z.2.1.val,z.2.2,z.1)
  have hPrepare : Measurable prepare :=
    (measurable_subtype_coe.comp measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk measurable_fst)
  refine ⟨g ∘ prepare,hg.comp hPrepare,?_⟩
  filter_upwards [he,hU] with ω h₀ h₁
  apply ContinuousMap.ext
  intro t
  exact (h₀ t).symm.trans (h₁ t).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
