module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonDoob
public import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! Transfer finite-horizon natural Markov laws to the canonical all-time
path law. The bounded-test property is recovered in the full real-time
natural filtration by the existing finite-cylinder closure. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E A : Type*} [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]

/-- A horizon pushforward determines the restricted terminal law of any
finite observation cylinder lying in that horizon. The identified
observations need only agree almost surely at each deterministic time. -/
theorem map_restrict_markovCylinder_of_horizon_law
    {ν : Measure C(ℝ≥0, E)} {Q : Measure Ω}
    {n : ℕ} {F : Ω → Segment E n}
    (hF : Measurable F) (hν : ν.map (restrict n) = Q.map F)
    (φ : E → A) (hφ : Measurable φ)
    (W : ℝ≥0 → Ω → A)
    (hEq : ∀ r, ∀ hr : r ≤ (n : ℝ≥0),
      (fun ω => φ (F ω ⟨r,hr⟩)) =ᵐ[Q] W r)
    (ts : List ℝ≥0) (hTs : ∀ r ∈ ts, r ≤ (n : ℝ≥0))
    (U : ℝ≥0 → Set A) (hU : ∀ r, MeasurableSet (U r))
    (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
    let X (r : ℝ≥0) (f : C(ℝ≥0, E)) := φ (f r)
    (ν.restrict (markovCylinder X ts U)).map (X t) =
      (Q.restrict (markovCylinder W ts U)).map (W t) := by
  classical
  intro X
  let rAt (r : ℝ≥0) : Iic (n : ℝ≥0) := ⟨min r n,min_le_right _ _⟩
  let eval (r : ℝ≥0) (f : Segment E n) := φ (f (rAt r))
  let C := markovCylinder eval ts U
  have hEval (r : ℝ≥0) : Measurable (eval r) :=
    hφ.comp (ContinuousMap.measurable_eval (rAt r))
  have hC := measurableSet_markovCylinder eval hEval ts U hU
  have hAt {r : ℝ≥0} (hr : r ≤ (n : ℝ≥0)) : rAt r = ⟨r,hr⟩ :=
    Subtype.ext (min_eq_left hr)
  have hEvalGlobal {r : ℝ≥0} (hr : r ≤ (n : ℝ≥0)) (f : C(ℝ≥0, E)) :
      eval r (restrict n f) = X r f := by
    simp only [eval,hAt hr,restrict_apply,X]
  have hPreX : (restrict (E := E) n) ⁻¹' C = markovCylinder X ts U := by
    ext f
    change (∀ r ∈ ts, eval r (restrict n f) ∈ U r) ↔ ∀ r ∈ ts, X r f ∈ U r
    exact ⟨fun h r hr => hEvalGlobal (hTs r hr) f ▸ h r hr,
      fun h r hr => (hEvalGlobal (hTs r hr) f).symm ▸ h r hr⟩
  have hEqEval (r : ℝ≥0) (hr : r ≤ (n : ℝ≥0)) : (eval r ∘ F) =ᵐ[Q] W r := by
    simpa only [Function.comp_def,eval,hAt hr] using hEq r hr
  have hAll : ∀ᵐ ω ∂Q, ∀ r ∈ ts.toFinset, eval r (F ω) = W r ω :=
    (ts.toFinset.eventually_all).mpr fun r hr => hEqEval r (hTs r (List.mem_toFinset.mp hr))
  have hPreQ : (F ⁻¹' C) =ᵐ[Q] markovCylinder W ts U := by
    filter_upwards [hAll] with ω h
    apply propext
    change (∀ r ∈ ts, eval r (F ω) ∈ U r) ↔ ∀ r ∈ ts, W r ω ∈ U r
    exact ⟨fun H r hr => h r (List.mem_toFinset.mpr hr) ▸ H r hr,
      fun H r hr => (h r (List.mem_toFinset.mpr hr)).symm ▸ H r hr⟩
  calc
    (ν.restrict (markovCylinder X ts U)).map (X t) =
        ((ν.map (restrict n)).restrict C).map (eval t) := by
      rw [Measure.restrict_map (measurable_restrict n) hC,
        Measure.map_map (hEval t) (measurable_restrict n),hPreX]
      have hComp : eval t ∘ restrict n = X t := funext (hEvalGlobal ht)
      rw [hComp]
    _ = ((Q.map F).restrict C).map (eval t) := by rw [hν]
    _ = (Q.restrict (markovCylinder W ts U)).map (W t) := by
      rw [Measure.restrict_map hF hC,Measure.map_map (hEval t) hF,Measure.restrict_congr_set hPreQ]
      exact Measure.map_congr (ae_restrict_of_ae (hEqEval t ht))

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- A single canonical path law inherits the full natural Markov property
when each consistent horizon law has the given transitions within that
horizon. Only the actual finite-horizon restrictions are used. -/
theorem hasNaturalMarkovProperty_of_horizon_laws
    (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (F : ∀ n : ℕ, Ω → Segment E n)
    (hF : ∀ n, Measurable (F n))
    (hν : ∀ n, ν.map (restrict n) = (Q n).map (F n))
    (φ : E → A) (hφ : Measurable φ)
    (hX : ∀ t : ℝ≥0, StronglyMeasurable (fun f : C(ℝ≥0, E) => φ (f t)))
    (W : ℕ → ℝ≥0 → Ω → A) (hW : ∀ n t, StronglyMeasurable (W n t))
    (hEq : ∀ (n : ℕ) r, ∀ hr : r ≤ (n : ℝ≥0),
      (fun ω => φ (F n ω ⟨r,hr⟩)) =ᵐ[Q n] W n r)
    (P : MarkovTransitionFamily A)
    (M : ℕ → MarkovTransitionFamily A)
    (hK : ∀ (n : ℕ) s t, s ≤ t → t ≤ (n : ℝ≥0) → (M n).kernel s t = P.kernel s t)
    (hMarkov : ∀ n, HasNaturalMarkovProperty (Q n) (W n) (hW n) (M n)) :
    HasNaturalMarkovProperty ν (fun t f => φ (f t)) hX P := by
  apply hasNaturalMarkovProperty_of_finite_future_laws ν _ hX P
  intro ts _ s t hTs hst U hU
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have hTs' : ∀ r ∈ ts, r ≤ (n : ℝ≥0) := fun r hr => (hTs r hr).trans (hst.trans hn)
  have htLaw := map_restrict_markovCylinder_of_horizon_law (hF n) (hν n) φ hφ (W n)
    (hEq n) ts hTs' U hU t hn
  have hsLaw := map_restrict_markovCylinder_of_horizon_law (hF n) (hν n) φ hφ (W n)
    (hEq n) ts hTs' U hU s (hst.trans hn)
  let Past := Filtration.natural (W n) (hW n)
  have hC : MeasurableSet[Past s] (markovCylinder (W n) ts U) := by
    let m : MeasurableSpace Ω := Past s
    let clamped (r : ℝ≥0) := W n (min r s)
    have hcl (r : ℝ≥0) : Measurable[m] (clamped r) :=
      ((Filtration.stronglyAdapted_natural (hW n) (min r s)).measurable).mono
        (Past.mono (min_le_right _ _)) le_rfl
    have hE : markovCylinder (W n) ts U = markovCylinder clamped ts U := by
      ext ω
      change (∀ r ∈ ts,W n r ω ∈ U r) ↔ ∀ r ∈ ts, W n (min r s) ω ∈ U r
      have hEval (r : ℝ≥0) (hr : r ∈ ts) : W n (min r s) ω = W n r ω :=
        congrArg (fun u => W n u ω) (min_eq_left (hTs r hr))
      exact ⟨fun h r hr => (hEval r hr).symm ▸ h r hr,fun h r hr => hEval r hr ▸ h r hr⟩
    rw [hE]
    exact @measurableSet_markovCylinder Ω A m _ clamped hcl ts U hU
  have hLaw := natural_markov_future_law (Q n) (M n) (W n) (hW n) (hMarkov n) s t hst _ hC
  rw [hK n s t hst hn] at hLaw
  exact htLaw.trans (hLaw.trans (congrArg (fun v => P.kernel s t ∘ₘ v) hsLaw.symm))

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
