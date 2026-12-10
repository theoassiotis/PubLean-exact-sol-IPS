module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasCondDistrib

/-! Translate probabilities from the supplied space to the joint
positions, regulators and drivers, without changing any of their
observable laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω E A D : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace A] [MeasurableSpace D]

/-- Push a conditional distribution to a law whose two readouts equal
the original observations almost surely. -/
theorem hasCondDistrib_map_of_readouts (μ : Measure Ω) (bundle : Ω → E)
    (hBundle : Measurable bundle)
    (readA : E → A) (hA : Measurable readA) (readD : E → D) (hD : Measurable readD)
    (a : Ω → A) (d : Ω → D)
    (ha : readA ∘ bundle =ᵐ[μ] a) (hd : readD ∘ bundle =ᵐ[μ] d)
    (κ : Kernel A D) (hLaw : HasCondDistrib d a κ μ) :
    HasCondDistrib readD readA κ (μ.map bundle) := by
  have hEq : ((fun z => (readA z,readD z)) ∘ bundle) =ᵐ[μ] fun ω => (a ω,d ω) :=
    ha.prodMk hd
  refine ⟨(hA.prodMk hD).aemeasurable,?_⟩
  rw [Measure.map_map (hA.prodMk hD) hBundle,Measure.map_map hA hBundle,
    Measure.map_congr hEq,hLaw.map_eq,Measure.map_congr ha]

/-- Pull the exact conditional kernel of a bundled law back to the
matching observations on the original probability space. -/
theorem hasCondDistrib_of_map_readouts (μ : Measure Ω) (bundle : Ω → E)
    (hBundle : Measurable bundle)
    (readA : E → A) (hA : Measurable readA) (readD : E → D) (hD : Measurable readD)
    (a : Ω → A) (d : Ω → D)
    (ha : readA ∘ bundle =ᵐ[μ] a) (hd : readD ∘ bundle =ᵐ[μ] d)
    (κ : Kernel A D) (hLaw : HasCondDistrib readD readA κ (μ.map bundle)) :
    HasCondDistrib d a κ μ := by
  have hEq : ((fun z => (readA z,readD z)) ∘ bundle) =ᵐ[μ] fun ω => (a ω,d ω) :=
    ha.prodMk hd
  refine ⟨((hA.prodMk hD).comp hBundle).aemeasurable.congr hEq,?_⟩
  have he := hLaw.map_eq
  rwa [Measure.map_map (hA.prodMk hD) hBundle,Measure.map_map hA hBundle,
      Measure.map_congr hEq,Measure.map_congr ha] at he

/-- Independence of two actual observations is preserved on the
pushforward law of their measurable bundle. -/
theorem indepFun_map_of_readouts (μ : Measure Ω) [IsFiniteMeasure μ]
    (bundle : Ω → E) (hBundle : Measurable bundle)
    (readA : E → A) (hA : Measurable readA) (readD : E → D) (hD : Measurable readD)
    (a : Ω → A) (d : Ω → D)
    (ha : readA ∘ bundle =ᵐ[μ] a) (hd : readD ∘ bundle =ᵐ[μ] d)
    (hInd : IndepFun a d μ) : IndepFun readA readD (μ.map bundle) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hD.aemeasurable).mpr
  have hEq : ((fun z => (readA z,readD z)) ∘ bundle) =ᵐ[μ] fun ω => (a ω,d ω) :=
    ha.prodMk hd
  rw [Measure.map_map (hA.prodMk hD) hBundle,Measure.map_map hA hBundle,Measure.map_map hD hBundle,
    Measure.map_congr hEq,Measure.map_congr ha,Measure.map_congr hd]
  exact hInd.map_prod_eq_prod_map_map ((hA.comp hBundle).aemeasurable.congr ha)
    ((hD.comp hBundle).aemeasurable.congr hd)

/-- Mutual independence of finitely many coordinate paths is preserved
on the pushforward law of their measurable bundle. -/
theorem iIndepFun_map_of_readouts {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bundle : Ω → E) (hBundle : Measurable bundle)
    (read : ι → E → D) (hRead : ∀ i, Measurable (read i))
    (a : ι → Ω → D) (ha : ∀ i, read i ∘ bundle =ᵐ[μ] a i)
    (hInd : iIndepFun a μ) : iIndepFun read (μ.map bundle) := by
  let : IsProbabilityMeasure (μ.map bundle) :=
    (Measure.isProbabilityMeasure_map_iff hBundle.aemeasurable).mpr inferInstance
  have hOriginal (i : ι) : AEMeasurable (a i) μ :=
    ((hRead i).comp hBundle).aemeasurable.congr (ha i)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hRead i).aemeasurable)).mpr
  have hEq : ((fun z i => read i z) ∘ bundle) =ᵐ[μ] fun ω i => a i ω := by
    filter_upwards [ae_all_iff.mpr ha] with ω h
    exact funext h
  calc
    (μ.map bundle).map (fun z i => read i z) = μ.map (fun ω i => a i ω) := by
      rw [Measure.map_map (Measurable.of_eval hRead) hBundle,Measure.map_congr hEq]
    _ = Measure.pi (fun i => μ.map (a i)) := hInd.map_fun_eq_pi_map hOriginal
    _ = Measure.pi (fun i => (μ.map bundle).map (read i)) := by
      congr 1
      funext i
      rw [Measure.map_map (hRead i) hBundle,Measure.map_congr (ha i)]

/-- Read the entire typed upper history from the physical history when
the posterior evaluates its kernel only at the final typed state. -/
theorem hasCondDistrib_observed_history_of_physical
    (μ : Measure Ω) [SFinite μ] (t : ℝ≥0) (X : ℝ≥0 → Ω → E) (Y : Ω → D)
    (read : E → A) (hRead : Measurable read) (κ : Kernel A D) [IsSFiniteKernel κ]
    (h : HasCondDistrib Y (fun ω (s : Iic t) => X s.val ω)
      ((κ.comap read hRead).comap (fun p : Iic t → E => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ) :
    HasCondDistrib Y (fun ω (s : Iic t) => read (X s.val ω))
      (κ.comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  let obs (p : Iic t → E) (s : Iic t) := read (p s)
  have hObs : Measurable obs := Measurable.of_eval fun s => hRead.comp (measurable_pi_apply s)
  have h' : HasCondDistrib Y (fun ω (s : Iic t) => X s.val ω)
      ((κ.comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)).comap obs hObs) μ := by
    simpa only [← Kernel.comap_comp_right,Function.comp_def,obs] using h
  exact h'.comp_right

/-- Also read the lower state through a measurable left inverse when
the physical lower posterior is the pushforward of the typed link. -/
theorem hasCondDistrib_read_both_of_physical {V : Type*} [MeasurableSpace V]
    (μ : Measure Ω) [SFinite μ] (t : ℝ≥0) (X : ℝ≥0 → Ω → E) (Y : Ω → V)
    (read : E → A) (hRead : Measurable read)
    (forget : D → V) (hForget : Measurable forget)
    (lift : V → D) (hLift : Measurable lift) (hLeft : LeftInverse lift forget)
    (κ : Kernel A D) [IsSFiniteKernel κ]
    (h : HasCondDistrib Y (fun ω (s : Iic t) => X s.val ω)
      (((κ.map forget).comap read hRead).comap (fun p : Iic t → E => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    HasCondDistrib (lift ∘ Y) (fun ω (s : Iic t) => read (X s.val ω))
      (κ.comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  have h' := (hasCondDistrib_observed_history_of_physical μ t X Y read hRead (κ.map forget) h).comp_left hLift
  rwa [← Kernel.comap_map_comm,← Kernel.map_comp_right _ hForget hLift,
    show lift ∘ forget = id from funext hLeft, Kernel.map_id] at h'

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- A natural Markov process has the chronological finite-dimensional
laws of its own time-zero marginal. -/
theorem hasMarkovFiniteDimensionalLaws_of_natural_markov (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (K : MarkovTransitionFamily A) (hMarkov : HasNaturalMarkovProperty μ X hX K) :
    HasMarkovFiniteDimensionalLaws μ X (μ.map (X 0)) K :=
  hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ K (Filtration.natural X hX) X
    (fun t => (Filtration.stronglyAdapted_natural hX t).measurable) rfl
    (natural_markov_future_law μ K X hX hMarkov)

omit [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] in
private theorem identDistrib_of_map_readouts (μ : Measure Ω)
    (bundle : Ω → E) (hBundle : Measurable bundle)
    (read : ℝ≥0 → E → A) (hRead : ∀ t, Measurable (read t))
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (he : ∀ᵐ ω ∂μ, ∀ t, read t (bundle ω) = X t ω) :
    IdentDistrib (fun z t => read t z) (fun ω t => X t ω) (μ.map bundle) μ := by
  have hR : Measurable (fun z t => read t z) := Measurable.of_eval hRead
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval hX
  refine ⟨hR.aemeasurable,hXm.aemeasurable,?_⟩
  rw [Measure.map_map hR hBundle]
  exact Measure.map_congr (he.mono fun _ h => funext h)

/-- The natural Markov law of a physical row passes to observations
of its continuous path law on the same transition family. -/
theorem hasNaturalMarkovProperty_map_of_readouts (μ : Measure Ω) [IsFiniteMeasure μ]
    (bundle : Ω → E) (hBundle : Measurable bundle)
    (read : ℝ≥0 → E → A) (hRead : ∀ t, StronglyMeasurable (read t))
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (he : ∀ᵐ ω ∂μ, ∀ t, read t (bundle ω) = X t ω)
    (K : MarkovTransitionFamily A) (hMarkov : HasNaturalMarkovProperty μ X hX K) :
    HasNaturalMarkovProperty (μ.map bundle) read hRead K :=
  hasNaturalMarkovProperty_of_identDistrib hRead hX
    (identDistrib_of_map_readouts μ bundle hBundle read (fun t => (hRead t).measurable)
      X (fun t => (hX t).measurable) he) hMarkov

/-- Return a bundled natural Markov law to the actual physical
observations on the original probability space. -/
theorem hasNaturalMarkovProperty_of_map_readouts (μ : Measure Ω) [IsFiniteMeasure μ]
    (bundle : Ω → E) (hBundle : Measurable bundle)
    (read : ℝ≥0 → E → A) (hRead : ∀ t, StronglyMeasurable (read t))
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (he : ∀ᵐ ω ∂μ, ∀ t, read t (bundle ω) = X t ω)
    (K : MarkovTransitionFamily A)
    (hMarkov : HasNaturalMarkovProperty (μ.map bundle) read hRead K) :
    HasNaturalMarkovProperty μ X hX K :=
  hasNaturalMarkovProperty_of_identDistrib hX hRead
    (identDistrib_of_map_readouts μ bundle hBundle read (fun t => (hRead t).measurable)
      X (fun t => (hX t).measurable) he).symm hMarkov

end InterlacingDiffusions.Stochastic.ScalarStartLaw
