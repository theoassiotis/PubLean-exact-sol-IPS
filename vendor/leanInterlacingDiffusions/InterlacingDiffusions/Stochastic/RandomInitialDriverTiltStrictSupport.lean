module

public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
public import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! A continuous process on a compact horizon has all-time open-state support
determined by its dense evaluations. The uniform distance to the boundary
detects a path which touches that boundary between observation times. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem continuous_mem_open_iff_dense_positive_gap {T E : Type*}
    [TopologicalSpace T] [CompactSpace T] [Nonempty T] [PseudoMetricSpace E]
    (d : ℕ → T) (hd : DenseRange d) {S : Set E} (hS : IsOpen S) (hSc : Sᶜ.Nonempty)
    (f : T → E) (hf : Continuous f) :
    (∀ t, f t ∈ S) ↔ ∃ n : ℕ, ∀ k, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (f (d k)) Sᶜ := by
  let g (t : T) := Metric.infDist (f t) Sᶜ
  have hg : Continuous g := (Metric.continuous_infDist_pt Sᶜ).comp hf
  have hPos (t : T) : f t ∈ S ↔ 0 < g t := by
    simpa only [g,mem_compl_iff,not_not] using (hS.isClosed_compl.notMem_iff_infDist_pos hSc :
      f t ∉ Sᶜ ↔ 0 < Metric.infDist (f t) Sᶜ)
  constructor
  · intro hAll
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hPos t).mp (hAll t))
    exact ⟨n, fun k => hn.le.trans (ht (mem_univ (d k)))⟩
  · rintro ⟨n, hn⟩ t
    let C : Set T := {p | 1 / (↑n + 1 : ℝ) ≤ g p}
    have hC : IsClosed C := isClosed_le continuous_const hg
    have hdC : range d ⊆ C := by
      rintro _ ⟨k,rfl⟩
      exact hn k
    have htC : t ∈ C := closure_minimal hdC hC (hd t)
    have hε : 0 < 1 / (↑n + 1 : ℝ) := one_div_pos.mpr (by positivity)
    exact (hPos t).mpr (hε.trans_le htC)

private theorem measurableSet_dense_positive_gap {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k)) (S : Set E) :
    MeasurableSet {ω | ∃ n : ℕ, ∀ k, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (X k ω) Sᶜ} := by
  have he : {ω | ∃ n : ℕ, ∀ k, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (X k ω) Sᶜ} =
      ⋃ n : ℕ, ⋂ k : ℕ, {ω | 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (X k ω) Sᶜ} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => measurableSet_le
    measurable_const ((Metric.continuous_infDist_pt Sᶜ).measurable.comp (hX k))

/-- The event that a continuous path stays in an open set is measurable
using the countable dense observations of a compact horizon. -/
theorem measurableSet_forall_mem_open_of_continuous_paths {Ω T E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace T] [CompactSpace T] [Nonempty T] [SeparableSpace T]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (X : T → Ω → E) (hX : ∀ t, Measurable (X t))
    (hCont : ∀ ω, Continuous (fun t => X t ω)) {S : Set E} (hS : IsOpen S) :
    MeasurableSet {ω | ∀ t, X t ω ∈ S} := by
  rcases Sᶜ.eq_empty_or_nonempty with hSc | hSc
  · have hAll : S = univ := by
      simpa only [compl_compl,compl_empty] using congrArg (fun U : Set E => Uᶜ) hSc
    simp [hAll]
  obtain ⟨d, hd⟩ := exists_dense_seq T
  convert measurableSet_dense_positive_gap (fun k => X (d k)) (fun k => hX (d k)) S using 1
  ext ω
  exact continuous_mem_open_iff_dense_positive_gap d hd hS hSc (fun t => X t ω) (hCont ω)

/-- Equal law of a dense evaluation sequence transfers almost-sure
all-time membership of continuous paths in an open set on a compact time
domain. The uniform gap detects isolated boundary contacts. -/
theorem ae_forall_mem_open_of_dense_evaluation_law {Ω Ω' T E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (Q : Measure Ω') (X : T → Ω → E) (Y : T → Ω' → E)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (d : ℕ → T) (hd : DenseRange d)
    (hLaw : P.map (fun ω k => X (d k) ω) = Q.map (fun ω k => Y (d k) ω))
    {S : Set E} (hS : IsOpen S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  rcases Sᶜ.eq_empty_or_nonempty with hSc | hSc
  · have hAll : S = univ := by
      simpa only [compl_compl,compl_empty] using congrArg (fun U : Set E => Uᶜ) hSc
    simp [hAll]
  let good : Set (ℕ → E) := {z | ∃ n : ℕ, ∀ k, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (z k) Sᶜ}
  have hGood : MeasurableSet good :=
    measurableSet_dense_positive_gap (fun k (z : ℕ → E) => z k) measurable_pi_apply S
  have hYm : Measurable (fun ω k => Y (d k) ω) := Measurable.of_eval fun k => hY (d k)
  have hXm : Measurable (fun ω k => X (d k) ω) := Measurable.of_eval fun k => hX (d k)
  have hQ : ∀ᵐ z ∂Q.map (fun ω k => Y (d k) ω), z ∈ good := by
    apply (ae_map_iff hYm.aemeasurable hGood).mpr
    filter_upwards [hYC,hYS] with ω hc hs
    exact (continuous_mem_open_iff_dense_positive_gap d hd hS hSc (fun t => Y t ω) hc).mp hs
  have hP : ∀ᵐ ω ∂P, (fun k => X (d k) ω) ∈ good :=
    (ae_map_iff hXm.aemeasurable hGood).mp (hLaw ▸ hQ)
  filter_upwards [hXC,hP] with ω hc hs
  exact (continuous_mem_open_iff_dense_positive_gap d hd hS hSc (fun t => X t ω) hc).mpr hs

/-- Finite-dimensional laws on a separable compact horizon determine
all-time open-state support for continuous versions on two probability bases. -/
theorem ae_forall_mem_open_of_finite_evaluation_laws {Ω Ω' T E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    [SeparableSpace T] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure Q]
    (X : T → Ω → E) (Y : T → Ω' → E)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hFDD : ∀ I : Finset T,
      P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)))
    {S : Set E} (hS : IsOpen S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  obtain ⟨d, hd⟩ := exists_dense_seq T
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval hX
  have hYm : Measurable (fun ω t => Y t ω) := Measurable.of_eval hY
  have hL₀ := isProjectiveLimit_map (P := P) hXm.aemeasurable
  have hL₁ := isProjectiveLimit_map (P := Q) hYm.aemeasurable
  have hL : P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
    have hF : IsProjectiveLimit (P.map (fun ω t => X t ω))
        (fun I => Q.map (fun ω => I.restrict (Y · ω))) :=
      fun I => (hL₀ I).trans (hFDD I)
    exact hF.unique hL₁
  let restrictDense (z : T → E) (k : ℕ) := z (d k)
  have hD : Measurable restrictDense := Measurable.of_eval fun k => measurable_pi_apply (d k)
  apply ae_forall_mem_open_of_dense_evaluation_law P Q X Y hX hY hXC hYC d hd _ hS hYS
  change P.map (restrictDense ∘ fun ω t => X t ω) = Q.map (restrictDense ∘ fun ω t => Y t ω)
  rw [← Measure.map_map hD hXm, ← Measure.map_map hD hYm, hL]

private theorem markovCylinder_eq_finset_box {Ξ A : Type*} (Z : ℝ≥0 → Ξ → A)
    (I : Finset ℝ≥0) (U : I → Set A) (V : ℝ≥0 → Set A)
    (hV : ∀ r : I, V r = U r) :
    (fun ω => I.restrict (Z · ω)) ⁻¹' (univ.pi U) = markovCylinder Z (I.sort (· ≤ ·)) V := by
  ext ω
  simp only [mem_preimage,mem_univ_pi,Finset.restrict_def,markovCylinder,mem_ofPred_eq,
    Finset.mem_sort]
  constructor
  · intro h r hr
    exact (hV ⟨r,hr⟩).symm ▸ h ⟨r,hr⟩
  · intro h r
    exact hV r ▸ h r r.property

/-- The same initial measure and Markov transition family give equality
of all finite-dimensional laws on two sample spaces. -/
theorem map_finset_eq_of_common_markov_finite_laws {Ω Ω' A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → A) (Y : ℝ≥0 → Ω' → A)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (ν : Measure A) (K : MarkovTransitionFamily A)
    (hPX : HasMarkovFiniteDimensionalLaws P X ν K)
    (hQY : HasMarkovFiniteDimensionalLaws Q Y ν K) (I : Finset ℝ≥0) :
    P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)) := by
  classical
  let ts := I.sort (· ≤ ·)
  let t := I.sup id
  have hts : ts.Pairwise (· ≤ ·) := I.pairwise_sort _
  have hBefore (r : ℝ≥0) (hr : r ∈ ts) : r ≤ t :=
    Finset.le_sup (f := id) (by simpa only [ts,Finset.mem_sort] using hr)
  have hXR : Measurable (fun ω => I.restrict (X · ω)) := Measurable.of_eval fun r => hX r
  have hYR : Measurable (fun ω => I.restrict (Y · ω)) := Measurable.of_eval fun r => hY r
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · intro box hbox
    obtain ⟨U,hU,rfl⟩ := hbox
    have hUm (r : I) : MeasurableSet (U r) := hU r (mem_univ r)
    let V (r : ℝ≥0) : Set A := if hr : r ∈ I then U ⟨r,hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ I
      · simpa only [V,dite_eq_left hr] using hUm ⟨r,hr⟩
      · simp only [V,dite_eq_right hr,MeasurableSet.univ]
    have hV (r : I) : V r = U r := by simp only [V,dite_eq_left r.property]
    rw [Measure.map_apply hXR (MeasurableSet.univ_pi hUm),
      Measure.map_apply hYR (MeasurableSet.univ_pi hUm), markovCylinder_eq_finset_box X I U V hV,
      markovCylinder_eq_finset_box Y I U V hV]
    have he := (hPX ts hts t hBefore V hVm).trans (hQY ts hts t hBefore V hVm).symm
    have hMass := congrArg (fun μ : Measure A => μ univ) he
    have hmX (r : ℝ≥0) := hX r
    have hmY (r : ℝ≥0) := hY r
    change ((P.restrict (markovCylinder X ts V)).map (X t)) univ =
      ((Q.restrict (markovCylinder Y ts V)).map (Y t)) univ at hMass
    simpa only [Measure.map_apply (hmX t) MeasurableSet.univ, Measure.map_apply (hmY t) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] using hMass
  · simp only [Measure.map_apply hXR MeasurableSet.univ, Measure.map_apply hYR MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- For probability laws, a common initial law and natural Markov kernel
determine the full path evaluation law. -/
theorem path_map_eq_of_common_natural_markov {Ω Ω' A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → A) (Y : ℝ≥0 → Ω' → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t))
    (K : MarkovTransitionFamily A)
    (hPX : HasNaturalMarkovProperty P X hX K) (hQY : HasNaturalMarkovProperty Q Y hY K)
    (hStart : P.map (X 0) = Q.map (Y 0)) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  let ν := P.map (X 0)
  have hXF : HasMarkovFiniteDimensionalLaws P X ν K :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event P ν K (Filtration.natural X hX) X
      (fun t => (Filtration.stronglyAdapted_natural hX t).measurable) rfl
      (natural_markov_future_law P K X hX hPX)
  have hYF : HasMarkovFiniteDimensionalLaws Q Y ν K :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event Q ν K (Filtration.natural Y hY) Y
      (fun t => (Filtration.stronglyAdapted_natural hY t).measurable) hStart.symm
      (natural_markov_future_law Q K Y hY hQY)
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval fun t => (hX t).measurable
  have hYm : Measurable (fun ω t => Y t ω) := Measurable.of_eval fun t => (hY t).measurable
  have hProjY := isProjectiveLimit_map (P := Q) hYm.aemeasurable
  have hProjX := isProjectiveLimit_map (P := P) hXm.aemeasurable
  have hF : IsProjectiveLimit (P.map (fun ω t => X t ω))
      (fun I => Q.map (fun ω => I.restrict (Y · ω))) := fun I =>
    (hProjX I).trans (map_finset_eq_of_common_markov_finite_laws P Q X Y
      (fun t => (hX t).measurable) (fun t => (hY t).measurable) ν K hXF hYF I)
  exact hF.unique hProjY

/-- Transfer all-time strict membership from a continuous reference
Markov path to a continuous physical version of the same Markov law.
The physical readout only needs a fixed-time comparison with the typed
observation. The conclusion holds on one event over the whole horizon. -/
theorem ae_phys_mem_open_of_common_natural_markov {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsOpen S)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Xobs : ℝ≥0 → Ω → S) (Yobs : ℝ≥0 → Ω' → S)
    (hX : ∀ t, StronglyMeasurable (Xobs t)) (hY : ∀ t, StronglyMeasurable (Yobs t))
    (K : MarkovTransitionFamily S)
    (hPX : HasNaturalMarkovProperty P Xobs hX K) (hQY : HasNaturalMarkovProperty Q Yobs hY K)
    (hStart : P.map (Xobs 0) = Q.map (Yobs 0))
    (T : ℝ≥0) (X : ℝ≥0 → Ω → E) (hXm : ∀ t ≤ T, Measurable (X t))
    (hObs : ∀ t ≤ T, X t =ᵐ[P] fun ω => (Xobs t ω).val)
    (hXC : ∀ᵐ ω ∂P, Continuous (fun u : Iic T => X u ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun u : Iic T => (Yobs u ω).val)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ S := by
  let : Nonempty (Iic T) := ⟨⟨0,show (0 : ℝ≥0) ≤ T from bot_le⟩⟩
  have hI : Icc (0 : ℝ≥0) T = Iic T := by
    ext u
    exact ⟨fun hu => hu.2,fun hu => ⟨bot_le,hu⟩⟩
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (hI ▸ isCompact_Icc)
  obtain ⟨d,hd⟩ := exists_dense_seq (Iic T)
  let res (f : ℝ≥0 → S) (k : ℕ) := (f (d k)).val
  have hr : Measurable res := Measurable.of_eval fun k =>
    measurable_subtype_coe.comp (measurable_pi_apply ((d k : Iic T) : ℝ≥0))
  have hXp : Measurable (fun ω t => Xobs t ω) := Measurable.of_eval fun t => (hX t).measurable
  have hYp : Measurable (fun ω t => Yobs t ω) := Measurable.of_eval fun t => (hY t).measurable
  have hObsLaw := path_map_eq_of_common_natural_markov P Q Xobs Yobs hX hY K hPX hQY hStart
  have hBelow :
      P.map (fun ω k => (Xobs (d k) ω).val) = Q.map (fun ω k => (Yobs (d k) ω).val) := by
    change P.map (res ∘ fun ω t => Xobs t ω) = Q.map (res ∘ fun ω t => Yobs t ω)
    rw [← Measure.map_map hr hXp, ← Measure.map_map hr hYp, hObsLaw]
  have hxM : Measurable (fun ω k => X (d k) ω) := Measurable.of_eval fun k => hXm _ (d k).property
  have hxoM : Measurable (fun ω k => (Xobs (d k) ω).val) :=
    Measurable.of_eval fun k => measurable_subtype_coe.comp (hX (d k)).measurable
  have hMod := map_eq_of_forall_ae_eq (P := P) hxM.aemeasurable hxoM.aemeasurable
    (fun k => hObs _ (d k).property)
  have hL := ae_forall_mem_open_of_dense_evaluation_law P Q
    (fun u : Iic T => X u) (fun (u : Iic T) ω => (Yobs u ω).val)
    (fun u => hXm u u.property) (fun u => measurable_subtype_coe.comp (hY u).measurable)
    hXC hYC d hd (hMod.trans hBelow) hS (ae_of_all _ fun ω u => (Yobs u ω).property)
  exact hL.mono fun _ hω t ht => hω ⟨t,ht⟩

end InterlacingDiffusions.Stochastic
