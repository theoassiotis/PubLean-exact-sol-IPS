module

public import InterlacingDiffusions.Kernel.InitialDisintegrationIndependence
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalDrivers
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonIndependence
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import MatrixBougerol.JointInMeasureConvergence

/-! On the canonical continuous path space, the Brownian contract
survives disintegration by a measurable initial label. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

private theorem indepFun_of_pointwise_tendsto
    {Ω U V : Type*} [MeasurableSpace Ω]
    [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u : ℕ → Ω → U} {z : Ω → U} {v : Ω → V}
    (hu : ∀ n, Measurable (u n)) (hz : Measurable z) (hv : Measurable v)
    (h : ∀ n, IndepFun (u n) v μ) (hLim : ∀ ω, Tendsto (fun n => u n ω) atTop (𝓝 (z ω))) :
    IndepFun z v μ := by
  have hLaw (n : ℕ) : IdentDistrib (fun ω => (u n ω,v ω)) (Prod.map (u n) v) μ (μ.prod μ) :=
    ⟨((hu n).prodMk hv).aemeasurable,((hu n).prodMap hv).aemeasurable,
      ((h n).map_prod_eq_prod_map_map (hu n).aemeasurable hv.aemeasurable).trans
        (Measure.map_prod_map μ μ (hu n) hv)⟩
  have h1 : TendstoInMeasure μ (fun n ω => (u n ω,v ω)) atTop (fun ω => (z ω,v ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hu n).prodMk hv).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (hLim ω).prodMk_nhds tendsto_const_nhds)
  have h2 : TendstoInMeasure (μ.prod μ) (fun n => Prod.map (u n) v) atTop (Prod.map z v) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hu n).prodMap hv).aestronglyMeasurable)
      (Eventually.of_forall fun p => (hLim p.1).prodMk_nhds tendsto_const_nhds)
  have he := MatrixBougerol.IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure
    _ _ _ _ hLaw h1 h2
  exact (indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable hv.aemeasurable).mpr
    (he.map_eq.trans (Measure.map_prod_map μ μ hz hv).symm)

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

local notation "Path" => C(ℝ≥0,E)

private instance prefixCompactSpace (s : ℝ≥0) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [show Iic s = Icc 0 s by ext z; simp]
  exact isCompact_Icc

/-- The Borel continuous prefix generates the same past as the literal
coordinate history. -/
theorem canonicalFiltration_eq_comap_continuousPrefix (s : ℝ≥0) :
    canonicalFiltration (E := E) s =
      MeasurableSpace.comap (fun f : Path => f.restrict (Iic s)) inferInstance := by
  rw [canonicalFiltration_eq_comap, comap_continuousMap_eq_comap_evaluations]
  rfl

private def gridTime (k n : ℕ) : ℝ≥0 := (n : ℝ≥0) / ((k : ℝ≥0)+1)

private def gridIndex (k : ℕ) (t : ℝ≥0) : ℕ := ⌈((k : ℝ≥0)+1)*t⌉₊

private theorem upwardTimeGrid_mono (k : ℕ) {s t : ℝ≥0} (h : s ≤ t) :
    upwardTimeGrid k s ≤ upwardTimeGrid k t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left h bot_le))) bot_le

private theorem canonical_increment_indep_of_grid
    (μ : Measure Path) [IsProbabilityMeasure μ] (p : C(E,ℝ))
    (hGrid : ∀ k i j : ℕ, gridTime k i ≤ gridTime k j →
      Indep (MeasurableSpace.comap (fun f : Path => p (f (gridTime k j))-p (f (gridTime k i)))
        inferInstance) (canonicalFiltration (E := E) (gridTime k i)) μ)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun f : Path => p (f t)-p (f s)) inferInstance)
      (canonicalFiltration (E := E) s) μ := by
  let u (k : ℕ) (f : Path) := p (f (upwardTimeGrid k t)) - p (f (upwardTimeGrid k s))
  let z (f : Path) := p (f t) - p (f s)
  let v (f : Path) := f.restrict (Iic s)
  have hv : Measurable v := (ContinuousMap.continuous_precomp (⟨Subtype.val,continuous_subtype_val⟩ :
    C(Iic s,ℝ≥0))).measurable
  have hRead (k : ℝ≥0) : Measurable (fun f : Path => p (f k)) :=
    p.continuous.measurable.comp (ContinuousMap.measurable_eval k)
  have hu (k : ℕ) : Measurable (u k) := (hRead _).sub (hRead _)
  have hz : Measurable z := (hRead _).sub (hRead _)
  have he (k : ℕ) : IndepFun (u k) v μ := by
    change Indep (MeasurableSpace.comap (u k) inferInstance) (MeasurableSpace.comap v inferInstance) μ
    rw [← canonicalFiltration_eq_comap_continuousPrefix]
    have hk := hGrid k (gridIndex k s) (gridIndex k t) (upwardTimeGrid_mono k hst)
    exact indep_of_indep_of_le_right hk
      ((canonicalFiltration (E := E)).mono (upwardTimeGrid_bounds k s).1)
  have hLim (f : Path) : Tendsto (fun k => u k f) atTop (𝓝 (z f)) := by
    have hc := p.continuous.comp f.continuous
    exact (hc.continuousAt.tendsto.comp (upwardTimeGrid_tendsto t)).sub
      (hc.continuousAt.tendsto.comp (upwardTimeGrid_tendsto s))
  have hEnd := indepFun_of_pointwise_tendsto μ hu hz hv he hLim
  rw [canonicalFiltration_eq_comap_continuousPrefix]
  exact hEnd

set_option maxHeartbeats 900000 in
/-- The original Brownian coordinate keeps its Brownian law and its
independent increments relative to the entire canonical past on almost
every initial fibre. Independence of the original driver path from the
initial label fixes the driver law on each fibre. -/
theorem canonical_driver_of_initial_disintegration
    {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (read : E → A) (hRead : Measurable read)
    (C : Kernel A Path) [IsMarkovKernel C]
    (hC : HasCondDistrib id (fun f : Path => read (f 0)) C μ)
    (p : C(E,ℝ))
    (hB : IsBrownianReal (fun t (f : Path) => p (f t)) μ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun f : Path => p (f t)-p (f s)) inferInstance)
        (canonicalFiltration (E := E) s) μ)
    (hInitial : IndepFun (fun f : Path => p.comp f) (fun f : Path => read (f 0)) μ) :
    ∀ᵐ a ∂μ.map (fun f : Path => read (f 0)),
      IsBrownianReal (fun t (f : Path) => p (f t)) (C a) ∧
      ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun f : Path => p (f t)-p (f s)) inferInstance)
          (canonicalFiltration (E := E) s) (C a) := by
  let label (f : Path) := read (f 0)
  have hLabel : Measurable label := hRead.comp (ContinuousMap.measurable_eval 0)
  let drivers (f : Path) := p.comp f
  have hDrivers : Measurable drivers := (p.continuous_postcomp (X := ℝ≥0)).measurable
  have hLaw := indepFun_of_initial_disintegration μ label label drivers id measurable_id
    EventuallyEq.rfl hLabel hDrivers C hC hInitial
  have hGrid (k i j : ℕ) : ∀ᵐ a ∂μ.map label,
      gridTime k i ≤ gridTime k j →
      Indep (MeasurableSpace.comap (fun f : Path => p (f (gridTime k j))-p (f (gridTime k i)))
        inferInstance) (canonicalFiltration (E := E) (gridTime k i)) (C a) := by
    by_cases h : gridTime k i ≤ gridTime k j
    · let s := gridTime k i
      let t := gridTime k j
      let past (f : Path) := f.restrict (Iic s)
      let incr (f : Path) := p (f t) - p (f s)
      have hPast : Measurable past := (ContinuousMap.continuous_precomp
        (⟨Subtype.val,continuous_subtype_val⟩ : C(Iic s,ℝ≥0))).measurable
      have hIncr : Measurable incr :=
        (p.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub
          (p.continuous.measurable.comp (ContinuousMap.measurable_eval s))
      let first (f : C(Iic s,E)) := read (f ⟨0,show (0 : ℝ≥0) ≤ s from zero_le⟩)
      have hFirst : Measurable first := hRead.comp (ContinuousMap.measurable_eval _)
      have hi : IndepFun incr past μ := by
        change Indep (MeasurableSpace.comap incr inferInstance) (MeasurableSpace.comap past inferInstance) μ
        rw [← canonicalFiltration_eq_comap_continuousPrefix]
        exact hind s t h
      have hp := indepFun_of_initial_disintegration μ label past incr first hFirst
        (Eventually.of_forall fun _ => rfl) hPast hIncr C hC hi
      filter_upwards [hp] with a ha _
      rw [canonicalFiltration_eq_comap_continuousPrefix]
      exact ha.2
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hAll : ∀ᵐ a ∂μ.map label, ∀ k i j : ℕ, gridTime k i ≤ gridTime k j →
      Indep (MeasurableSpace.comap (fun f : Path => p (f (gridTime k j))-p (f (gridTime k i)))
        inferInstance) (canonicalFiltration (E := E) (gridTime k i)) (C a) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hGrid k i j
  filter_upwards [hLaw,hAll] with a ha hA
  refine ⟨⟨⟨fun I => ?_⟩,Eventually.of_forall fun f => p.continuous.comp f.continuous⟩,
    canonical_increment_indep_of_grid (C a) p hA⟩
  let m (f : C(ℝ≥0,ℝ)) (t : I) := f t.val
  have hm : Measurable m := Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
  have he := (IdentDistrib.mk ha.1.aemeasurable hDrivers.aemeasurable ha.1.map_eq).comp hm
  exact he.symm.hasLaw (hB.hasLaw I)

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
