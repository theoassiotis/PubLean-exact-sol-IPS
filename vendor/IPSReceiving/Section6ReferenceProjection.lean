import Section6ArrayProjection
import Section6GibbsEdge
import Section6DonorReference

/-! Read the fixed-time and chronological inputs from the constructed
multilevel array, in the direction used by §6.2 of the paper. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {hI : IsOpen I}
  {B : ∀ k, Fin (k+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ k i, IsBrownianReal (B k i) μ} {hBa : ∀ k i, StronglyAdapted F (B k i)}
  {hind : ∀ k i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) μ}
  {C : ℕ → MultilevelUpperCoefficients} {z : ∀ k, GTInteriorRow I k}
  {ξ : ∀ k, Ω → GTInteriorRow I k} {noise : ∀ k, Ω → GTPhysicalPath k}
  {K : ∀ k, MarkovTransitionFamily (GTInteriorRow I k)}
  {link : ∀ k, Kernel (GTInteriorRow I (k+1)) (GTInteriorRow I k)}
  {ref : GTReferenceFamily μ F}

local notation "Through" => GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
  z hI K link ξ noise C n n ref

/-- The reference array from the adjacent-in-time construction supplies all
the projected deterministic prefixes needed for the edge transition proof. -/
theorem section6_referenceProjectedPrefix
    {a b₀ : ℝ → ℝ} (hRef : Through)
    (hSigma : ∀ k < n, (C k).σ = fun x => Real.sqrt (2*a x))
    (hEndpoints : ∀ k < n, (C k).eL = none ∧ (C k).eU = none)
    (b : Fin (n+1) → ℝ → ℝ) (hBot : b 0 = b₀)
    (hDrift : ∀ i : Fin n, b i.succ = (C i.val).b)
    (d : Direction) (T : ℝ≥0)
    (hBottom : Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) F (hBa 0 0) (hind 0 0)
      a b₀ (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T))) :
    Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind)
      ref.raw ref.lowerPush ref.upperPush a b d (fun _ => T) :=
  section6_arrayProjectedPrefix_of_rowEquations hSigma hEndpoints b hBot hDrift d (fun _ => T)
    (fun k _ => (ref k).continuous) hBottom (fun k hk => hRef.equation k hk T)

/-- All observed edge coordinates stay in the standing interior. The
bottom row uses the barrier property and higher rows use their original
coefficient carrier. -/
theorem section6_referenceEdge_interior (hRef : Through) (hn : 0 < n)
    (hDomain : ∀ k < n, (C k).domain = I) (d : Direction) :
    ∀ᵐ ω ∂μ, ∀ t (i : Fin (n+1)), section6RowCorner d i.val (ref.raw i.val t ω) ∈ I := by
  have hBot := (hRef.row 0 (Nat.zero_le _)).barrier hn
  have hUp : ∀ᵐ ω ∂μ, ∀ j : Fin n, ∀ t i, (ref (j.val+1)).path t ω i ∈ (C j.val).domain :=
    ae_all_iff.mpr fun j => hRef.domain j.val j.isLt
  filter_upwards [hBot,hUp] with ω hb hu t i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases d
    · exact (hb t).2 (Fin.last 0)
    · exact (hb t).2 0
  · have he := hDomain j.val j.isLt
    cases d
    · change (ref (j.val+1)).path t ω (Fin.last (j.val+1)) ∈ I
      rw [← he]
      exact hu j t _
    · change (ref (j.val+1)).path t ω 0 ∈ I
      rw [← he]
      exact hu j t _

/-- The original-reference top row has the required full finite-time laws,
with the exact strict initial measure. -/
theorem section6_referenceTop_markov
    (hRef : Through) [∀ k, IsMarkovKernel (link k)]
    (ν : Measure (GTInteriorRow I n)) [IsProbabilityMeasure ν]
    (hProp : GTProposition31Conclusion (μ := μ) z K link n ν ref.raw
      (fun k t => ((ref k).adapted t).mono (F.le t))) :
    HasMarkovFiniteDimensionalLaws μ (ref.observe z n) ν (K n) := by
  have hLaw := hasMarkovFiniteDimensionalLaws_of_natural_markov μ
    (ref.observe z n) ((ref n).observe_measurable hI (z n)) (K n) (hRef.row n le_rfl).markov
  let g (ω : Ω) := (ref.observe z n 0 ω,lowerRowsAt (ref.observe z) 0 n ω)
  have hg : Measurable g :=
    ((ref n).observe_measurable hI (z n) 0).measurable.prodMk
      (measurable_lowerRowsAt (ref.observe z)
        (fun j t => ((ref j).observe_measurable hI (z j) t).measurable) 0 n)
  have hx₀ : μ.map g = ((K n).kernel 0 0 ∘ₘ ν) ⊗ₘ lowerRowsLink link n := hProp.2.2.2.1 0
  have hInit : μ.map (ref.observe z n 0) = ν := by
    change μ.map (Prod.fst ∘ g) = ν
    rw [← Measure.map_map measurable_fst hg, hx₀]
    change (((K n).kernel 0 0 ∘ₘ ν) ⊗ₘ lowerRowsLink link n).fst = ν
    rw [Measure.fst_compProd, (K n).identity, Measure.id_comp]
  rw [hInit] at hLaw
  exact hLaw

/-- The initial edge law, the weak chamber, and its compact support for the
actual reference initialized by a fixed strict top row. -/
theorem section6_referenceEdge_initial {J : Interval} (x : GTInteriorRow J.carrier n)
    (K : ∀ k, MarkovTransitionFamily (GTInteriorRow J.carrier k))
    (link : ∀ k, Kernel (GTInteriorRow J.carrier (k+1)) (GTInteriorRow J.carrier k))
    [∀ k, IsMarkovKernel (link k)]
    (hLink : ∀ k (u : GTInteriorRow J.carrier (k+1)), Measure.map Subtype.val (link k u) = brownianMeasure u.val)
    (z : ∀ k, GTInteriorRow J.carrier k) (ref : GTReferenceFamily μ F)
    (hProp : GTProposition31Conclusion (μ := μ) z K link n (Measure.dirac x) ref.raw
      (fun k t => ((ref k).adapted t).mono (F.le t))) (d : Direction) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := section6RowCorner d i.val (ref.raw i.val t ω)
    μ.map (Z 0) = section6EdgeLink (lowerRowsLink link n) d x ∧
      (∀ᵐ ω ∂μ, d.chamber J (Z 0 ω)) ∧
      ∀ᵐ ω ∂μ, ∀ i, Z 0 ω i ∈ Icc (x.val 0) (x.val (Fin.last n)) := by
  intro Z
  have hZ : Measurable (Z 0) := Measurable.of_eval fun i =>
    (measurable_section6RowCorner d i.val).comp (((ref i.val).adapted 0).mono (F.le 0)).measurable
  have hLaw := section6_edgeLaw_of_proposition31 z K link _ ref.raw _ hProp d 0
  have he : (fun ω => section6EdgeProjection d n (ref.raw n 0 ω,lowerRowsAt ref.raw 0 n ω)) = Z 0 := by
    funext ω i
    exact section6EdgeProjection_lowerRowsAt d ref.raw 0 ω n i
  rw [he,(K n).identity,Measure.id_comp] at hLaw
  have hBind : section6EdgeLink (lowerRowsLink link n) d ∘ₘ Measure.dirac x =
      section6EdgeLink (lowerRowsLink link n) d x := Measure.dirac_bind (Kernel.measurable _) _
  rw [hBind] at hLaw
  refine ⟨hLaw,?_,?_⟩
  · have hMeas : MeasurableSet {e : GTPhysicalRow n | d.chamber J e} := by
      rw [← ipsEdgeWeakInterior_eq]
      exact measurableSet_edgeWeakInterior (ipsEdgeSide d) J.measurableSet_carrier
    apply (ae_map_iff hZ.aemeasurable hMeas).1
    rw [hLaw]
    exact section6EdgeLink_ae_chamber J n d x link hLink
  · have hMeas : MeasurableSet {e : GTPhysicalRow n | ∀ i, e i ∈ Icc (x.val 0) (x.val (Fin.last n))} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
    apply (ae_map_iff hZ.aemeasurable hMeas).1
    rw [hLaw,section6EdgeLink_eq_uniformLowerRows n d x link hLink]
    have hm : Measurable (fun a => section6EdgeProjection d n (x.val,a)) :=
      (measurable_section6EdgeProjection d n).comp (measurable_const.prodMk measurable_id)
    apply (ae_map_iff hm.aemeasurable hMeas).2
    have hFibre : MeasurableSet (section6LowerRowsSet n x.val) :=
      (measurableSet_section6LowerRowsGraph n).preimage (measurable_const.prodMk measurable_id)
    have hac : section6UniformLowerRows n x.val ≪
        (section6LowerRowsVolume n).restrict (section6LowerRowsSet n x.val) :=
      Measure.smul_absolutelyContinuous
    filter_upwards [(ae_restrict_mem hFibre).filter_mono hac.ae_le] with a ha
    apply section6EdgeProjection_range d _ _ n x.val a _ ha
    intro i
    exact ⟨x.property.1.monotone (Fin.zero_le _),x.property.1.monotone (Fin.le_last _)⟩


private def section6CornerReadout (d : Direction) (k : ℕ) : C(GTPhysicalRow k, ℝ) :=
  ⟨section6RowCorner d k, by cases d <;> exact continuous_apply _⟩

/-- The continuous projected edge really uses the selected coordinate of
each measured row path of the same reference array. -/
def section6ReferenceEdgePath (d : Direction) (ref : GTReferenceFamily μ F) (ω : Ω) :
    C(ℝ≥0, GTPhysicalRow n) :=
  ContinuousMap.pi fun i =>
    (section6CornerReadout d i.val).comp ((ref i.val).continuousPath ω)

omit [IsProbabilityMeasure μ] in
theorem measurable_section6ReferenceEdgePath (d : Direction) (ref : GTReferenceFamily μ F) :
    Measurable (section6ReferenceEdgePath (n := n) d ref) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  exact (measurable_section6RowCorner d i.val).comp
    ((ContinuousMap.measurable_eval t).comp (ref i.val).continuousPath_measurable)

omit [IsProbabilityMeasure μ] in
theorem section6ReferenceEdgePath_ae (d : Direction) (ref : GTReferenceFamily μ F) :
    ∀ᵐ ω ∂μ, ∀ t (i : Fin (n+1)),
      section6ReferenceEdgePath d ref ω t i = section6RowCorner d i.val (ref.raw i.val t ω) := by
  filter_upwards [ae_all_iff.mpr fun i : Fin (n+1) => (ref i.val).continuousPath_eq] with ω h t i
  change section6RowCorner d i.val ((ref i.val).continuousPath ω t) = _
  rw [h i t]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The pathwise identity in the proof of Corollary 6.8. The final reflected
coordinate and the selected extreme of the top row are identical readouts
of the same continuous array. -/
theorem section6_referenceCorner_pathLaw (d : Direction) (ref : GTReferenceFamily μ F) :
    μ.map (fun ω => (section6CornerReadout d n).comp ((ref n).continuousPath ω)) =
      μ.map (fun ω => (⟨fun x : GTPhysicalRow n => x (Fin.last n),continuous_apply _⟩ :
        C(GTPhysicalRow n,ℝ)).comp (section6ReferenceEdgePath d ref ω)) := rfl

end ExactSolIPS.Reuse
