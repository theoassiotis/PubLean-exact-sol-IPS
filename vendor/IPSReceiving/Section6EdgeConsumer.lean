import ExactSolIPS.Model
import InterlacingDiffusions.Kernel.MultilevelPhysicalProduct
import InterlacingDiffusions.Kernel.Projection
import InterlacingDiffusions.Kernel.MarkovFunctionsFinite
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
import Section6PathLawConsumer

/-! The two projections (94)–(95), the Gibbs-link intertwining (97)–(98),
and the corresponding corner path laws in Corollary 6.8. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal

namespace ExactSolIPS.Reuse

/-- The upper edge selects the rightmost coordinate of each increasing row.
The lower edge selects the leftmost coordinate of each increasing row. -/
def section6RowCorner (d : Direction) (n : ℕ) (x : GTPhysicalRow n) : ℝ :=
  match d with
  | .up => x (Fin.last n)
  | .down => x 0

theorem measurable_section6RowCorner (d : Direction) (n : ℕ) :
    Measurable (section6RowCorner d n) := by
  cases d
  · exact measurable_pi_apply (Fin.last n)
  · exact measurable_pi_apply 0

/-- Equations (94) and (95) in bottom-to-top order. The top row of an array
is kept separately from the rows below it, in decreasing size order. -/
def section6EdgeProjection (d : Direction) :
    ∀ n, GTPhysicalRow n × LowerRows GTPhysicalRow n → GTPhysicalRow n
  | 0 => fun a _ => section6RowCorner d 0 a.1
  | n+1 => fun a => Fin.lastCases (section6RowCorner d (n+1) a.1)
      (section6EdgeProjection d n a.2)

theorem measurable_section6EdgeProjection (d : Direction) :
    ∀ n, Measurable (section6EdgeProjection d n)
  | 0 => Measurable.of_eval fun _ => (measurable_section6RowCorner d 0).comp measurable_fst
  | n+1 => Measurable.of_eval fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [section6EdgeProjection, Fin.lastCases_last, Function.comp_def] using
          (measurable_section6RowCorner d (n+1)).comp
            (measurable_fst : Measurable (Prod.fst : GTPhysicalRow (n+1) × _ → _))
      · simp only [section6EdgeProjection, Fin.lastCases_castSucc]
        change Measurable (fun a : GTPhysicalRow (n+1) × (GTPhysicalRow n × LowerRows GTPhysicalRow n) =>
          section6EdgeProjection d n a.2 j)
        exact (measurable_pi_apply j).comp
          ((measurable_section6EdgeProjection d n).comp measurable_snd)

@[simp]
theorem section6EdgeProjection_last (d : Direction) (n : ℕ)
    (a : GTPhysicalRow n × LowerRows GTPhysicalRow n) :
    section6EdgeProjection d n a (Fin.last n) = section6RowCorner d n a.1 := by
  cases n <;> simp [section6EdgeProjection]

/-- Each edge coordinate is the required extreme of the corresponding
physical row. This identifies the projections with (94) and (95). -/
theorem section6EdgeProjection_lowerRowsAt (d : Direction)
    {Ω : Type*} (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (t : ℝ≥0) (ω : Ω) :
    ∀ n (i : Fin (n+1)),
      section6EdgeProjection d n (X n t ω, lowerRowsAt X t n ω) i =
        section6RowCorner d i.val (X i.val t ω)
  | 0, i => by
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
  | n+1, i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact section6EdgeProjection_last d (n+1) _
      · simpa only [section6EdgeProjection, lowerRowsAt, Fin.lastCases_castSucc, Fin.val_castSucc] using
          section6EdgeProjection_lowerRowsAt d X t ω n j

section Link

variable {I : Set ℝ} {n : ℕ}

local notation "Top" => GTInteriorRow I n
local notation "Lower" => LowerRows (GTInteriorRow I) n

/-- The pinned top row times its recursive lower-row Gibbs kernel. -/
def section6PinnedGibbs (G : Kernel Top Lower) : Kernel Top (Top × Lower) :=
  Kernel.id ×ₖ G

/-- The image of the Gibbs link in (96) under (94) or (95). -/
def section6EdgeLink (G : Kernel Top Lower) (d : Direction) : Kernel Top (GTPhysicalRow n) :=
  (section6PinnedGibbs G).map
    (section6EdgeProjection d n ∘
      mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n)

private theorem measurable_section6TypedEdge (d : Direction) :
    Measurable (section6EdgeProjection d n ∘
      mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n) :=
  (measurable_section6EdgeProjection d n).comp
    (measurable_mapRowArray (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) n)

instance (G : Kernel Top Lower) [IsMarkovKernel G] : IsMarkovKernel (section6PinnedGibbs G) := by
  unfold section6PinnedGibbs
  infer_instance

instance (G : Kernel Top Lower) [IsMarkovKernel G] (d : Direction) :
    IsMarkovKernel (section6EdgeLink G d) :=
  Kernel.IsMarkovKernel.map (section6PinnedGibbs G) (measurable_section6TypedEdge d)

/-- Both observed systems read the same corner on the fibre (96). -/
theorem section6EdgeLink_corner (G : Kernel Top Lower) [IsMarkovKernel G] (d : Direction)
    (x : Top) : ∀ᵐ e ∂section6EdgeLink G d x,
    e (Fin.last n) = section6RowCorner d n x.val := by
  have hm := measurable_section6TypedEdge (I := I) (n := n) d
  rw [section6EdgeLink, Kernel.map_apply _ hm]
  apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).2
  change ∀ᵐ a ∂(Kernel.id ×ₖ G) x, _
  have hTop : ∀ᵐ a ∂(Kernel.id ×ₖ G) x, a.1 = x := by
    rw [Kernel.prod_apply, Kernel.id_apply]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_const)).2
      (by filter_upwards [ae_eq_dirac id] with y hy; exact ae_of_all _ fun _ => hy)
  filter_upwards [hTop] with a ha
  rw [Function.comp_apply, section6EdgeProjection_last]
  exact congrArg (fun z : Top => section6RowCorner d n z.val) ha

/-- Push forward the fixed-time Gibbs law (101) to the specified edge. -/
theorem section6EdgeLink_comp_apply (G : Kernel Top Lower) [IsMarkovKernel G]
    (d : Direction) (ρ : Measure Top) [IsFiniteMeasure ρ] :
    section6EdgeLink G d ∘ₘ ρ =
      (ρ ⊗ₘ G).map (section6EdgeProjection d n ∘
        mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n) := by
  rw [section6EdgeLink, Measure.compProd_eq_comp_prod]
  rw [← Kernel.deterministic_comp_eq_map (measurable_section6TypedEdge d),
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map (measurable_section6TypedEdge d)]
  rfl

/-- Proposition 6.5, assembled from the fixed-top Gibbs law (101) and
the edge Markov transition (99) or (100) for its Gibbs initialization. -/
theorem section6_proposition65_of_gibbs
    (G : Kernel Top Lower) [IsMarkovKernel G] (d : Direction)
    (P : MarkovTransitionFamily Top) (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hGibbsEdge : ∀ (t : ℝ≥0) (x : Top),
      (((P.kernel 0 t x) ⊗ₘ G).map
        (section6EdgeProjection d n ∘
          mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n)) =
        S.kernel 0 t ∘ₘ section6EdgeLink G d x) :
    ∀ t, section6EdgeLink G d ∘ₖ P.kernel 0 t = S.kernel 0 t ∘ₖ section6EdgeLink G d := by
  intro t
  apply Kernel.ext
  intro x
  change section6EdgeLink G d ∘ₘ P.kernel 0 t x =
    S.kernel 0 t ∘ₘ section6EdgeLink G d x
  rw [section6EdgeLink_comp_apply, hGibbsEdge]

/-- The common fixed-time array law supplied by Proposition 3.1
gives exactly the Gibbs side of (97) or (98). -/
theorem section6_edgeLaw_of_proposition31
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : ∀ j, GTInteriorRow I j) (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)]
    (ν : Measure Top) [IsProbabilityMeasure ν]
    (X : ∀ j, ℝ≥0 → Ω → GTPhysicalRow j) (hX : ∀ j t, StronglyMeasurable (X j t))
    (hGibbs : GTProposition31Conclusion (μ := μ) z K link n ν X hX)
    (d : Direction) (t : ℝ≥0) :
    μ.map (fun ω => section6EdgeProjection d n (X n t ω, lowerRowsAt X t n ω)) =
      section6EdgeLink (lowerRowsLink link n) d ∘ₘ ((K n).kernel 0 t ∘ₘ ν) := by
  have hMeas : Measurable (fun ω => (X n t ω, lowerRowsAt X t n ω)) :=
    (hX n t).measurable.prodMk (measurable_lowerRowsAt X (fun j u => (hX j u).measurable) t n)
  change μ.map (section6EdgeProjection d n ∘ fun ω => (X n t ω, lowerRowsAt X t n ω)) = _
  rw [← Measure.map_map (measurable_section6EdgeProjection d n) hMeas, hGibbs.2.2.2.2 t,
    Measure.map_map (measurable_section6EdgeProjection d n)
      (measurable_mapRowArray (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) n),
    section6EdgeLink_comp_apply]

/-- Corollary 6.8 with the exact two possible pairs of coordinates.
An up edge at level (N) matches the largest top-row particle. A down
edge at level (N) matches the smallest top-row particle. -/
theorem section6_corollary68_corner
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (init : Measure Top) (P : MarkovTransitionFamily Top)
    (S : MarkovTransitionFamily (GTPhysicalRow n))
    (G : Kernel Top Lower) [IsMarkovKernel G] (d : Direction)
    (hInter : ∀ s t, s ≤ t →
      section6EdgeLink G d ∘ₖ P.kernel s t = S.kernel s t ∘ₖ section6EdgeLink G d)
    (X : ℝ≥0 → Ω → Top) (hX : ∀ t, Measurable (X t))
    (Y : ℝ≥0 → Ξ → GTPhysicalRow n) (hY : ∀ t, Measurable (Y t))
    (hμ : HasMarkovFiniteDimensionalLaws μ X init P)
    (hν : HasMarkovFiniteDimensionalLaws ν Y (section6EdgeLink G d ∘ₘ init) S)
    (F : Ω → C(ℝ≥0, ℝ)) (H : Ξ → C(ℝ≥0, ℝ)) (hF : Measurable F) (hH : Measurable H)
    (hFX : ∀ t, (fun ω => F ω t) =ᵐ[μ] fun ω => section6RowCorner d n (X t ω).val)
    (hHY : ∀ t, (fun ω => H ω t) =ᵐ[ν] fun ω => Y t ω (Fin.last n)) :
    μ.map F = ν.map H :=
  section6_corollary68_continuousPathLaw μ ν init P S (section6EdgeLink G d)
    ((measurable_section6RowCorner d n).comp measurable_subtype_coe)
    (measurable_pi_apply _) (section6EdgeLink_corner G d)
    hInter X hX Y hY hμ hν F H hF hH hFX hHY


/-- Equations (97) and (98) at one strict start, read from its actual
fixed-time array law and Markov edge process. -/
theorem section6_proposition65_apply_of_proposition31
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Top)
    (z : ∀ j, GTInteriorRow I j) (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)]
    (X : ∀ j, ℝ≥0 → Ω → GTPhysicalRow j) (hX : ∀ j t, StronglyMeasurable (X j t))
    (hGibbs : GTProposition31Conclusion (μ := μ) z K link n (Measure.dirac x) X hX)
    (d : Direction) (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hEdge : HasMarkovFiniteDimensionalLaws μ
      (fun t ω => section6EdgeProjection d n (X n t ω, lowerRowsAt X t n ω))
      (section6EdgeLink (lowerRowsLink link n) d x) S)
    (t : ℝ≥0) :
    (section6EdgeLink (lowerRowsLink link n) d ∘ₖ (K n).kernel 0 t) x =
      (S.kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) d) x := by
  have hg := section6_edgeLaw_of_proposition31 z K link _ X hX hGibbs d t
  have he := hEdge [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hInit : (K n).kernel 0 t ∘ₘ Measure.dirac x = (K n).kernel 0 t x :=
    Measure.dirac_bind (Kernel.measurable _) x
  rw [hInit] at hg
  change (section6EdgeLink (lowerRowsLink link n) d ∘ₘ (K n).kernel 0 t x) =
    S.kernel 0 t ∘ₘ section6EdgeLink (lowerRowsLink link n) d x
  rw [← hg]
  simpa only [markovCylinder, List.not_mem_nil, false_implies, implies_true, ofPred_true,
    Measure.restrict_univ, markovFiniteObservationKernel, markovTimePairs,
    markovLastTime, observedChain, Kernel.comp_id] using he

                                                                        
                                                                        
                                                             
theorem section6_proposition65_of_proposition31
    {Ω : Top → Type*} [∀ x, MeasurableSpace (Ω x)]
    (μ : ∀ x, Measure (Ω x)) [∀ x, IsProbabilityMeasure (μ x)]
    (z : ∀ j, GTInteriorRow I j) (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)]
    (X : ∀ x : Top, ∀ j, ℝ≥0 → Ω x → GTPhysicalRow j)
    (hX : ∀ x j t, StronglyMeasurable (X x j t))
    (hGibbs : ∀ x, GTProposition31Conclusion (μ := μ x) z K link n (Measure.dirac x) (X x) (hX x))
    (S : Direction → MarkovTransitionFamily (GTPhysicalRow n))
    (hEdge : ∀ (d : Direction) (x : Top), HasMarkovFiniteDimensionalLaws (μ x)
      (fun t ω => section6EdgeProjection d n (X x n t ω, lowerRowsAt (X x) t n ω))
      (section6EdgeLink (lowerRowsLink link n) d x) (S d)) :
    ∀ (d : Direction) (t : ℝ≥0),
      section6EdgeLink (lowerRowsLink link n) d ∘ₖ (K n).kernel 0 t =
        (S d).kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) d := by
  intro d t
  apply Kernel.ext
  intro x
  exact section6_proposition65_apply_of_proposition31 (μ x) x z K link (X x) (hX x) (hGibbs x)
    d (S d) (hEdge d x) t

/-- From the identities for lags (97)–(98), get the forward-time identities
needed to compare the full paths in Corollary 6.8. -/
theorem section6_intertwining_of_timeHomogeneous
    (G : Kernel Top Lower) [IsMarkovKernel G] (d : Direction)
    (P : MarkovTransitionFamily Top) (S : MarkovTransitionFamily (GTPhysicalRow n))
    (hP : ∀ s t, s ≤ t → P.kernel s t = P.kernel 0 (t-s))
    (hS : ∀ s t, s ≤ t → S.kernel s t = S.kernel 0 (t-s))
    (hInter : ∀ t, section6EdgeLink G d ∘ₖ P.kernel 0 t = S.kernel 0 t ∘ₖ section6EdgeLink G d) :
    ∀ s t, s ≤ t → section6EdgeLink G d ∘ₖ P.kernel s t = S.kernel s t ∘ₖ section6EdgeLink G d := by
  intro s t hst
  rw [hP s t hst, hS s t hst, hInter]

end Link
end ExactSolIPS.Reuse
