import Section6EdgeConsumer
import Section6DonorUniform
import ActualEdgeLawConsumer
import ExactSolIPS.NewtonMeanValue
import InterlacingDiffusions.Geometry

/-! The physical projections and support of the exact uniform Gibbs fibre. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace ExactSolIPS.Reuse
set_option backward.isDefEq.respectTransparency false

/-- Every coordinate of the edge is bounded by the fixed extremes of the top. -/
theorem section6EdgeProjection_range (d : Direction) (l u : ℝ) :
    ∀ (n : ℕ) (x : GTPhysicalRow n) (a : LowerRows GTPhysicalRow n),
      (∀ j, x j ∈ Icc l u) → a ∈ section6LowerRowsSet n x →
      ∀ i, section6EdgeProjection d n (x,a) i ∈ Icc l u
  | 0, x, a, hx, _, _ => by
    change section6RowCorner d 0 x ∈ Icc l u
    cases d
    · exact hx (Fin.last 0)
    · exact hx 0
  | n+1, x, a, hx, ha, i => by
    change a.1 ∈ fibre x ∧ a.2 ∈ section6LowerRowsSet n a.1 at ha
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [section6EdgeProjection_last]
      cases d
      · exact hx (Fin.last (n+1))
      · exact hx 0
    · have hy (j : Fin (n+1)) : a.1 j ∈ Icc l u := by
        have h := (mem_fibre_iff.mp ha.1) j
        exact ⟨(hx j.castSucc).1.trans h.1, h.2.trans (hx j.succ).2⟩
      simp only [section6EdgeProjection, Fin.lastCases_castSucc]
      change section6EdgeProjection d n (a.1,a.2) j ∈ Icc l u
      exact section6EdgeProjection_range d l u n a.1 a.2 hy ha.2 j

/-- The exact positive and negative edge ordering follows from the weak interlacing fibre. -/
theorem section6EdgeProjection_order (d : Direction) :
    ∀ (n : ℕ) (x : GTPhysicalRow n) (a : LowerRows GTPhysicalRow n),
      Monotone x → a ∈ section6LowerRowsSet n x →
      match d with
      | .up => Monotone (section6EdgeProjection d n (x,a))
      | .down => Antitone (section6EdgeProjection d n (x,a))
  | 0, x, a, _, _ => by
    cases d
    · exact monotone_const
    · exact antitone_const
  | n+1, x, a, hx, ha => by
    change a.1 ∈ fibre x ∧ a.2 ∈ section6LowerRowsSet n a.1 at ha
    have hy := monotone_of_mem_fibre hx ha.1
    have hLo := section6EdgeProjection_order d n a.1 a.2 hy ha.2
    have haEta : (a.1,a.2) = (show GTPhysicalRow n × LowerRows GTPhysicalRow n from a) := rfl
    rw [haEta] at hLo
    cases d
    · apply Fin.monotone_iff_le_succ.mpr
      intro j
      simp only [section6EdgeProjection, Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have h := (mem_fibre_iff.mp ha.1) (Fin.last n)
        simpa only [InterlacingDiffusions.upper, Fin.succ_last, Fin.lastCases_last, section6EdgeProjection_last, section6RowCorner] using h.2
      · simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hLo (Fin.castSucc_le_succ k)
    · apply Fin.antitone_iff_succ_le.mpr
      intro j
      simp only [section6EdgeProjection, Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have h := (mem_fibre_iff.mp ha.1) (0 : Fin (n+1))
        simpa only [InterlacingDiffusions.lower, Fin.castSucc_zero, Fin.succ_last, Fin.lastCases_last, section6EdgeProjection_last, section6RowCorner] using h.1
      · simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hLo (Fin.castSucc_le_succ k)


/-- Physical form of the edge link, with an actual uniform lower fibre. -/
theorem section6EdgeLink_eq_uniformLowerRows
    {I : Set ℝ} (n : ℕ) (d : Direction) (x : GTInteriorRow I n)
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (y : GTInteriorRow I (j+1)),
      Measure.map Subtype.val (link j y) = brownianMeasure y.val) :
    section6EdgeLink (lowerRowsLink link n) d x =
      (section6UniformLowerRows n x.val).map (fun a => section6EdgeProjection d n (x.val,a)) := by
  let read (j : ℕ) (y : GTInteriorRow I j) : GTPhysicalRow j := y.val
  let h : GTInteriorRow I n × LowerRows (GTInteriorRow I) n → GTPhysicalRow n :=
    section6EdgeProjection d n ∘ mapRowArray read n
  let h' : LowerRows GTPhysicalRow n → GTPhysicalRow n := fun a => section6EdgeProjection d n (x.val,a)
  let k : LowerRows (GTInteriorRow I) n → LowerRows GTPhysicalRow n := mapLowerRows read n
  have hm : Measurable h :=
    (measurable_section6EdgeProjection d n).comp
      (measurable_mapRowArray read (fun _ => measurable_subtype_coe) n)
  have hm' : Measurable h' :=
    (measurable_section6EdgeProjection d n).comp (measurable_const.prodMk measurable_id)
  have hkm : Measurable k := measurable_mapLowerRows read (fun _ => measurable_subtype_coe) n
  change ((Kernel.id ×ₖ lowerRowsLink link n).map h) x =
    (section6UniformLowerRows n x.val).map h'
  have hMk : Measurable (Prod.mk x : LowerRows (GTInteriorRow I) n → _) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hm hMk]
  change ((lowerRowsLink link n) x).map (h' ∘ k) = _
  rw [← Measure.map_map hm' hkm]
  rw [← Kernel.map_apply _ hkm]
  change (section6UniformLowerRowsKernel link n x).map h' = _
  rw [section6UniformLowerRowsKernel_apply link hLink]


/-- The uniform fibre at a strict top row sends the two edges into their
respectively increasing and decreasing weak chambers. -/
theorem section6EdgeLink_ae_chamber
    (I : Interval) (n : ℕ) (d : Direction) (x : GTInteriorRow I.carrier n)
    (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (y : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j y) = brownianMeasure y.val) :
    ∀ᵐ e ∂section6EdgeLink (lowerRowsLink link n) d x, d.chamber I e := by
  rw [section6EdgeLink_eq_uniformLowerRows n d x link hLink]
  have hm : Measurable (fun a => section6EdgeProjection d n (x.val,a)) :=
    (measurable_section6EdgeProjection d n).comp (measurable_const.prodMk measurable_id)
  have hMeas : MeasurableSet {e : GTPhysicalRow n | d.chamber I e} := by
    rw [← ipsEdgeWeakInterior_eq]
    exact measurableSet_edgeWeakInterior (ipsEdgeSide d) I.measurableSet_carrier
  apply (ae_map_iff hm.aemeasurable hMeas).2
  have hFibre : MeasurableSet (section6LowerRowsSet n x.val) := by
    exact (measurableSet_section6LowerRowsGraph n).preimage (measurable_const.prodMk measurable_id)
  have hAC : section6UniformLowerRows n x.val ≪
      (section6LowerRowsVolume n).restrict (section6LowerRowsSet n x.val) :=
    Measure.smul_absolutelyContinuous
  have hSupport : ∀ᵐ a ∂section6UniformLowerRows n x.val, a ∈ section6LowerRowsSet n x.val :=
    (ae_restrict_mem hFibre).filter_mono hAC.ae_le
  filter_upwards [hSupport] with a ha
  have hRange : ∀ i, x.val i ∈ Icc (x.val 0) (x.val (Fin.last n)) :=
    fun i => ⟨x.property.1.monotone (Fin.zero_le _), x.property.1.monotone (Fin.le_last _)⟩
  refine ⟨fun i => ?_, section6EdgeProjection_order d n x.val a x.property.1.monotone ha⟩
  have hi := section6EdgeProjection_range d _ _ n x.val a hRange ha i
  exact I.convex_carrier.ordConnected.out (x.property.2 0) (x.property.2 (Fin.last n)) hi

end ExactSolIPS.Reuse
