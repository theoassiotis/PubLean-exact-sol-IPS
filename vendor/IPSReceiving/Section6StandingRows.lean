import Section6DonorCoefficients
import Section6DonorCanonical
import Section6ActualSemigroups

/-! Proposition 6.1 specialised to the quadratic and rank-affine coefficients
of arXiv:2210.12450v2. Compatible rows use the same strict Vandermonde
semigroups and the same uniform Gibbs link on the open physical interval. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal ContDiff
open CanonicalCommonEntrance

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

section Transport

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (F s) μ}
  {a b b' : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

private def section6TransportDrift (e : b = b') (H : LifetimeScalarKernelFamily a b E hB F hBa hind) :
    LifetimeScalarKernelFamily a b' E hB F hBa hind := e ▸ H

private theorem section6TransportDrift_doob (e : b = b')
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a b' I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0) (η : ℝ≥0∞)
    {r : ℕ} (w : interiorStrictChamber I r → ℝ≥0∞) :
    actualFellerKMDoobKernel (section6TransportDrift e H) R' hNull hc hk t η w =
      actualFellerKMDoobKernel H R hNull hc hk t η w := by
  subst b'
  rfl

end Transport

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "driverF" => constructedBrownianDriverFiltration (Fin (n+1))
local notation "hNull" => drivers.2.2.2.2.2

/-- A total index for the finite analytic family. The multilevel law uses
only the indices at or below the top. -/
def section6StandingRank (n r : ℕ) : Fin (n+1) :=
  ⟨min r n, Nat.lt_succ_of_le (min_le_right r n)⟩

@[simp] theorem section6StandingRank_val_of_le {n r : ℕ} (hr : r ≤ n) :
    (section6StandingRank n r).val = r := min_eq_left hr

/-- The simultaneous analytic row laws. Each rank uses the original scalar
family at the corresponding IPS level. -/
def section6StandingDoobRows (h : Standing I C (n+1)) (r : ℕ) :
    MarkovTransitionFamily (GTInteriorRow I.carrier r) :=
  let D := ipsEdgeSourceData_of_standing h
  let j := section6StandingRank n r
  section6ActualIPSDoobTransitions h j (constructedRankFamily D j) hNull D.anchor_mem one_pos r

private theorem section6_standingNoise (h : Standing I C (n+1)) :
    ∃ K : ℝ≥0, ∀ x ∈ I.carrier, ∀ y ∈ I.carrier, x ≠ y →
      (Real.sqrt (2*C.a x) - Real.sqrt (2*C.a y))^2 ≤
        (K : ℝ) * (|x-y| + |x-y|^2) :=
  edge_sqrt_quadratic_yw (q := fun x => 2*C.a x) (I := I.carrier)
    (2*C.a₂) (2*C.a₁) (2*C.a₀)
    (fun x _ => by unfold Coefficients.a; ring)
    (fun x hx => mul_nonneg (by norm_num) (h.1 x hx).le)

private def section6StandingUpperRank (n r : ℕ) : Fin (n+1) :=
  section6StandingRank n (r+1)

/-- The two exterior contacts are absent under Definition 1.1. The drift is
that of the upper row in the adjacent pair. -/
def section6StandingCoeff (h : Standing I C (n+1)) (r : ℕ) : MultilevelUpperCoefficients :=
  section6IPSUpperCoefficients I (C.atLevel (n+1) ((section6StandingUpperRank n r).val+1))
    (fun x => x + x^2) edgeQuadraticYWModulus
    (Classical.choose (section6_standingNoise h)) (Classical.choose_spec (section6_standingNoise h))

/-- The common charts and Feller tests for all literal adjacent rows. -/
def section6StandingRegular (h : Standing I C (n+1)) (r : ℕ) :
    GTSourceRowRegularity I.carrier (section6StandingCoeff h r) :=
  section6IPSRowRegularity_of_standing h (section6StandingUpperRank n r)
    (Classical.choose h.2) 1 (ipsEdgeSourceData_of_standing h).anchor_mem one_pos
    (fun x => x + x^2) edgeQuadraticYWModulus
    (Classical.choose (section6_standingNoise h)) (Classical.choose_spec (section6_standingNoise h))

/-- The normalized lower Vandermonde over the product of upper scale factors. -/
def section6StandingLinks (h : Standing I C (n+1)) (r : ℕ) :
    Kernel (GTInteriorRow I.carrier (r+1)) (GTInteriorRow I.carrier r) :=
  let R := section6StandingRegular h r
  gtLowerLink R.regular R.c R.k (section6VandermondeWeight R.a (section6StandingCoeff h r).b R.c R.k)

instance section6StandingLinks_markov (h : Standing I C (n+1)) (r : ℕ) :
    IsMarkovKernel (section6StandingLinks h r) :=
  section6VandermondeLowerLink_isMarkov (section6StandingRegular h r).regular
    (section6StandingRegular h r).c_mem (section6StandingRegular h r).k_pos

theorem section6StandingLinks_apply (h : Standing I C (n+1)) (r : ℕ)
    (x : GTInteriorRow I.carrier (r+1)) :
    Measure.map Subtype.val (section6StandingLinks h r x) = InterlacingDiffusions.brownianMeasure x.val :=
  section6VandermondeLowerLink_apply (section6StandingRegular h r).regular
    (section6StandingRegular h r).c_mem (section6StandingRegular h r).k_pos x

theorem section6StandingCoeff_parameters (h : Standing I C (n+1)) {r : ℕ} (hr : r < n) :
    (section6StandingCoeff h r).σ = (fun x => Real.sqrt (2*C.a x)) ∧
      (section6StandingCoeff h r).b = (C.atLevel (n+1) (r+2)).b ∧
      (section6StandingCoeff h r).domain = I.carrier ∧
      (section6StandingCoeff h r).eL = none ∧ (section6StandingCoeff h r).eU = none := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  change (C.atLevel (n+1) ((section6StandingRank n (r+1)).val+1)).b = _
  rw [section6StandingRank_val_of_le (Nat.succ_le_of_lt hr)]


set_option maxHeartbeats 1600000 in
/-- The exact kernel compatibilities (33)–(34) of the source.
The lower rank uses the shifted primal diffusion and the upper rank
uses the literal original diffusion. -/
theorem section6StandingAdjacent (h : Standing I C (n+1)) (r : ℕ) (hr : r < n) :
    GTLiteralSourceAdjacent (hB₀ := drivers.1 0) (hBa₀ := drivers.2.1 0)
      (hind₀ := drivers.2.2.1 0) (section6StandingDoobRows h) (section6StandingLinks h)
      (section6StandingCoeff h) r (section6StandingRegular h r) := by
  let D := ipsEdgeSourceData_of_standing h
  let A := section6StandingCoeff h
  let R := section6StandingRegular h r
  let lo := section6StandingRank n r
  let hi := section6StandingUpperRank n r
  let L := C.atLevel (n+1) (lo.val+1)
  let J := C.atLevel (n+1) (hi.val+1)
  let rate := vandermondeEigenvalue L (r+1)
  have hlo : lo.val = r := section6StandingRank_val_of_le hr.le
  have hhi : hi.val = r+1 := section6StandingRank_val_of_le (Nat.succ_le_of_lt hr)
  have he : L.b = fun x => deriv R.a x + (A r).b x := by
    change (C.atLevel (n+1) (lo.val+1)).b =
      fun x => deriv C.a x + (C.atLevel (n+1) (hi.val+1)).b x
    rw [hlo,hhi]
    exact section6LevelDrift_eq C (n+1) r
  have hRate : rate + ((r+1 : ℕ) : ℝ) * J.b₁ = vandermondeEigenvalue J (r+2) := by
    change vandermondeEigenvalue (C.atLevel (n+1) (lo.val+1)) (r+1) +
      ((r+1 : ℕ) : ℝ) * (C.atLevel (n+1) (hi.val+1)).b₁ =
        vandermondeEigenvalue (C.atLevel (n+1) (hi.val+1)) (r+2)
    rw [hlo,hhi]
    exact section6LevelRate_eq C (n+1) r
  let U := constructedRankFamily D hi
  let H := constructedRankFamily D lo
  let F := section6TransportDrift he H
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular (drivers.1 0) (constructedBrownianDriverFiltration (Fin (n+1)))
    (drivers.2.1 0) (drivers.2.2.1 0) (fun A _ hA => hNull A hA)
    R.regular.dual R.c_mem D.exhaustion
  have hb : ContDiffOn ℝ 1 (A r).b I.carrier := by
    change ContDiffOn ℝ 1 J.b I.carrier
    unfold Coefficients.b
    fun_prop
  have hβ : ∀ z ∈ I.carrier, deriv (A r).b z = J.b₁ := by
    intro z _
    change deriv J.b z = J.b₁
    unfold Coefficients.b
    exact (((hasDerivAt_id z).const_mul J.b₁).add_const J.b₀).deriv.trans (mul_one _)
  refine .nonregular (section6NonregularSourceData R D.exhaustion U F G hNull rfl rfl hb J.b₁ hβ
    ‖2*J.a₂-J.b₁‖₊ (dualDrift_lipschitz J).lipschitzOnWith rate ?_ ?_ rfl)
  · intro s t _
    change actualFellerKMDoobKernel H (scalarRegularOfPositive I L h.1) hNull D.anchor_mem one_pos
      (t-s) (fellerDoobEigenvalue rate (t-s)) section6PrimalWeight =
        actualFellerKMDoobKernel F R.regular.edgeShift hNull R.c_mem R.k_pos
          (t-s) (fellerDoobEigenvalue rate (t-s)) section6PrimalWeight
    exact (section6TransportDrift_doob he H _ _ hNull D.anchor_mem one_pos (t-s)
      (fellerDoobEigenvalue rate (t-s)) _).symm
  · intro s t _
    change actualFellerKMDoobKernel U R.regular hNull R.c_mem R.k_pos (t-s)
      (fellerDoobEigenvalue (vandermondeEigenvalue J (r+2)) (t-s)) section6PrimalWeight =
        actualFellerKMDoobKernel U R.regular hNull R.c_mem R.k_pos (t-s)
          (fellerDoobEigenvalue (rate + ((r+1 : ℕ) : ℝ) * J.b₁) (t-s)) section6PrimalWeight
    rw [hRate]


theorem section6StandingDoobRows_elapsed (h : Standing I C (n+1)) (r : ℕ) (s t : ℝ≥0) :
    (section6StandingDoobRows h r).kernel s t = (section6StandingDoobRows h r).kernel 0 (t-s) := by
  simp only [section6StandingDoobRows, section6ActualIPSDoobTransitions,
    OneWallRegularTwoLevelStage.elapsedTransitionFamily, tsub_zero]

/-- The chosen top kernel is (24), with the actual transition density at
the highest level. -/
theorem section6StandingDoobRows_topDensity (h : Standing I C (n+1))
    (s t : ℝ≥0) (hst : s < t) (x : GTInteriorRow I.carrier n) :
    Measure.map Subtype.val ((section6StandingDoobRows h n).kernel s t x) =
      (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal
        (doobDensity C ((ipsEdge_constructedLevelTransitions h) (Fin.last n)).density
          (t-s : ℝ≥0) x.val y)) := by
  have hRank : section6StandingRank n n = Fin.last n :=
    Fin.ext (section6StandingRank_val_of_le le_rfl)
  let D := ipsEdgeSourceData_of_standing h
  let H := constructedRankFamily D (Fin.last n)
  let J := C.atLevel (n+1) ((Fin.last n).val+1)
  let p : ScalarDensity := ((ipsEdge_constructedLevelTransitions h) (Fin.last n)).density
  have hTop : J = C := by cases C; simp [J,Coefficients.atLevel]
  unfold section6StandingDoobRows
  rw [hRank]
  calc
    _ = (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal
        (doobDensity J p (t-s : ℝ≥0) x.val y)) :=
      section6ActualIPSDoobKernel_map h (Fin.last n) H hNull D.anchor_mem one_pos
        (tsub_pos_of_lt hst) x
    _ = _ := congrArg (fun c => (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal
      (doobDensity c p (t-s : ℝ≥0) x.val y))) hTop

/-- The original independently initialized array, with the exact top
semigroup and original-driver equations, for any strict top probability. -/
structure Section6StandingReference (h : Standing I C (n+1))
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] where
  z : ∀ r, GTInteriorRow I.carrier r
  noise : ∀ r, Section6CanonicalSample (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n) → GTPhysicalPath r
  ref : GTReferenceFamily (section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n))
    (section6CanonicalFiltration (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n))
  equations :
    let m := ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n
    let c := section6CanonicalDriver_contract m
    GTReferenceThrough (B := section6CanonicalDriver m) (hB := c.1) (hBa := c.2.1) (hind := c.2.2.1)
      z I.isOpen_carrier (section6StandingDoobRows h) (section6StandingLinks h)
      (section6CanonicalInitial m z) noise (section6StandingCoeff h) n n ref
  gibbs :
    GTProposition31Conclusion (μ := section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n))
      z (section6StandingDoobRows h) (section6StandingLinks h) n ν ref.raw
      (fun r t => ((ref r).adapted t).mono
        ((section6CanonicalFiltration (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)).le t))
  bottom :
    let m := ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n
    let c := section6CanonicalDriver_contract m
    let B := section6CanonicalDriver m
    let F := section6CanonicalFiltration m
    ∀ T, Nonempty (GTSuppliedBottomPrefix (section6CanonicalMeasure m) (B 0 0) (c.1 0 0)
      F (c.2.1 0 0) (c.2.2.1 0 0) C.a (C.atLevel (n+1) 1).b
      (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T))

set_option maxHeartbeats 1200000 in
/-- The bottom scalar source, all adjacent compatibilities and the Gibbs
initialization of Proposition 6.1 are obtained from Definition 1.1. -/
theorem section6_existsStandingReference (h : Standing I C (n+1))
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] :
    Nonempty (Section6StandingReference h ν) := by
  let D := ipsEdgeSourceData_of_standing h
  obtain ⟨z⟩ := section6ExistsDefaultInteriorRows I.isOpen_carrier D.anchor_mem
  let m := ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n
  let j := section6StandingRank n 0
  let H := constructedRankFamily D j
  have hR : j.val + 1 = 1 := by simp [j]
  let R₀ := scalarRegularOfPositive I (C.atLevel (n+1) (j.val+1)) h.1
  let c := section6CanonicalDriver_contract m
  let d := section6CanonicalInitial_contract m z
  let B := section6CanonicalDriver m
  let F := section6CanonicalFiltration m
  let ξ := section6CanonicalInitial m z
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular (c.1 0 0) F (c.2.1 0 0)
    (c.2.2.1 0 0) (fun A _ hA => d.2.2.2.2 A hA) R₀ D.anchor_mem D.exhaustion
  obtain ⟨v, hv, hFeller⟩ := ipsEdge_fellerSigma_of_standing h D.anchor_mem one_pos
  have hOne := bottomInteriorTransition_mass_one_of_both_inaccessible G R₀ D.anchor_mem
    one_pos hv (hFeller j).1 (hFeller j).2
  have hK₀ (s t : ℝ≥0) (_ : s ≤ t) : (section6StandingDoobRows h 0).kernel s t =
      scalarBottomRowKernel (G.interiorTransition R₀ (t-s)) := by
    rw [show section6StandingDoobRows h 0 = section6ActualIPSDoobTransitions h j H hNull
      D.anchor_mem one_pos 0 from rfl,
      section6ActualIPSDoobTransitions_rankOne h j H hNull D.anchor_mem one_pos s t,
      section6ScalarInteriorTransition_eq_across_bases H R₀ hNull d.2.2.2.2 D.anchor_mem G]
  have hRow (r : ℕ) (hr : r < n) := (section6StandingAdjacent h r hr).discharge
    (B := B) (hB := c.1) (hBa := c.2.1) (hind := c.2.2.1)
    z I.isOpen_carrier ξ (fun k => (d.1 k).mono (F.le 0) le_rfl) n hr ν d.2.1
  obtain ⟨noise, ref, hRef, hLaw, hBottom⟩ :=
    section6ExistsReference_of_verified_source_kernels (B := B) (hB := c.1)
      (hBa := c.2.1) (hind := c.2.2.1) z I.isOpen_carrier (section6StandingDoobRows h)
      (section6StandingLinks h) ξ (section6StandingCoeff h) n G R₀ hOne hK₀
      (fun r _ => section6StandingRegular h r) (fun r hr => (hRow r hr).1)
      (fun r hr => (hRow r hr).2) d.1 ν d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  refine ⟨⟨z, noise, ref, hRef, ?_, ?_⟩⟩
  · exact section6Reference_proposition31 z I.isOpen_carrier (section6StandingDoobRows h)
      (section6StandingLinks h) ξ (section6StandingCoeff h) n noise ref hRef ν hLaw
  · have hDrift : (C.atLevel (n+1) (j.val+1)).b = (C.atLevel (n+1) 1).b := by rw [hR]
    have hDiffusion : (C.atLevel (n+1) (j.val+1)).a = C.a := rfl
    simpa only [hDrift, hDiffusion] using hBottom

end ExactSolIPS.Reuse
