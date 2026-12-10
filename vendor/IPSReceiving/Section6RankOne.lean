import Section6ActualSemigroups
import Section6EdgeConsumer

/-! The one-particle instance of (97)–(98). The Gibbs fibre below the sole
coordinate is empty and both reflected systems have the same free particle. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

private theorem section6_rankOne_edgeDensity {I : Interval} {C : Coefficients}
    (d : Direction) (p : LevelTransitions I C 1) (t : ℝ) (x y : Fin 1 → ℝ) :
    reflectedTransitionDeterminant d p t x y = doobDensity C (p 0).density t x y := by
  unfold reflectedTransitionDeterminant doobDensity
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  have hV (z : Fin 1 → ℝ) : vandermonde z = 1 := by
    simp [vandermonde, Fin.eq_zero]
  rw [hV x,hV y]
  simp only [vandermondeEigenvalue,Nat.cast_one,sub_self,mul_zero,zero_mul,zero_div,
    Real.exp_zero,one_mul,div_one]
  change reflectedDifferintegral d I 0 0 ((p 0).density t (x 0)) (y 0) = _
  cases d <;> simp [reflectedDifferintegral,leftDifferintegral,leftIntegral,rightIntegral]

private theorem section6_rankOne_reference {I : Interval} (d : Direction) :
    reflectedTransitionMeasure d I 1 = chamberLebesgue I 1 := by
  rw [reflectedTransitionMeasure_eq_strict]
  rw [chamberLebesgue, ← volume_pi]
  congr 1
  ext x
  have hMono : StrictMono (x : Fin 1 → ℝ) := by intro i j h; omega
  have hAnti : StrictAnti (x : Fin 1 → ℝ) := by intro i j h; omega
  cases d <;> simp [strictReflectedTransitionChamber,strictChamber,hMono,hAnti]

/-- The deterministic link at rank one is the projection of the empty
lower fibre. Both transition families have the same scalar density. -/
theorem section6_proposition65_rankOne_of_rows {I : Interval} {C : Coefficients}
    (h : Standing I C 1) (P : MarkovTransitionFamily (GTInteriorRow I.carrier 0))
    (S : Direction → MarkovTransitionFamily (GTPhysicalRow 0))
    (hP :
      (∀ (s t : ℝ≥0), s < t → ∀ x,
        Measure.map Subtype.val (P.kernel s t x) = (chamberLebesgue I 1).withDensity
          (fun y => ENNReal.ofReal (doobDensity C
            ((ipsEdge_constructedLevelTransitions h) 0).density (t-s : ℝ≥0) x.val y))))
    (hS : ∀ (d : Direction) (s t : ℝ≥0), s < t → ∀ x, d.chamber I x →
        (S d).kernel s t x = (reflectedTransitionMeasure d I 1).withDensity
          (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
            (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) x y))) :
      ∀ (d : Direction) (t : ℝ≥0),
        section6EdgeLink (lowerRowsLink
          (fun k => (0 : Kernel (GTInteriorRow I.carrier (k+1)) (GTInteriorRow I.carrier k))) 0) d
            ∘ₖ P.kernel 0 t =
          (S d).kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink
            (fun k => (0 : Kernel (GTInteriorRow I.carrier (k+1)) (GTInteriorRow I.carrier k))) 0) d := by
  classical
  intro d t
  let G : Kernel (GTInteriorRow I.carrier 0) (LowerRows (GTInteriorRow I.carrier) 0) :=
    lowerRowsLink (fun _ => 0) 0
  let L : Kernel (GTInteriorRow I.carrier 0) (GTPhysicalRow 0) :=
    Kernel.deterministic Subtype.val measurable_subtype_coe
  have hLink : section6EdgeLink G d = L := by
    rw [section6EdgeLink, section6PinnedGibbs]
    have hG : G = Kernel.deterministic (fun _ => PUnit.unit) measurable_const := by
      ext x
      rfl
    rw [hG, Kernel.id, Kernel.deterministic_prod_deterministic]
    simp only [← Kernel.deterministic_comp_eq_map (show Measurable
      (section6EdgeProjection d 0 ∘ mapRowArray (Row := GTInteriorRow I.carrier)
        (Physical := GTPhysicalRow) (fun _ => Subtype.val) 0) from
        (measurable_section6EdgeProjection d 0).comp
          (measurable_mapRowArray _ (fun _ => measurable_subtype_coe) 0))]
    rw [Kernel.deterministic_comp_deterministic]
    congr 1
    funext x i
    cases d
    · change x.val (Fin.last 0) = x.val i
      exact congrArg x.val (by omega)
    · change x.val 0 = x.val i
      exact congrArg x.val (by omega)
  change section6EdgeLink G d ∘ₖ P.kernel 0 t = (S d).kernel 0 t ∘ₖ section6EdgeLink G d
  rw [hLink]
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [P.identity,(S d).identity,Kernel.comp_id,Kernel.id_comp]
  · apply Kernel.ext
    intro x
    rw [show L = Kernel.deterministic Subtype.val measurable_subtype_coe from rfl,
      Kernel.deterministic_comp_eq_map, Kernel.map_apply _ measurable_subtype_coe,
      Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, hP 0 t ht x, hS d 0 t ht x.val]
    · rw [section6_rankOne_reference]
      simp_rw [section6_rankOne_edgeDensity]
    · refine ⟨x.property.2,?_⟩
      cases d <;> intro i j _
      · have he : i = j := by omega
        rw [he]
      · have he : i = j := by omega
        rw [he]

/-- The one-particle case of Proposition 6.5 for both directions. -/
theorem section6_proposition65_rankOne {I : Interval} {C : Coefficients}
    (h : Standing I C 1) :
    ∃ (P : MarkovTransitionFamily (GTInteriorRow I.carrier 0))
      (S : Direction → MarkovTransitionFamily (GTPhysicalRow 0)),
      (∀ (s t : ℝ≥0), s < t → ∀ x,
        Measure.map Subtype.val (P.kernel s t x) = (chamberLebesgue I 1).withDensity
          (fun y => ENNReal.ofReal (doobDensity C
            ((ipsEdge_constructedLevelTransitions h) 0).density (t-s : ℝ≥0) x.val y))) ∧
      (∀ (d : Direction) (s t : ℝ≥0), s < t → ∀ x, d.chamber I x →
        (S d).kernel s t x = (reflectedTransitionMeasure d I 1).withDensity
          (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
            (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) x y))) ∧
      ∀ (d : Direction) (t : ℝ≥0),
        section6EdgeLink (lowerRowsLink
          (fun k => (0 : Kernel (GTInteriorRow I.carrier (k+1)) (GTInteriorRow I.carrier k))) 0) d
            ∘ₖ P.kernel 0 t =
          (S d).kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink
            (fun k => (0 : Kernel (GTInteriorRow I.carrier (k+1)) (GTInteriorRow I.carrier k))) 0) d := by
  classical
  obtain ⟨P, _, hP⟩ := section6_exists_strictDoobMarkovFamily (n := 0) h
  choose S hS using fun d => section6_exists_reflectedMarkovFamily (n := 0) h d
  exact ⟨P, S, hP, hS, section6_proposition65_rankOne_of_rows h P S hP hS⟩

end ExactSolIPS.Reuse
