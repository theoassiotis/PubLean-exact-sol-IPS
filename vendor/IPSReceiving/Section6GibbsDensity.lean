import Section6ArrayCoordinates
import CanonicalCommonEntranceConsumer
import ExactSolIPS.Section6InverseExchange
import ExactSolIPS.EntranceFeller
import ExactSolIPS.ReflectedArrayMirror
import ExactSolIPS.DoobContinuity
import ExactSolIPS.NewtonMeanValue
import InterlacingDiffusions.Analysis.OrderedChamberIntegral

/-! Identify the Gibbs law in (101) with the actual explicit array density
inside the inverse in (105). The weak and half-open fibres agree almost
everywhere for the physical array reference. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

def section6WeakInterlaces {N : ℕ} (A : ReflectedArray N) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < N → unequalInterlaces (reflectedArrayRow A (m+1)) (reflectedArrayRow A m)

theorem section6Fibre_iff_weakInterlaces :
    ∀ (n : ℕ) (a : GTPhysicalRow n × LowerRows GTPhysicalRow n),
      a.2 ∈ section6LowerRowsSet n a.1 ↔ section6WeakInterlaces (section6RowsArrayEquiv n a)
  | 0, a => by
      constructor
      · intro _ m hm hmN
        omega
      · intro _
        exact mem_univ _
  | n+1, a => by
      change (a.2.1 ∈ fibre a.1 ∧ a.2.2 ∈ section6LowerRowsSet n a.2.1) ↔ _
      rw [mem_fibre_iff, section6Fibre_iff_weakInterlaces n a.2]
      let A := section6RowsArrayEquiv (n+1) a
      let A₀ := section6RowsArrayEquiv n a.2
      have hTop : reflectedArrayRow A (n+2) = a.1 := section6RowsArrayEquiv_top (n+1) a
      have hSecond : reflectedArrayRow A (n+1) = a.2.1 :=
        (section6RowsArrayEquiv_lower n a (n+1) le_rfl).trans (section6RowsArrayEquiv_top n a.2)
      constructor
      · rintro ⟨ht,hl⟩ m hm hmN
        change unequalInterlaces (reflectedArrayRow A (m+1)) (reflectedArrayRow A m)
        by_cases he : m = n+1
        · subst m
          rw [hTop,hSecond]
          exact ht
        · have hk : m < n+1 := by omega
          rw [section6RowsArrayEquiv_lower n a (m+1) (Nat.succ_le_of_lt hk),
            section6RowsArrayEquiv_lower n a m hk.le]
          exact hl m hm hk
      · intro h
        have ht := h (n+1) (Nat.succ_pos _) (Nat.lt_succ_self _)
        change unequalInterlaces (reflectedArrayRow A (n+2)) (reflectedArrayRow A (n+1)) at ht
        rw [hTop,hSecond] at ht
        refine ⟨ht, fun m hm hk => ?_⟩
        have hs := h m hm (hk.trans (Nat.lt_succ_self _))
        rw [section6RowsArrayEquiv_lower n a (m+1) (Nat.succ_le_of_lt hk),
          section6RowsArrayEquiv_lower n a m hk.le] at hs
        exact hs

private theorem section6Array_rows_mem_of_fibre (I : Interval) :
    ∀ (n : ℕ) (a : GTPhysicalRow n × LowerRows GTPhysicalRow n),
      (∀ i, a.1 i ∈ I.carrier) → a.2 ∈ section6LowerRowsSet n a.1 →
      ∀ r ≤ n+1, ∀ i : Fin r, reflectedArrayRow (section6RowsArrayEquiv n a) r i ∈ I.carrier
  | 0, a, hx, _, r, hr, i => by
      have he : r = 1 := by have := i.isLt; omega
      subst r
      change reflectedArrayTop (section6RowsArrayEquiv 0 a) i ∈ I.carrier
      rw [section6RowsArrayEquiv_top]
      exact hx i
  | n+1, a, hx, ha, r, hr, i => by
      by_cases he : r = n+2
      · subst r
        change reflectedArrayTop (section6RowsArrayEquiv (n+1) a) i ∈ I.carrier
        rw [section6RowsArrayEquiv_top]
        exact hx i
      · have hr' : r ≤ n+1 := by omega
        rw [section6RowsArrayEquiv_lower n a r hr']
        have ha' : a.2.1 ∈ fibre a.1 ∧ a.2.2 ∈ section6LowerRowsSet n a.2.1 := ha
        have hlo (j : Fin (n+1)) : a.2.1 j ∈ I.carrier := by
          exact I.convex_carrier.ordConnected.out (hx j.castSucc) (hx j.succ)
            ((mem_fibre_iff.mp ha'.1) j)
        exact section6Array_rows_mem_of_fibre I n a.2 hlo ha'.2 r hr' i

theorem section6Array_weak_iff_halfOpen {N : ℕ} {A : ReflectedArray N}
    (hA : Function.Injective A) : section6WeakInterlaces A ↔ ReflectedArrayInterlaces A := by
  refine ⟨fun h m hm hN i => ⟨?_, (h m hm hN i).2⟩,
    fun h m hm hN i => ⟨(h m hm hN i).1.le, (h m hm hN i).2⟩⟩
  exact lt_of_le_of_ne (h m hm hN i).1
    (reflectedArrayRow_ne_next_of_injective A hA hm hN i i.castSucc).symm

/-- The exact reference transformation reduces the array-law formula to
equality of weights almost everywhere in flat coordinates. -/
theorem section6_mapRowsArray_withDensity (n : ℕ)
    (f : GTPhysicalRow n × LowerRows GTPhysicalRow n → ℝ≥0∞) (hf : Measurable f) :
    (((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)).withDensity f).map
      (section6RowsArrayEquiv n) =
      (volume : Measure (ReflectedArray (n+1))).withDensity (f ∘ (section6RowsArrayEquiv n).symm) := by
  let e := section6RowsArrayEquiv n
  let μ := (volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)
  have h := section6RowsArrayEquiv_measurePreserving n
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  change _ = ∫⁻ a, s.indicator (f ∘ e.symm) a ∂(volume : Measure (ReflectedArray (n+1)))
  rw [← h.lintegral_comp ((hf.comp e.symm.measurable).indicator hs)]
  apply lintegral_congr
  intro a
  change (e ⁻¹' s).indicator f a = s.indicator (f ∘ e.symm) (e a)
  by_cases ha : e a ∈ s <;> simp [ha]

private theorem section6FibreNormalizer_succ (n : ℕ) :
    section6FibreNormalizer (n+1) = section6FibreFactorial n := by
  induction n with
  | zero => simp [section6FibreNormalizer, section6FibreFactorial]
  | succ n ih =>
      rw [section6FibreNormalizer, Finset.prod_Ico_succ_top (by omega), ← section6FibreNormalizer, ih,
        section6FibreFactorial, mul_comm]

theorem section6_levelDensity_top {I : Interval} {C : Coefficients} {n : ℕ}
    (p : LevelTransitions I C (n+1)) :
    levelDensity p (n+1) = (p (Fin.last n)).density := by
  have h : 0 < n+1 ∧ n+1 ≤ n+1 := ⟨Nat.succ_pos _,le_rfl⟩
  simp only [levelDensity, dite_eq_left h]
  rfl

private theorem section6_doobDensity_measurableOn {I : Interval} {C : Coefficients} {n : ℕ}
    (p : LevelTransitions I C (n+1)) {t : ℝ} (ht : 0 < t)
    (x : GTInteriorRow I.carrier n) :
    Measurable (fun y : {y : GTPhysicalRow n | strictChamber I y} =>
      ENNReal.ofReal (doobDensity C (levelDensity p (n+1)) t x.val y.val)) := by
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  let i : Fin (n+1) := Fin.last n
  have hi : C.atLevel (n+1) (i.val+1) = C := by cases C; simp [i, Coefficients.atLevel]
  let q : ScalarDensity := (p i).density
  have hc : ContinuousOn (doobDensity (C.atLevel (n+1) (i.val+1)) q t x.val)
      {y | strictChamber I y} := continuousOn_doobDensity_end (p i) t ht x.val x.property.2
  have hc' : ContinuousOn (doobDensity C q t x.val) {y | strictChamber I y} := by
    rwa [hi] at hc
  rw [section6_levelDensity_top]
  exact continuousOn_iff_continuous_domRestrict.mp hc'


/-- The pinned Gibbs product after a strict top-row transition, in the
triangular sites used by (45). -/
def section6FlatJointLaw {I : Set ℝ} {n : ℕ}
    (κ : Measure (GTInteriorRow I n))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j)) :
    Measure (ReflectedArray (n+1)) :=
  ((κ ⊗ₘ lowerRowsLink link n).map
    (mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n)).map
      (section6RowsArrayEquiv n)

private theorem section6_reference_eq_restrict (I : Interval) (N : ℕ) :
    reflectedArrayReference I N =
      (volume : Measure (ReflectedArray N)).restrict {A | ∀ i, A i ∈ I.carrier} := by
  rw [reflectedArrayReference, volume_pi, ← Measure.restrict_pi_pi]
  congr 1
  ext a
  simp

private theorem section6_measurableSet_arrayCarrier (I : Interval) (N : ℕ) :
    MeasurableSet {A : ReflectedArray N | ∀ i, A i ∈ I.carrier} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) I.measurableSet_carrier

private theorem section6_volume_ae_injective (N : ℕ) :
    ∀ᵐ A ∂(volume : Measure (ReflectedArray N)), Function.Injective A := by
  rw [volume_pi]
  let e := Fintype.equivFin (ReflectedArraySite N)
  have hp := measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card (ReflectedArraySite N)) => (volume : Measure ℝ)) e
  have h := hp.quasiMeasurePreserving.ae (ae_injective_pi_fin_real (volume : Measure ℝ) _)
  filter_upwards [h] with A hA a b hab
  apply e.injective
  exact hA (by
    simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using hab)

/-- Equation (105) as a density of the actual Doob transition followed by the
uniform interlacing link. The strict top-start row law is supplied by (24).
The use of the half-open support (46) is justified by removal of Lebesgue-null
coordinate contact planes. -/
theorem section6_jointLaw_eq_doobGibbsDensity {I : Interval} {C : Coefficients} {n : ℕ}
    (p : LevelTransitions I C (n+1)) {t : ℝ} (ht : 0 < t) (x : GTInteriorRow I.carrier n)
    (κ : Measure (GTInteriorRow I.carrier n)) [IsFiniteMeasure κ]
    (hTop : κ.map Subtype.val = (chamberLebesgue I (n+1)).withDensity
      (fun y => ENNReal.ofReal (doobDensity C (levelDensity p (n+1)) t x.val y)))
    (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (u : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j u) = brownianMeasure u.val) :
    section6FlatJointLaw κ link = (reflectedArrayReference I (n+1)).withDensity
      (fun A => ENNReal.ofReal (section6DoobGibbsDensity p t x.val A)) := by
  let T := {y : GTPhysicalRow n | strictChamber I y}
  let A := GTPhysicalRow n × LowerRows GTPhysicalRow n
  let e := section6RowsArrayEquiv n
  let d₀ (y : GTPhysicalRow n) := ENNReal.ofReal (doobDensity C (levelDensity p (n+1)) t x.val y)
  have hT : MeasurableSet T := (isOpen_strictChamber I (n+1)).measurableSet
  obtain ⟨d, hd, hExt⟩ := (MeasurableEmbedding.subtype_coe hT).exists_measurable_extend
    (section6_doobDensity_measurableOn p ht x) (fun _ => ⟨0⟩)
  have hD (y : GTPhysicalRow n) (hy : y ∈ T) : d y = d₀ y :=
    congrFun hExt (⟨y,hy⟩ : T)
  have hRow : κ.map Subtype.val = (chamberLebesgue I (n+1)).withDensity d := by
    rw [hTop]
    apply withDensity_congr_ae
    unfold chamberLebesgue
    filter_upwards [ae_restrict_mem hT (μ := Measure.pi fun _ : Fin (n+1) => (volume : Measure ℝ))]
      with y hy
    exact (hD y hy).symm
  let U : Set A := T ×ˢ univ
  have hU : MeasurableSet U := hT.prod MeasurableSet.univ
  have hProd : (chamberLebesgue I (n+1)).prod (section6LowerRowsVolume n) =
      ((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)).restrict U := by
    rw [chamberLebesgue, ← volume_pi, Measure.restrict_prod_eq_prod_univ]
  have hWeight : Measurable (section6PhysicalGibbsWeight d : A → ℝ≥0∞) := by
    unfold section6PhysicalGibbsWeight
    exact ((hd.comp measurable_fst).mul
      ((measurable_const.div InterlacingDiffusions.continuous_vandermonde.measurable).ennreal_ofReal.comp
        measurable_fst)).indicator (measurableSet_section6LowerRowsGraph n)
  let V := {a : ReflectedArray (n+1) | ∀ i, a i ∈ I.carrier}
  have hV : MeasurableSet V := section6_measurableSet_arrayCarrier I (n+1)
  rw [section6FlatJointLaw,
    section6_jointLaw_eq_physicalDensity κ (chamberLebesgue I (n+1)) d hd hRow link hLink,
    hProd, ← withDensity_indicator hU, section6_mapRowsArray_withDensity n _ (hWeight.indicator hU),
    section6_reference_eq_restrict, ← withDensity_indicator hV]
  apply withDensity_congr_ae
  filter_upwards [section6_volume_ae_injective (n+1)] with a ha
  let z := e.symm a
  have hEz : e z = a := e.apply_symm_apply a
  have hZ : z.1 = reflectedArrayTop a := by
    rw [← hEz, section6RowsArrayEquiv_top]
  have hFibre : z.2 ∈ section6LowerRowsSet n z.1 ↔ ReflectedArrayInterlaces a := by
    rw [section6Fibre_iff_weakInterlaces n z, hEz]
    exact section6Array_weak_iff_halfOpen ha
  have hEquiv : (z ∈ U ∧ z.2 ∈ section6LowerRowsSet n z.1) ↔ ReflectedArraySupport I a := by
    constructor
    · rintro ⟨hTop',hF⟩
      refine ⟨fun i => ?_, hFibre.mp hF⟩
      have hz : strictChamber I z.1 := hTop'.1
      have hi := section6Array_rows_mem_of_fibre I n z hz.1 hF (i.1.val+1)
        (Nat.succ_le_of_lt i.1.isLt) i.2
      rwa [hEz, reflectedArrayRow_site] at hi
    · intro hs
      have hz : strictChamber I z.1 := by
        rw [hZ]
        refine ⟨?_,hs.2.strictMono_top⟩
        intro j
        let i : ReflectedArraySite (n+1) := ⟨Fin.last n,j⟩
        have he : reflectedArrayTop a j = a i := reflectedArrayRow_site a i
        rw [he]
        exact hs.1 i
      exact ⟨⟨hz,mem_univ _⟩,hFibre.mpr hs.2⟩
  change U.indicator (section6PhysicalGibbsWeight d) z =
    V.indicator (fun a => ENNReal.ofReal (section6DoobGibbsDensity p t x.val a)) a
  classical
  by_cases hSup : ReflectedArraySupport I a
  · obtain ⟨hu,hf⟩ := hEquiv.mpr hSup
    have hv : a ∈ V := hSup.1
    have ht' : z.1 ∈ T := hu.1
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hv, section6PhysicalGibbsWeight_eq,
      ite_eq_left hf, hD z.1 ht', section6DoobGibbsDensity, ite_eq_left hSup, section6FibreNormalizer_succ, hZ]
    have hG : 0 ≤ section6FibreFactorial n / vandermonde (reflectedArrayTop a) :=
      div_nonneg (section6FibreFactorial_pos n).le (vandermonde_pos_of_strictMono hSup.2.strictMono_top).le
    have hFactor : InterlacingDiffusions.vandermonde (reflectedArrayTop a) =
        vandermonde (reflectedArrayTop a) := (congrFun ipsVandermonde_eq_upstream _).symm
    rw [hFactor, mul_comm (d₀ (reflectedArrayTop a)), ← ENNReal.ofReal_mul hG]
    congr 1
    apply mul_comm
  · have hZero : section6DoobGibbsDensity p t x.val a = 0 := by simp [section6DoobGibbsDensity, hSup]
    have hRhs : V.indicator (fun a => ENNReal.ofReal (section6DoobGibbsDensity p t x.val a)) a = 0 := by
      by_cases hv : a ∈ V <;> simp [hv,hZero]
    rw [hRhs]
    by_cases hu : z ∈ U
    · rw [Set.indicator_of_mem hu, section6PhysicalGibbsWeight_eq,
        ite_eq_right (fun hf => hSup (hEquiv.mp ⟨hu,hf⟩))]
    · rw [Set.indicator_of_notMem hu]

end ExactSolIPS.Reuse
