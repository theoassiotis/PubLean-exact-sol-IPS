module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestart

/-! Simultaneous positive-time strictness on the actual coincident-start basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] gaussianSequenceMeasure_probability completion_probability
attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

/-- The actual internal barriers are strictly ranked on the whole suffix
starting at a single positive time. -/
theorem coincidentRow_strict_after (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    ∀ᵐ p ∂P N, ∀ n, 1 ≤ n → n < N → ∀ u : ℝ≥0,
      StrictMono (coincidentRow N c n (s.val+u) p) := by
  obtain ⟨G,hG⟩ := exists_coincidentArray_restart N c s
  filter_upwards [G.law.1,hG] with p hNo hPath n hn₀ hn u
  have hC (j : BarrierRow N) : Continuous (fun t => G.ref.raw j.val t p) := by
    have he : (fun t => G.ref.raw j.val t p) = fun t => coincidentRow N c j.val (s.val+t) p :=
      funext (hPath j.val j.property.2.le)
    rw [he]
    exact (continuous_coincidentRow N c j.val p).comp (continuous_const.add continuous_id)
  have hi := (gtFirstBarrierCollisionTime_eq_top_iff G.ref.raw N p hC).mp hNo ⟨n,hn₀,hn⟩ u
  change Function.Injective ((G.ref n).path u p) at hi
  rw [hPath n hn.le u] at hi
  exact (closedGTMap_ordered (coincidentInputs N c p) n (s.val+u)).strictMono_of_injective hi

private def restartTime (j : ℕ) : PositiveBrownianTime :=
  ⟨⟨spacing j,(spacing_pos j).le⟩,by exact_mod_cast spacing_pos j⟩

private theorem exists_restartTime_le (t : ℝ≥0) (ht : 0 < t) : ∃ j, (restartTime j).val ≤ t := by
  have htr : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨j,hj⟩ := ((tendsto_order.mp spacing_tendsto).2 _ htr).exists
  exact ⟨j,show (restartTime j).val ≤ t from NNReal.coe_le_coe.mp hj.le⟩

/-- One probability-one set supports every strictly positive time and every
internal barrier of the actual closed array. -/
theorem coincidentRow_barriers_strict_all_positive (N : ℕ) (c : ℝ) :
    ∀ᵐ p ∂P N, ∀ n, 1 ≤ n → n < N → ∀ t : ℝ≥0, 0 < t → StrictMono (coincidentRow N c n t p) := by
  filter_upwards [ae_all_iff.mpr (fun j => coincidentRow_strict_after N c (restartTime j))] with p hp n hn₀ hn t ht
  obtain ⟨j,hj⟩ := exists_restartTime_le t ht
  simpa only [add_tsub_cancel_of_le hj] using hp j n hn₀ hn (t-(restartTime j).val)

/-- Embed the driver coordinates of all smaller rows in the array with one
additional row. -/
def lowerDriverIndex (N : ℕ) : BrownianGTDriverIndex N ↪ BrownianGTDriverIndex (N+1) where
  toFun j := ⟨j.1.castSucc,j.2⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi : i = i' := Fin.ext (congrArg (fun (x : BrownianGTDriverIndex (N+1)) => x.1.val) h)
    subst i'
    have hj : j = j' := (Sigma.mk.inj_iff.mp h).2.eq
    subst j'
    rfl

/-- Project the completed driver sample by forgetting the highest row. -/
def lowerDrivers (N : ℕ) (p : Driver (N+1)) : Driver N := fun i => p (lowerDriverIndex N i)

private theorem measurePreserving_pi_reindex_embedding {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (e : I ↪ J) :
    MeasurePreserving (fun (p : J → E) (i : I) => p (e i))
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  classical
  let S : J → Prop := fun j => j ∈ range e
  let _ : Fintype (Subtype S) := Subtype.fintype S
  let g : I ≃ Subtype S := Equiv.ofInjective e e.injective
  have hF := measurePreserving_piEquivPiSubtypeProd (α := fun _ : J => E) (fun _ => μ) S
  have hProj := (measurePreserving_fst (μ := Measure.pi (fun _ : Subtype S => μ))
    (ν := Measure.pi (fun _ : {j // ¬ S j} => μ))).comp hF
  have hReindex := measurePreserving_piCongrLeft (α := fun _ : I => E) (fun _ => μ) g.symm
  convert hReindex.comp hProj using 1
  funext p i
  change p (e i) = (MeasurableEquiv.piCongrLeft (fun _ : I => E) g.symm
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => E) S p).1)) i
  rw [← g.symm_apply_apply i, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [g.symm_apply_apply]
  rfl

/-- Projection preserves the actual completed finite Brownian driver laws. -/
theorem lowerDrivers_measurePreserving (N : ℕ) :
    MeasurePreserving (lowerDrivers N) (P (N+1)) (P N) := by
  let Q := gaussianSequenceMeasure
  have hc := measurePreserving_of_completion
    (measurePreserving_pi_reindex_embedding Q.completion (lowerDriverIndex N))
  exact hc

private theorem lowerDriverIndex_read (N n : ℕ) (hn : n ≤ N) (i : Fin (n+1)) :
    lowerDriverIndex N (brownianGTDriverIndex N n i) = brownianGTDriverIndex (N+1) n i := by
  simp [brownianGTDriverIndex,hn,hn.trans (Nat.le_succ N),lowerDriverIndex]

/-- Lower physical paths agree with their versions on the larger basis,
simultaneously through all retained times and rows. -/
theorem lowerDrivers_coincidentRow_ae (N : ℕ) (c : ℝ) :
    ∀ᵐ p ∂P (N+1), ∀ n ≤ N, ∀ t, coincidentRow N c n t (lowerDrivers N p) = coincidentRow (N+1) c n t p := by
  filter_upwards [coincidentInputs_ae (N+1) c,
    (lowerDrivers_measurePreserving N).quasiMeasurePreserving.ae (coincidentInputs_ae N c)]
      with p hBig hSmall n hn t
  have hInputs (j : ℕ) (hj : j ≤ n) (i : Fin (j+1)) (u : ℝ≥0) :
      (coincidentInputs N c (lowerDrivers N p)).path j i u = (coincidentInputs (N+1) c p).path j i u := by
    rw [hBig j i u,hSmall j i u]
    change c + constructedBrownian u (p (lowerDriverIndex N (brownianGTDriverIndex N j i))) =
      c + constructedBrownian u (p (brownianGTDriverIndex (N+1) j i))
    rw [lowerDriverIndex_read N j (hj.trans hn) i]
  funext i
  have h := closedGTMap_stability (coincidentInputs N c (lowerDrivers N p)) (coincidentInputs (N+1) c p)
    (ε := 0) le_rfl t n (fun j hj j' u _ => by rw [hInputs j hj j' u,sub_self,abs_zero]) i t le_rfl
  simp only [mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

private theorem measurableSet_coincidentRow_strict_suffix (N : ℕ) (c : ℝ) (n : ℕ) (s : ℝ≥0) :
    MeasurableSet {p | ∀ u : ℝ≥0, StrictMono (coincidentRow N c n (s+u) p)} := by
  let X (u : ℝ≥0) := coincidentRow N c n (s+u)
  let ℱ := constructedBrownianDriverFiltration (BrownianGTDriverIndex N)
  have ha : StronglyAdapted (brownianGTShiftFiltration ℱ s) X := by
    intro u
    rw [brownianGTShiftFiltration_apply]
    exact coincidentRow_stronglyAdapted N c n (s+u)
  have hc (p : Driver N) : Continuous (fun u => X u p) :=
    (continuous_coincidentRow N c n p).comp (continuous_const.add continuous_id)
  let H := constructedBrownianGTDriver_shiftedBasis N s
  have hR := reflectedFirstCollisionTime_isStoppingTime X ha (Eventually.of_forall hc) H.null_initial
  have he : {p | ∀ u : ℝ≥0, StrictMono (coincidentRow N c n (s+u) p)} =
      (reflectedFirstCollisionTime X) ⁻¹' {⊤} := by
    ext p
    simp only [mem_ofPred_eq,mem_preimage,mem_singleton_iff]
    rw [reflectedFirstCollisionTime_eq_top_iff_injective X p (hc p)]
    exact ⟨fun h u => (h u).injective,
      fun h u => (closedGTMap_ordered (coincidentInputs N c p) n (s+u)).strictMono_of_injective (h u)⟩
  rw [he]
  exact (measurableSet_singleton ⊤).preimage hR.measurable'

/-- Every row, including the top, is strictly ranked at every positive time
on the original finite Brownian basis. -/
theorem coincidentRow_strict_all_positive (N : ℕ) (c : ℝ) :
    ∀ᵐ p ∂P N, ∀ n ≤ N, ∀ t : ℝ≥0, 0 < t → StrictMono (coincidentRow N c n t p) := by
  have h (j n : ℕ) : ∀ᵐ p ∂P N, n ≤ N → ∀ u : ℝ≥0,
      StrictMono (coincidentRow N c n ((restartTime j).val+u) p) := by
    by_cases hn : n ≤ N
    · suffices hh : ∀ᵐ p ∂P N, ∀ u : ℝ≥0,
          StrictMono (coincidentRow N c n ((restartTime j).val+u) p) from hh.mono fun _ h _ => h
      let hp := lowerDrivers_measurePreserving N
      rw [← hp.map_eq]
      apply (ae_map_iff hp.measurable.aemeasurable
        (measurableSet_coincidentRow_strict_suffix N c n (restartTime j).val)).mpr
      filter_upwards [coincidentRow_strict_after (N+1) c (restartTime j),
        lowerDrivers_coincidentRow_ae N c] with p hBig hRow u
      rw [hRow n hn]
      by_cases h₀ : n = 0
      · subst n
        intro i i' hij
        have hi : i.val < 1 := i.isLt
        have hi' : i'.val < 1 := i'.isLt
        exact (hij.ne (Fin.ext (by omega))).elim
      · exact hBig n (Nat.one_le_iff_ne_zero.mpr h₀) (Nat.lt_succ_of_le hn) u
    · exact Eventually.of_forall fun _ hN => (hn hN).elim
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (h j))] with p hp n hn t ht
  obtain ⟨j,hj⟩ := exists_restartTime_le t ht
  simpa only [add_tsub_cancel_of_le hj] using hp j n hn (t-(restartTime j).val)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
