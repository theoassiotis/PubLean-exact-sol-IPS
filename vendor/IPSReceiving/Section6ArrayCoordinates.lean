import Section6GibbsJoint
import ExactSolIPS.ReflectedArrayMarginal

                                                                           
                                                              

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

/-- Put the recursive physical rows into the growing order used by the
existing triangular array dictionary. -/
def section6RowsHistoryEquiv :
    ∀ n, (GTPhysicalRow n × LowerRows GTPhysicalRow n) ≃ᵐ RightArrayHistory (n+1)
  | 0 => MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.ofUniqueOfUnique PUnit Unit).prodCongr (MeasurableEquiv.refl _))
  | n+1 => MeasurableEquiv.prodComm.trans
      ((section6RowsHistoryEquiv n).prodCongr (MeasurableEquiv.refl _))

/-- Interpret the recursive row tuple as the array of sites in (45). -/
def section6RowsArrayEquiv (n : ℕ) :
    (GTPhysicalRow n × LowerRows GTPhysicalRow n) ≃ᵐ ReflectedArray (n+1) :=
  (section6RowsHistoryEquiv n).trans (rightHistoryArrayEquiv (n+1))

@[simp] theorem section6RowsArrayEquiv_top (n : ℕ) (a : GTPhysicalRow n × LowerRows GTPhysicalRow n) :
    reflectedArrayTop (section6RowsArrayEquiv n a) = a.1 := by
  have h := reflectedArrayRow_rightHistoryFlatten_self (n+1) (section6RowsHistoryEquiv n a)
  change reflectedArrayTop (section6RowsArrayEquiv n a) = _ at h
  convert h using 1
  cases n <;> rfl

theorem section6RowsArrayEquiv_lower (n : ℕ)
    (a : GTPhysicalRow (n+1) × LowerRows GTPhysicalRow (n+1)) (r : ℕ) (hr : r ≤ n+1) :
    reflectedArrayRow (section6RowsArrayEquiv (n+1) a) r =
      reflectedArrayRow (section6RowsArrayEquiv n a.2) r :=
  reflectedArrayRow_rightHistoryFlatten_lower (n+1) (section6RowsHistoryEquiv (n+1) a) r hr

private def section6HistoryVolume : ∀ m, Measure (RightArrayHistory m)
  | 0 => Measure.dirac ()
  | m+1 => (section6HistoryVolume m).prod (volume : Measure (Fin (m+1) → ℝ))

private instance section6HistoryVolume_sigmaFinite : ∀ m, SigmaFinite (section6HistoryVolume m)
  | 0 => inferInstanceAs (SigmaFinite (Measure.dirac ()))
  | m+1 => by
      let := section6HistoryVolume_sigmaFinite m
      change SigmaFinite ((section6HistoryVolume m).prod (volume : Measure (Fin (m+1) → ℝ)))
      infer_instance

private theorem section6RowsHistoryEquiv_measurePreserving :
    ∀ n, MeasurePreserving (section6RowsHistoryEquiv n)
      ((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)) (section6HistoryVolume (n+1))
  | 0 => by
      have hu : MeasurePreserving (MeasurableEquiv.ofUniqueOfUnique PUnit Unit)
          (Measure.dirac PUnit.unit) (Measure.dirac ()) :=
        ⟨(MeasurableEquiv.ofUniqueOfUnique PUnit Unit).measurable,
          Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique PUnit Unit).measurable _⟩
      exact (hu.prod (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
  | n+1 => ((section6RowsHistoryEquiv_measurePreserving n).prod
      (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap

private theorem section6HistoryFlatten_measurePreserving (m : ℕ) :
    MeasurePreserving (rightHistoryFlatten m) (section6HistoryVolume m)
      (volume : Measure (ReflectedArray m)) := by
  induction m with
  | zero =>
      refine ⟨measurable_rightHistoryFlatten 0, ?_⟩
      change Measure.map (rightHistoryFlatten 0) (Measure.dirac ()) = _
      rw [volume_pi, Measure.map_dirac' (measurable_rightHistoryFlatten 0),
        Measure.pi_of_empty _ (rightHistoryFlatten 0 ())]
  | succ m ih =>
      refine ⟨measurable_rightHistoryFlatten (m+1), ?_⟩
      rw [volume_pi]
      symm
      apply Measure.pi_eq
      intro s hs
      rw [Measure.map_apply (measurable_rightHistoryFlatten (m+1)) (MeasurableSet.univ_pi hs)]
      let sl (a : ReflectedArraySite m) := s ⟨a.1.castSucc,a.2⟩
      let st (i : Fin (m+1)) := s ⟨Fin.last m,i⟩
      have hPre : rightHistoryFlatten (m+1) ⁻¹' univ.pi s =
          (rightHistoryFlatten m ⁻¹' univ.pi sl) ×ˢ univ.pi st := by
        ext h
        simp only [mem_preimage, mem_univ_pi]
        constructor
        · intro hh
          exact ⟨fun a _ => by simpa only [rightHistoryFlatten, Fin.lastCases_castSucc, sl, Sigma.eta]
                        using! hh ⟨a.1.castSucc,a.2⟩,
            fun i _ => by simpa only [rightHistoryFlatten, Fin.lastCases_last, st] using hh ⟨Fin.last m,i⟩⟩
        · rintro ⟨hl,ht⟩ ⟨r,i⟩
          revert i
          refine Fin.lastCases ?_ (fun r => ?_) r
          · intro i
            simpa only [rightHistoryFlatten, Fin.lastCases_last, st] using ht i (mem_univ _)
          · intro i
            simpa only [rightHistoryFlatten, Fin.lastCases_castSucc, sl] using hl ⟨r,i⟩ (mem_univ _)
      change ((section6HistoryVolume m).prod volume) (rightHistoryFlatten (m+1) ⁻¹' univ.pi s) = _
      rw [hPre, Measure.prod_prod, ← Measure.map_apply (measurable_rightHistoryFlatten m)
        (MeasurableSet.univ_pi (fun a => hs ⟨a.1.castSucc,a.2⟩)), ih.map_eq, volume_pi, volume_pi,
        Measure.pi_pi _ _, Measure.pi_pi _ _]
      conv_rhs => rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
      rw [Fintype.prod_sigma]
      rfl

/-- The row reversal and triangular reindexing have unit Jacobian in the
sense of the product Lebesgue measures. -/
theorem section6RowsArrayEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (section6RowsArrayEquiv n)
      ((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n))
      (volume : Measure (ReflectedArray (n+1))) :=
  (section6HistoryFlatten_measurePreserving (n+1)).comp (section6RowsHistoryEquiv_measurePreserving n)

end ExactSolIPS.Reuse
