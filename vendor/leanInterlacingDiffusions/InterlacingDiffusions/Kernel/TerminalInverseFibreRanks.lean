module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjectionEqual
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjectionUnequal
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences

/-! Weak ordered starts and almost everywhere strict terminal inverse fibres
in the exact source rank enumerations. -/

@[expose] public section
noncomputable section

open Function MeasureTheory Set

namespace InterlacingDiffusions

private theorem monotone_of_consecutive_ranks {K : Type*} {m : ℕ}
    (r : Fin m ≃ K) (f : K → ℝ)
    (h : ∀ i j, (r.symm i).val + 1 = (r.symm j).val → f i ≤ f j) :
    Monotone (f ∘ r) := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply h
    simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ]

theorem monotone_unequalFlowRankEquiv {n : ℕ} {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h : unequalInterlaces x y) : Monotone (Sum.elim x y ∘ unequalFlowRankEquiv n) := by
  apply monotone_of_consecutive_ranks
  intro p q hp
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [unequalFlowRankEquiv_symm_val, unequalFlowRank] at hp
  · omega
  · have he : i = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    simpa only [he, Sum.elim_inl, Sum.elim_inr, lower] using (h j).1
  · have he : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    simpa only [he, Sum.elim_inl, Sum.elim_inr, upper] using (h i).2
  · omega

theorem monotone_equalFlowRankEquiv {n : ℕ} {x y : Fin n → ℝ}
    (h : equalInterlaces x y) : Monotone (Sum.elim x y ∘ equalFlowRankEquiv n) := by
  apply monotone_of_consecutive_ranks
  intro p q hp
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [equalFlowRankEquiv_symm_val, equalFlowRank] at hp
  · omega
  · exact h.2 i j (by omega)
  · have he : i = j := Fin.ext (by omega)
    simpa only [he, Sum.elim_inl, Sum.elim_inr] using h.1 j
  · omega

theorem monotone_unequalInterlaces_Y {n : ℕ} {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h : unequalInterlaces x y) : Monotone y := by
  intro i j hij
  have hr : (unequalFlowRankEquiv n).symm (Sum.inr i) ≤
      (unequalFlowRankEquiv n).symm (Sum.inr j) := by
    simp only [Fin.le_def, unequalFlowRankEquiv_symm_val, unequalFlowRank] at hij ⊢
    omega
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr] using
    (monotone_unequalFlowRankEquiv h) hr

theorem monotone_equalInterlaces_Y {n : ℕ} {x y : Fin n → ℝ}
    (h : equalInterlaces x y) : Monotone y := by
  intro i j hij
  have hr : (equalFlowRankEquiv n).symm (Sum.inr i) ≤
      (equalFlowRankEquiv n).symm (Sum.inr j) := by
    simp only [Fin.le_def, equalFlowRankEquiv_symm_val, equalFlowRank] at hij ⊢
    omega
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr] using
    (monotone_equalFlowRankEquiv h) hr

/-- Coordinates stay in the scalar interior under any further fibre
restriction of the product interior reference measure. -/
theorem ae_coordinates_mem_terminal_interior {n : ℕ} {I : Set ℝ}
    (hI : MeasurableSet I) (s : Set (Fin n → ℝ)) :
    ∀ᵐ x ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict s),
      ∀ i, x i ∈ I := by
  apply ae_restrict_of_ae
  exact ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hI))

private theorem ae_no_terminal_coordinate_ties {nx ny : ℕ} (I : Set ℝ)
    (s : Set (Fin nx → ℝ)) (z : Fin ny → ℝ) :
    ∀ᵐ x ∂((Measure.pi (fun _ : Fin nx => volume.restrict I)).restrict s),
      ∀ i j, x i ≠ z j := by
  apply ae_restrict_of_ae
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => Measure.ae_eval_ne
    (fun _ : Fin nx => volume.restrict I) i (z j))

/-- Almost every terminal X in the unequal inverse fibre has strict merged
order in the source rank enumeration. -/
theorem ae_strictMono_unequalFlowRankEquiv_on_inverseFibre {n : ℕ}
    (I : Set ℝ) (z : Fin n → ℝ) :
    ∀ᵐ x ∂((Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)).restrict (inverseFibre z)),
      StrictMono (Sum.elim x z ∘ unequalFlowRankEquiv n) := by
  filter_upwards [ae_restrict_mem (measurableSet_inverseFibre z),
    ae_no_terminal_coordinate_ties I (inverseFibre z) z] with x hx hne
  exact strictMono_unequalFlowRankEquiv x z (fun i =>
    ⟨lt_of_le_of_ne (hx i).1 (hne i.castSucc i), lt_of_le_of_ne (hx i).2 (hne i.succ i).symm⟩)

/-- Almost every terminal X in the equal inverse fibre has strict merged
order in the source rank enumeration. -/
theorem ae_strictMono_equalFlowRankEquiv_on_inverseFibre {n : ℕ}
    (I : Set ℝ) (z : Fin n → ℝ) :
    ∀ᵐ x ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
      StrictMono (Sum.elim x z ∘ equalFlowRankEquiv n) := by
  filter_upwards [ae_restrict_mem (measurableSet_equalInverseFibre z),
    ae_no_terminal_coordinate_ties I (equalInverseFibre z) z] with x hx hne
  exact strictMono_equalFlowRankEquiv x z (fun i => lt_of_le_of_ne (hx.1 i) (hne i i).symm)
    (fun i j hij => lt_of_le_of_ne (hx.2 i j hij) (hne i j))

/-- The strict terminal Y in the live carrier removes only null
collision diagonals from the weak source chamber. -/
theorem restrict_interlacingLiveSet_eq_weak_terminalInterlacing {nx ny : ℕ}
    (I : Set ℝ) (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hy : ∀ w ∈ weak, Monotone w.2) :
    let μx : Measure (Fin nx → ℝ) := Measure.pi (fun _ : Fin nx => volume)
    let μy : Measure (Fin ny → ℝ) := Measure.pi (fun _ : Fin ny => volume)
    (μx.prod μy).restrict (interlacingLiveSet weak I I) =
      (μx.prod μy).restrict {w | w ∈ weak ∧ (∀ i, w.1 i ∈ I) ∧ ∀ j, w.2 j ∈ I} := by
  let μx : Measure (Fin nx → ℝ) := Measure.pi (fun _ : Fin nx => volume)
  let μy : Measure (Fin ny → ℝ) := Measure.pi (fun _ : Fin ny => volume)
  change (μx.prod μy).restrict _ = (μx.prod μy).restrict _
  apply Measure.restrict_congr_set
  have hI : ∀ᵐ w ∂μx.prod μy, Injective w.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μx) (ν := μy)).ae (ae_injective_tuple volume ny)
  filter_upwards [hI] with w hw
  apply propext
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,(hy w h.1).strictMono_of_injective hw,h.2⟩⟩

end InterlacingDiffusions
