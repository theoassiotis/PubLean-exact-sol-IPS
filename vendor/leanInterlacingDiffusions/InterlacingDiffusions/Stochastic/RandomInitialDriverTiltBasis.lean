module

public import InterlacingDiffusions.Stochastic.InitialProductFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTilt

/-! Independent upper and lower Brownian rows on the same random-start
basis. The grouped driver laws and the filtration comparisons are derived
from the actual whole-path independence of the finite Brownian family. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions.Stochastic

/-- The vector of first coordinates of independent pairs is independent
of their vector of second coordinates when each pair is independent. -/
theorem indepFun_vectors_of_iIndepFun_pairs {Ω ι A C : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ι → Ω → A) (G : ι → Ω → C)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hPair : iIndepFun (fun i ω => (F i ω, G i ω)) P)
    (hind : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω i => F i ω) (fun ω i => G i ω) P := by
  have hFV := Measurable.of_eval hF
  have hGV := Measurable.of_eval hG
  have hFG (i : ι) : Measurable (fun ω => (F i ω, G i ω)) := (hF i).prodMk (hG i)
  have hFM : iIndepFun F P := hPair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hGM : iIndepFun G P := hPair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  apply (indepFun_iff_map_prod_eq_prod_map_map hFV.aemeasurable hGV.aemeasurable).mpr
  calc
    _ = (P.map (fun ω i => (F i ω, G i ω))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) :=
      (Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow A C ι).measurable
        (Measurable.of_eval hFG)).symm
    _ = (Measure.pi (fun i => P.map (fun ω => (F i ω, G i ω)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      rw [hPair.map_fun_eq_pi_map (fun i => (hFG i).aemeasurable)]
    _ = (Measure.pi (fun i => (P.map (F i)).prod (P.map (G i)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      congr 2
      funext i
      exact (hind i).map_prod_eq_prod_map_map (hF i).aemeasurable (hG i).aemeasurable
    _ = (Measure.pi (fun i => P.map (F i))).prod (Measure.pi (fun i => P.map (G i))) :=
      (measurePreserving_arrowProdEquivProdArrow A C ι
        (fun i => P.map (F i)) (fun i => P.map (G i))).map_eq
    _ = _ := by
      rw [hFM.map_fun_eq_pi_map (fun i => (hF i).aemeasurable),
        hGM.map_fun_eq_pi_map (fun i => (hG i).aemeasurable)]

variable {Ω A ι κ : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]

/-- The natural filtration of all the coordinates in a finite driver row. -/
def driverVectorNaturalFiltration [Fintype ι] (B : ι → ℝ≥0 → Ω → ℝ)
    (hBm : ∀ i t, Measurable (B i t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω i => B i t ω)
    (fun t => (Measurable.of_eval (fun i => hBm i t)).stronglyMeasurable)

theorem driverVectorNaturalFiltration_adapted [Fintype ι] (B : ι → ℝ≥0 → Ω → ℝ)
    (hBm : ∀ i t, Measurable (B i t)) (i : ι) :
    StronglyAdapted (driverVectorNaturalFiltration B hBm) (B i) := by
  have h := Filtration.stronglyAdapted_natural
    (fun t => (Measurable.of_eval (fun j => hBm j t)).stronglyMeasurable)
  exact fun t => (continuous_apply i).comp_stronglyMeasurable (h t)

/-- The whole vector future increment is independent of the whole vector
past for a finite independent family of Brownian paths. -/
theorem driverVector_increment_indep_past [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω i => B i t ω - B i s ω) (fun ω (u : Iic s) i => B i u ω) P := by
  let F (i : ι) (ω : Ω) := B i t ω - B i s ω
  let G (i : ι) (ω : Ω) (u : Iic s) := B i u ω
  have hF (i : ι) : Measurable (F i) := (hBm i t).sub (hBm i s)
  have hG (i : ι) : Measurable (G i) := Measurable.of_eval fun u => hBm i u
  have hInc : Measurable (fun x : ℝ≥0 → ℝ => x t - x s) :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  have hPast : Measurable (fun x : ℝ≥0 → ℝ => fun u : Iic s => x u) :=
    Measurable.of_eval fun u => measurable_pi_apply (u : ℝ≥0)
  have hPair : iIndepFun (fun i ω => (F i ω,G i ω)) P :=
    hind.comp _ (fun _ => hInc.prodMk hPast)
  have hScalar (i : ι) : IndepFun (F i) (G i) P := by
    have h := ((hB i).toIsPreBrownianReal.indepFun_shift s).comp (measurable_pi_apply (t-s))
      measurable_id
    simpa only [F,G,Function.comp_def,id_eq,add_tsub_cancel_of_le hst] using h
  have h := indepFun_vectors_of_iIndepFun_pairs P F G hF hG hPair hScalar
  have hTranspose : Measurable (fun z : ι → Iic s → ℝ => fun (u : Iic s) i => z i u) :=
    Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (measurable_pi_apply u).comp (measurable_pi_apply i)
  exact h.comp measurable_id hTranspose

/-- The vector of increments is independent of the natural filtration of the
whole driver family. -/
theorem driverVector_increment_indep_natural [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance)
      (driverVectorNaturalFiltration B hBm s) P := by
  rw [driverVectorNaturalFiltration, Filtration.natural_eq_comap]
  exact driverVector_increment_indep_past P B hB hBm hind s t hst

/-- Whole upper and lower path rows separated by the sum indexing are
independent. Each row is read jointly over all times and coordinates. -/
theorem driverVector_upper_indep_lower
    (P : Measure Ω) (B : (ι ⊕ κ) → ℝ≥0 → Ω → ℝ)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P) :
    IndepFun (fun ω t i => B (Sum.inl i) t ω) (fun ω t j => B (Sum.inr j) t ω) P := by
  let S : Set (ι ⊕ κ) := range Sum.inl
  let T : Set (ι ⊕ κ) := range Sum.inr
  have hST : Disjoint S T := by
    rw [disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases h
  have h := hind.indepFun_set S T hST (fun i => Measurable.of_eval (hBm i))
  have hX : Measurable (fun z : S → ℝ≥0 → ℝ => fun t (i : ι) => z ⟨Sum.inl i,mem_range_self i⟩ t) :=
    Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (measurable_pi_apply t).comp (measurable_pi_apply _)
  have hY : Measurable (fun z : T → ℝ≥0 → ℝ => fun t (j : κ) => z ⟨Sum.inr j,mem_range_self j⟩ t) :=
    Measurable.of_eval fun t => Measurable.of_eval fun j =>
      (measurable_pi_apply t).comp (measurable_pi_apply _)
  exact h.comp hX hY

/-- A subfamily's natural past is contained in the original family's past. -/
theorem driverVectorNaturalFiltration_precomp_le [Fintype ι] [Fintype κ]
    (B : κ → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t))
    (e : ι → κ) (s : ℝ≥0) :
    driverVectorNaturalFiltration (fun i => B (e i)) (fun i => hBm (e i)) s ≤
      driverVectorNaturalFiltration B hBm s := by
  simp only [driverVectorNaturalFiltration, Filtration.natural_eq_comap]
  apply MeasurableSpace.comap_le_comap_of_eq_comp
    (fun z : Iic s → κ → ℝ => fun (u : Iic s) i => z u (e i))
  · exact Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp (measurable_pi_apply u)
  · rfl

/-- The raw past on the completed sample space records the initial input and
the available driver evaluations. -/
abbrev initialDriverRawFiltration [Fintype ι] (μ : Measure A) (P : Measure Ω)
    (B : ι → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (InitialProductSpace μ P)) :=
  completionFiltration (initialProductFiltration (driverVectorNaturalFiltration B hBm)) (μ.prod P)

/-- The actual lower input consists of the starting parameter and all lower
Brownian evaluations. The function has the same values on ambient completion. -/
def initialDriverInput (B : κ → ℝ≥0 → Ω → ℝ) (ω : A × Ω) : A × (ℝ≥0 → κ → ℝ) :=
  (ω.1, fun t i => B i t ω.2)

theorem initialDriverInput_measurable (μ : Measure A) (P : Measure Ω)
    (B : κ → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) :
    Measurable (fun ω : InitialProductSpace μ P => initialDriverInput B ω) := by
  have hm : Measurable (initialDriverInput (A := A) B) :=
    measurable_fst.prodMk <| Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (hBm i t).comp measurable_snd
  exact hm.mono (fun _ h => h.nullMeasurableSet) le_rfl

/-- Discarding the independent initial parameter from the complete basis
preserves the original driver probability. -/
theorem initialProductComplete_measurePreserving_snd
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (fun ω : InitialProductSpace μ P => ω.2) (μ.prod P).completion P := by
  have hm : Measurable (fun ω : InitialProductSpace μ P => ω.2) :=
    measurable_snd.mono (fun _ h => h.nullMeasurableSet) le_rfl
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (μ.prod P) (Prod.snd ⁻¹' S) = P S
  rw [← Measure.map_apply measurable_snd hS, (measurePreserving_snd (μ := μ) (ν := P)).map_eq]

/-- Copying the finite driver family onto the complete initial product
preserves the mutual independence of the entire coordinate paths. -/
theorem initialProductComplete_iIndepFun_paths [Fintype ι]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P) :
    iIndepFun (fun i (ω : InitialProductSpace μ P) t => B i t ω.2) (μ.prod P).completion := by
  have := completion_probability (μ.prod P)
  have hpr := initialProductComplete_measurePreserving_snd μ P
  let V (ω : Ω) (i : ι) (t : ℝ≥0) := B i t ω
  have hBm' (i : ι) : Measurable (fun ω : Ω => V ω i) := Measurable.of_eval (hBm i)
  have hV : Measurable V := Measurable.of_eval hBm'
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hBm' i).comp hpr.measurable).aemeasurable)).2
  calc
    _ = P.map V := by
      change (μ.prod P).completion.map (V ∘ (fun ω : InitialProductSpace μ P => ω.2)) = _
      rw [← Measure.map_map hV hpr.measurable, hpr.map_eq]
    _ = Measure.pi (fun i => P.map (fun ω => V ω i)) :=
      hind.map_fun_eq_pi_map (fun i => (hBm' i).aemeasurable)
    _ = _ := by
      congr 1
      funext i
      rw [← Measure.map_map (hBm' i) hpr.measurable, hpr.map_eq]

/-- Independence lifts to the completed initial product: a copied observable
is independent of the initial coordinate and a copied independent observable
jointly. -/
theorem initialProductComplete_indepFun_snd_initial_snd {C D : Type*}
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → C) (G : Ω → D) (hF : Measurable F) (hG : Measurable G)
    (hind : IndepFun F G P) :
    IndepFun (fun ω : InitialProductSpace μ P => F ω.2)
      (fun ω : InitialProductSpace μ P => (ω.1, G ω.2)) (μ.prod P).completion := by
  apply indep_completion (μ.prod P)
  have h := indep_initialProduct μ P (MeasurableSpace.comap G inferInstance) hG.comap_le F hF hind
  have hLe : (mA.prod (inferInstance : MeasurableSpace D)).comap
      (fun ω : A × Ω => (ω.1, G ω.2)) ≤ mA.prod (MeasurableSpace.comap G inferInstance) := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod, MeasurableSpace.comap_comp]
    exact le_rfl
  exact indep_of_indep_of_le_right h hLe

/-- The full upper Brownian vector is independent of the full lower input
on the same completed random-start basis. -/
theorem initialProductComplete_upper_indep_input
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ κ) → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P) :
    IndepFun (fun (ω : InitialProductSpace μ P) t i => B (Sum.inl i) t ω.2)
      (fun ω => initialDriverInput (B ∘ Sum.inr) ω) (μ.prod P).completion :=
  initialProductComplete_indepFun_snd_initial_snd μ P _ _
    (Measurable.of_eval fun t => Measurable.of_eval fun i => hBm (Sum.inl i) t)
    (Measurable.of_eval fun t => Measurable.of_eval fun j => hBm (Sum.inr j) t)
    (driverVector_upper_indep_lower P B hBm hind)

/-- The full upper increment vector remains independent of its own past on
the completed product with the independent start. -/
theorem initialProductComplete_driverVector_increment_indep_past [Fintype ι]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun (ω : InitialProductSpace μ P) i => B i t ω.2 - B i s ω.2)
      (fun ω (u : Iic s) i => B i u ω.2) (μ.prod P).completion := by
  have h := initialProductComplete_indepFun_snd_initial_snd μ P _ _
    (Measurable.of_eval fun i => (hBm i t).sub (hBm i s))
    (Measurable.of_eval fun (u : Iic s) => Measurable.of_eval fun i => hBm i u)
    (driverVector_increment_indep_past P B hB hBm hind s t hst)
  exact h.comp measurable_id measurable_snd

/-- The raw lower past is part of the sigma-algebra generated by all of the
lower input. -/
theorem initialDriverRawFiltration_le_input [Fintype κ] (μ : Measure A) (P : Measure Ω)
    (B : κ → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) (s : ℝ≥0) :
    initialDriverRawFiltration μ P B hBm s ≤ MeasurableSpace.comap (initialDriverInput B)
      (inferInstance : MeasurableSpace (A × (ℝ≥0 → κ → ℝ))) := by
  change mA.prod (driverVectorNaturalFiltration B hBm s) ≤ _
  rw [driverVectorNaturalFiltration, Filtration.natural_eq_comap, MeasurableSpace.prod,
    MeasurableSpace.comap_comp]
  apply sup_le
  · exact MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : A × (ℝ≥0 → κ → ℝ) => fun u : Iic s => z.2 u)
    · exact Measurable.of_eval fun u => (measurable_pi_apply (u : ℝ≥0)).comp measurable_snd
    · rfl

/-- The completed lower past is contained in the sigma-algebra of all lower
input, with the ambient null events adjoined. -/
theorem initialProductComplete_driverFiltration_le_input [Fintype κ]
    (μ : Measure A) (P : Measure Ω) (B : κ → ℝ≥0 → Ω → ℝ)
    (hBm : ∀ i t, Measurable (B i t)) (s : ℝ≥0) :
    initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm) s ≤
      eventuallyMeasurableSpace (MeasurableSpace.comap (initialDriverInput B)
        (inferInstance : MeasurableSpace (A × (ℝ≥0 → κ → ℝ)))) (ae (μ.prod P).completion) :=
  nullAugmentedFiltration_le_eventuallyMeasurableSpace (μ.prod P).completion
    (initialDriverRawFiltration μ P B hBm) _ s (initialDriverRawFiltration_le_input μ P B hBm s)

/-- The raw joint past is contained in the upper past enlarged by the whole
lower input, the sigma-algebra used in the upper driver tilt. -/
theorem initialDriverRawFiltration_joint_le_enlargedInput [Fintype ι] [Fintype κ]
    (μ : Measure A) (P : Measure Ω)
    (B : (ι ⊕ κ) → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) (s : ℝ≥0) :
    initialDriverRawFiltration μ P B hBm s ≤ MeasurableSpace.comap
      (fun (ω : InitialProductSpace μ P) =>
        ((fun (u : Iic s) i => B (Sum.inl i) u ω.2), initialDriverInput (B ∘ Sum.inr) ω))
      (inferInstance : MeasurableSpace ((Iic s → ι → ℝ) × (A × (ℝ≥0 → κ → ℝ)))) := by
  change mA.prod (driverVectorNaturalFiltration B hBm s) ≤ _
  rw [driverVectorNaturalFiltration, Filtration.natural_eq_comap, MeasurableSpace.prod,
    MeasurableSpace.comap_comp]
  apply sup_le
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z => z.2.1)
      (measurable_fst.comp measurable_snd) rfl
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : (Iic s → ι → ℝ) × (A × (ℝ≥0 → κ → ℝ)) => fun u : Iic s =>
        Sum.elim (z.1 u) (z.2.2 u))
    · apply Measurable.of_eval
      intro u
      apply Measurable.of_eval
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp ((measurable_pi_apply u).comp measurable_fst)
      | inr i =>
        exact (measurable_pi_apply i).comp
          ((measurable_pi_apply (u : ℝ≥0)).comp (measurable_snd.comp measurable_snd))
    · funext ω u i
      cases i <;> rfl

/-- Including more Brownian coordinates enlarges the raw initial past. -/
theorem initialDriverRawFiltration_precomp_le [Fintype ι] [Fintype κ]
    (μ : Measure A) (P : Measure Ω)
    (B : κ → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) (e : ι → κ) :
    initialDriverRawFiltration μ P (B ∘ e) (fun i => hBm (e i)) ≤
      initialDriverRawFiltration μ P B hBm := by
  intro s
  exact sup_le_sup le_rfl
    (MeasurableSpace.comap_mono (driverVectorNaturalFiltration_precomp_le B hBm e s))

/-- The same inclusion holds after adjoining the common null events. -/
theorem initialProductComplete_driverFiltration_precomp_le [Fintype ι] [Fintype κ]
    (μ : Measure A) (P : Measure Ω)
    (B : κ → ℝ≥0 → Ω → ℝ) (hBm : ∀ i t, Measurable (B i t)) (e : ι → κ) :
    initialProductCompleteFiltration μ P
        (driverVectorNaturalFiltration (B ∘ e) (fun i => hBm (e i))) ≤
      initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm) :=
  fun s => nullAugmentedFiltration_le_eventuallyMeasurableSpace (μ.prod P).completion
    _ _ s (initialDriverRawFiltration_precomp_le μ P B hBm e s)

/-- Copied individual Brownian drivers are adapted in the raw initial
filtration, before its null augmentation. -/
theorem initialDriverRawFiltration_adapted [Fintype ι]
    (μ : Measure A) (P : Measure Ω) (B : ι → ℝ≥0 → Ω → ℝ)
    (hBm : ∀ i t, Measurable (B i t)) (i : ι) :
    StronglyAdapted (initialDriverRawFiltration μ P B hBm)
      (fun t (ω : InitialProductSpace μ P) => B i t ω.2) :=
  fun t => (driverVectorNaturalFiltration_adapted B hBm i t).comp_measurable
    (@measurable_snd A Ω mA (driverVectorNaturalFiltration B hBm t))

/-- The vector of current increments is independent of the completed
common past with its independent initial parameter. -/
theorem initialProductComplete_driverVector_increment_indep [Fintype ι]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun (ω : InitialProductSpace μ P) i => B i t ω.2 - B i s ω.2) inferInstance)
      (initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm) s)
      (μ.prod P).completion :=
  indep_initialProductComplete μ P _ s _ (Measurable.of_eval fun i => (hBm i t).sub (hBm i s))
    (driverVector_increment_indep_natural P B hB hBm hind s t hst)

/-- The exact finite-driver stochastic integral hypotheses on a completed
initial product, supplied by actual independent Brownian paths. -/
theorem initialProductComplete_driverVector_contract [Fintype ι]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P) :
    let Q := (μ.prod P).completion
    let C (i : ι) (t : ℝ≥0) (ω : InitialProductSpace μ P) := B i t ω.2
    let ℱ := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
    (∀ i, IsBrownianReal (C i) Q) ∧ (∀ i, StronglyAdapted ℱ (C i)) ∧
    (∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (ℱ s) Q) ∧
    (∀ i j, i ≠ j → ∀ s t : ℝ≥0, s ≤ t →
      IndepFun (fun ω => C i t ω - C i s ω) (fun ω => C j t ω - C j s ω) Q) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (C i t ω - C i s ω, C j t ω - C j s ω)) inferInstance)
      (ℱ s) Q) := by
  intro Q C ℱ
  have hContract (i : ι) :=
    initialProductComplete_brownian μ P (driverVectorNaturalFiltration B hBm)
      (B i) (hB i) (driverVectorNaturalFiltration_adapted B hBm i)
  have hI (s t : ℝ≥0) (hst : s ≤ t) :=
    initialProductComplete_driverVector_increment_indep μ P B hB hBm hind s t hst
  refine ⟨fun i => (hContract i).1, fun i => (hContract i).2, ?_, ?_, ?_⟩
  · intro i s t hst
    apply indep_of_indep_of_le_left (hI s t hst)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ => x i)
      (measurable_pi_apply i) rfl
  · intro i j hij s t _
    have hInc : Measurable (fun z : ℝ≥0 → ℝ => z t - z s) :=
      (measurable_pi_apply t).sub (measurable_pi_apply s)
    have hc := initialProductComplete_indepFun_snd_initial_snd μ P _ _
      ((hBm i t).sub (hBm i s)) ((hBm j t).sub (hBm j s))
      ((hind.indepFun hij).comp hInc hInc)
    exact hc.comp measurable_id measurable_snd
  · intro i j _ s t hst
    apply indep_of_indep_of_le_left (hI s t hst)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ => (x i,x j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl

/-- On the completed independent random-start basis, every unit tilt in
the lower input leaves all upper drivers Brownian in the actual joint
filtration. The complete upper path vector has its original law. -/
theorem initialProductComplete_brownianVectorTilt [Fintype ι] [Fintype κ]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ κ) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (Q : Measure (InitialProductSpace μ P)) [IsProbabilityMeasure Q]
    (w : (A × (ℝ≥0 → κ → ℝ)) → ℝ≥0∞) (hw : Measurable w)
    (hQ : Q = (μ.prod P).completion.withDensity (w ∘ initialDriverInput (B ∘ Sum.inr))) :
    BrownianVectorTilt (μ.prod P).completion Q
      (fun (i : ι) t (ω : InitialProductSpace μ P) => B (Sum.inl i) t ω.2)
      (initialDriverInput (B ∘ Sum.inr))
      (initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)) := by
  have := completion_probability (μ.prod P)
  apply brownianVectorTilt_of_independent_input (μ.prod P).completion Q _ _
    (initialDriverRawFiltration μ P B hBm)
  · intro i
    exact (initialProductComplete_brownian μ P (driverVectorNaturalFiltration B hBm)
      (B (Sum.inl i)) (hB (Sum.inl i))
      (driverVectorNaturalFiltration_adapted B hBm (Sum.inl i))).1
  · exact fun i => initialDriverRawFiltration_adapted μ P B hBm (Sum.inl i)
  · exact initialDriverInput_measurable μ P (B ∘ Sum.inr) (fun i => hBm (Sum.inr i))
  · exact initialProductComplete_upper_indep_input μ P B hBm hind
  · exact initialProductComplete_driverVector_increment_indep_past μ P (B ∘ Sum.inl)
      (fun i => hB (Sum.inl i)) (fun i => hBm (Sum.inl i)) (hind.precomp Sum.inl_injective)
  · exact initialDriverRawFiltration_joint_le_enlargedInput μ P B hBm
  · exact hw
  · exact hQ

/-- The literal finite-horizon random-start Doob law leaves upper Brownian
drivers Brownian in the joint filtration when the lower solution and its
survival clock are constructed in the lower-only filtration. -/
theorem initialProductComplete_driverTilt_randomInitialKilledDoob [Fintype ι] [Fintype κ]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ κ) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    {nx ny : ℕ} {I J : Set ℝ} {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (hJ : IsOpen J) (z₀ : interlacingLiveSet weak I J)
    (Z : ℝ≥0 → InitialProductSpace μ P → (Fin nx → ℝ) × (Fin ny → ℝ))
    (Y : ℝ≥0 → InitialProductSpace μ P → Fin ny → ℝ)
    (τ σ : InitialProductSpace μ P → WithTop ℝ≥0)
    (hY : StronglyAdapted (initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun j => hBm (Sum.inr j)))) Y)
    (hσ : IsStoppingTime (initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun j => hBm (Sum.inr j)))) σ)
    (hClock : τ =ᵐ[(μ.prod P).completion] σ)
    (hAlive : ∀ᵐ ω ∂(μ.prod P).completion, 0 < τ ω)
    (hLive : ∀ᵐ ω ∂(μ.prod P).completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Z t ω ∈ interlacingLiveSet weak I J)
    (hObs : ∀ᵐ ω ∂(μ.prod P).completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (Z t ω).2 = Y t ω)
    (h : interiorStrictChamber J ny → ℝ≥0∞) (hh : Measurable h)
    (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (hProb : IsProbabilityMeasure (nnrealKilledRandomInitialDoobMeasure
      (μ.prod P).completion z₀ Z τ (h ∘ liveYProjection) η T)) :
    let Q := nnrealKilledRandomInitialDoobMeasure
      (μ.prod P).completion z₀ Z τ (h ∘ liveYProjection) η T
    BrownianVectorTilt (μ.prod P).completion Q
      (fun (i : ι) t (ω : InitialProductSpace μ P) => B (Sum.inl i) t ω.2)
      (initialDriverInput (B ∘ Sum.inr))
      (initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)) := by
  intro Q
  let ℱY := initialProductCompleteFiltration μ P
    (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun j => hBm (Sum.inr j)))
  have hYℱ := initialProductComplete_driverFiltration_le_input μ P (B ∘ Sum.inr) (fun j => hBm (Sum.inr j))
  have hLive₀ : ∀ᵐ ω ∂(μ.prod P).completion, Z 0 ω ∈ interlacingLiveSet weak I J := by
    filter_upwards [hAlive,hLive] with ω ha hl
    exact hl 0 (by simpa only [WithTop.coe_zero] using ha)
  have hObs₀ : (fun ω => (Z 0 ω).2) =ᵐ[(μ.prod P).completion] Y 0 := by
    filter_upwards [hAlive,hObs] with ω ha he
    exact he 0 (by simpa only [WithTop.coe_zero] using ha)
  obtain ⟨w, hw, hTilt⟩ := nnrealKilledRandomInitialDoobMeasure_eq_interlacing_input_tilt hJ
    (μ.prod P).completion z₀ Z τ h hh η T (initialDriverInput (B ∘ Sum.inr))
    Y σ ℱY hYℱ hY hσ hClock hLive₀ (hLive.mono fun _ hω => hω T)
    hObs₀ (hObs.mono fun _ hω => hω T)
  exact initialProductComplete_brownianVectorTilt μ P B hB hBm hind Q w hw hTilt

end InterlacingDiffusions.Stochastic
