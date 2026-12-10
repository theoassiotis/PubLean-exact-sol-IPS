module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedBlockPositivity
public import InterlacingDiffusions.Kernel.TerminalFibreTonelli
public import InterlacingDiffusions.Kernel.RankedTerminalMeasure
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral

/-! The weighted initial-Y integration as a positive-measure identity on
the physical, strictly interlacing terminal chamber. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Strict merged terminal order removes a Lebesgue-null set from
the literal weak interlacing reference measure. -/
theorem volume_restrict_strictRanked_eq_terminalInterlacing {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (I : Set ℝ)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2) :
    let W : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
      {z | Sum.elim z.1 z.2 ∘ r ∈ interiorStrictChamber I m}
    volume.restrict W = terminalInterlacingVolume weak I := by
  intro W
  let e := rankedTerminalPairEquiv r
  let μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => volume)
  have hPre : e ⁻¹' W = interiorStrictChamber I m := by
    ext z
    simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, e, rankedTerminalPairEquiv_regroup]
  have hR : μ.restrict (interiorStrictChamber I m) =
      μ.restrict (weakChamber m ∩ scalarInteriorProduct I m) := by
    apply Measure.restrict_congr_set
    filter_upwards [ae_injective_tuple volume m] with z hz
    exact propext ⟨fun h => ⟨h.1.monotone,h.2⟩,fun h => ⟨h.1.strictMono_of_injective hz,h.2⟩⟩
  have hp : Measure.map e μ = volume := by
    simpa only [Measure.volume_eq_prod, volume_pi] using (rankedTerminalPairEquiv_measurePreserving r).map_eq
  rw [← hp, e.restrict_map, hPre, hR]
  exact map_rankedTerminalPairEquiv_restrict_terminalVolume r I weak hWeak hY

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Fixed-time joint continuity in the actual initial Y and both terminal
levels, wherever all variable coordinates are physical interior points. -/
theorem actual_weightedBlockDensity_continuousOn_initialY_terminal {nx ny : ℕ}
    (s : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t) (x : Fin nx → ℝ)
    (hx : ∀ i, x i ∈ I)
    (S : Set ((Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ))))
    (hCoord : ∀ z ∈ S, (∀ i, z.1 i ∈ I) ∧ (∀ i, z.2.1 i ∈ I) ∧ ∀ j, z.2.2 j ∈ I) :
    ContinuousOn (fun z => (∏ i, mhat (z.1 i)) *
      diffusionBlockDensity s (p t) (F.absorbedRealCDF t) (phat t) mhat x z.2.1 z.1 z.2.2) S := by
  let M (z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ))) :=
    diffusionBlockMatrix s (p t) (F.absorbedRealCDF t) (phat t) mhat x z.2.1 z.1 z.2.2
  let Y := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.1
  let Xp := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.2.1
  let Yp := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.2.2
  have hY (i : Fin ny) : Continuous (fun z => Y z i) := (continuous_apply i).comp continuous_fst
  have hXp (i : Fin nx) : Continuous (fun z => Xp z i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hYp (i : Fin ny) : Continuous (fun z => Yp z i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hMs (i : Fin ny) : ContinuousOn (fun z => mhat (Y z i)) S :=
    (R.scaleDensity_continuousOn hc k).comp (hY i).continuousOn (fun z hz => (hCoord z hz).1 i)
  have hMp (i : Fin ny) : ContinuousOn (fun z => mhat (Yp z i)) S :=
    (R.scaleDensity_continuousOn hc k).comp (hYp i).continuousOn (fun z hz => (hCoord z hz).2.2 i)
  have hMatrix : ContinuousOn M S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    refine (continuousOn_iff_continuous_domRestrict (f := fun z => M z i j)).mp ?_
    rcases i with i | i <;> rcases j with j | j
    · change ContinuousOn (fun z => p t (x i) (Xp z j)) S
      exact (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩).comp
        (hXp j).continuousOn (fun z hz => (hCoord z hz).2.1 j)
    · change ContinuousOn (fun z => mhat (Yp z j) * (F.absorbedRealCDF t (x i) (Yp z j) - s i j)) S
      exact (hMp j).mul (((actual_absorbedRealCDF_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩).comp
        (hYp j).continuousOn (fun z hz => (hCoord z hz).2.2 j)).sub continuousOn_const)
    · change ContinuousOn (fun z => -(mhat (Y z i))⁻¹ *
        deriv (fun u => p t u (Xp z j)) (Y z i)) S
      exact ((hMs i).inv₀ (fun z _ => (scalarScaleDensity_pos a b c hk (Y z i)).ne')).neg.mul
        ((actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp
          ((hY i).prodMk (hXp j)).continuousOn (fun z hz => ⟨(hCoord z hz).1 i,(hCoord z hz).2.1 j⟩))
    · change ContinuousOn (fun z => phat t (Y z i) (Yp z j)) S
      exact (actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc kd_pos ht).comp
        ((hY i).prodMk (hYp j)).continuousOn (fun z hz => ⟨(hCoord z hz).1 i,(hCoord z hz).2.2 j⟩)
  exact (continuousOn_finsetProd _ fun i _ => hMs i).mul
    (continuous_id.matrix_det.comp_continuousOn hMatrix)

/-- The initial weighted unequal kernel has the ordinary upper determinant
times the terminal link density as its terminal marginal on the strict
physical interlacing chamber. -/
theorem map_snd_actual_weightedUnequalDensity_of_nonregularBC {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let W : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z |
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n ∈ interiorStrictChamber I (2*n+1)}
    let ν : Measure ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := volume.restrict W
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  intro W ν μ q
  let S := (fibre x) ×ˢ W
  have hY : MeasurableSet (fibre x) := measurableSet_Icc
  have hRank : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → ℝ) =>
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n) := by
    apply continuous_pi
    intro i
    cases h : unequalFlowRankEquiv n i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
  have hW : MeasurableSet W := (isOpen_interiorStrictChamber R.isOpen (2*n+1)).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hInside (y : Fin n → ℝ) (hy : y ∈ fibre x) (i : Fin n) : y i ∈ I :=
    R.ordConnected.out (hx i.castSucc) (hx i.succ) ⟨hy.1 i,hy.2 i⟩
  have hTerm (z : (Fin (n+1) → ℝ) × (Fin n → ℝ)) (hz : z ∈ W) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inl i)),
      fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inr i))⟩
  have hCont : ContinuousOn q S := by
    simpa only [q,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
      actual_weightedBlockDensity_continuousOn_initialY_terminal F G R hNull hc hk
        (fun i j => if i.val ≤ j.val then 1 else 0) ht x hx S
        (fun yz hyz => ⟨hInside _ hyz.1,hTerm _ hyz.2⟩)
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z) (hz : z ∈ W) : ∀ᵐ y ∂μ, 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have hWeak : unequalInterlaces x y := fun i => ⟨hy.1 i,hy.2 i⟩
    have h := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv
      (Or.inl hLower) (Or.inl hUpper) (unequalFlowRankEquiv n) ht x z.1 y z.2 hx
      (hTerm z hz).1 (hInside y hy) (hTerm z hz).2 (monotone_unequalFlowRankEquiv hWeak) hz.1
    have hBlock : 0 ≤ BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2 := by
      simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,unequalFlowRankEquiv_symm_val,
        unequalFlowRankShift_upperRight] using h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le)) hBlock
  change Measure.map Prod.snd (((volume.restrict (fibre x)).prod (volume.restrict W)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S W (fun _ => fibre x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  exact integral_actual_weighted_unequalDensity_of_nonregularBC F G R hNull hc hk hv hLower hUpper
    ht x z.1 z.2 hx (hTerm z hz).1 (hTerm z hz).2 hOrder

/-- Positive-measure form of (25) with precisely the literal terminal
reference measure on the weak live carrier. -/
theorem map_snd_actual_weightedUnequalDensity_terminalInterlacing {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  have hW := volume_restrict_strictRanked_eq_terminalInterlacing (unequalFlowRankEquiv n) I
    {z | unequalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalUnequal
    (fun _ hz => monotone_unequalInterlaces_Y hz)
  simpa only [hW] using map_snd_actual_weightedUnequalDensity_of_nonregularBC F G R hNull hc hk
    hv hLower hUpper ht x hx hOrder

end InterlacingDiffusions.Stochastic.ScalarStartLaw
