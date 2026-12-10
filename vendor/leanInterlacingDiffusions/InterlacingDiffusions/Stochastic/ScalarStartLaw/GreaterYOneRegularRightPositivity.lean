module

public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedBlockPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Nonnegativity of the opposite unequal block for an absorbing primal
right endpoint and the actual reflected Siegmund dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include hd q₀ huv hEnd in
/-- The grouped rectangle law of the actual killed primal proves
nonnegativity with the actual reflecting dual D row at strict interior
starts and terminals. -/
theorem regularAbsorbingRight_diffusionBlockDensity_nonneg_strict {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin n → ℝ) (y yp : Fin (n + 1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ greaterYFlowRankEquiv n))
    (hTerminal : StrictMono (Sum.elim xp yp ∘ greaterYFlowRankEquiv n)) :
    0 ≤ diffusionBlockDensity (greaterYRankStep n) (p t) (X.absorbedRealCDF t)
      (pd t u v) mhat x xp y yp := by
  have hP := actualLifetimeRegularDensity_properties X R hNull hc hk ht
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  have hScale := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
  have h := X.absorbedBlockDensity_nonneg_of_killed_density R hc (fun N _ hN => hNull N hN)
    (greaterYFlowRankEquiv n) t (p t) (pd t u v) mhat x xp y yp hx hxp hy hyp hStart hTerminal
    (fun z => (hP.1 z).2)
    (fun z hz => actualLifetimeRegularDensity_continuousOn_terminal X R hNull hc hk ht ⟨z,hz⟩)
    (fun z hz w _ => hP.2.1 ⟨z,hz⟩ w)
    (fun i j => actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk ht
      (hy i) ⟨xp j,hxp j⟩)
    (fun i j => regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht ⟨y i,hy i⟩ ⟨yp j,hyp j⟩)
    (fun i j => by
      have hs := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd
        L hbd hρ hNoise q₀ u v huv hEndD ht ⟨yp j,hyp j⟩ ⟨y i,hy i⟩
      rwa [hScale (hyp j), hScale (hy i)] at hs)
    (fun i => scalarScaleDensity_pos a b c hk _) (fun j => scalarScaleDensity_pos a b c hk _)
  have hRank : (fun i j => flowRankShift (fun z => ((greaterYFlowRankEquiv n).symm z).val)
      (.inl i) (.inr j)) = greaterYRankStep n :=
    funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
  rwa [hRank] at h

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => fun (t x z : ℝ) => X.absorbedRealCDF t.toNNReal x z

/-- The source block determinant in sum coordinates, including the
actual continuation of the lower rows to the physical right endpoint. -/
def absorbingRightBlockDensity (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ℝ) (w z : ι → ℝ) : ℝ :=
  (closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t w z).det

local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include hd q₀ huv hEnd in
/-- In the interior the continued C entry is the primal derivative with
the literal source speed normalization. -/
theorem absorbingRightBlockDensity_eq_diffusionBlockDensity
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hy : ∀ i, y i ∈ I) (hxp : ∀ j, xp j ∈ I) :
    raw rank t (Sum.elim x y) (Sum.elim xp yp) = diffusionBlockDensity rank (p t.toNNReal)
      (X.absorbedRealCDF t.toNNReal) (pd t.toNNReal u v) mhat x xp y yp := by
  unfold absorbingRightBlockDensity diffusionBlockDensity
  apply congrArg Matrix.det
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j =>
      exact absorbingRightBlockC_eq_primal_derivative X Y G R R' D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht (hy i) ⟨xp j,hxp j⟩
    | inr j => rfl

include R D' in
private theorem exists_common_right_chart {J : Type*} [Finite J]
    (w : J → ℝ) (hw : ∀ i, w i ∈ insert wall I) :
    ∃ m : ℕ, ∀ i, w i ∈ Ioc (W.cutoff m) wall := by
  classical
  let _ := Fintype.ofFinite J
  have hOne (i : J) : ∃ n, w i ∈ Ioc (W.cutoff n) wall := by
    rcases mem_insert_iff.mp (hw i) with h | h
    · exact ⟨0,h ▸ W.wall_gap 0,h.le⟩
    · obtain ⟨n,hn⟩ := W.covers (w i) h
      exact ⟨n,hn,(W.strict_side_of_mem R.ordConnected D'.endpoint_outside h).le⟩
  choose n hn using hOne
  refine ⟨Finset.univ.sup n, fun i => ⟨?_,(hn i).2⟩⟩
  have hni : n i ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ i)
  exact (show W.cutoff (Finset.univ.sup n) ≤ W.cutoff (n i) from W.ordered _ _ hni).trans_lt (hn i).1

include D hd q₀ huv hEnd in
/-- All physical starting coordinates and interior terminal coordinates
can vary together. At each point a single larger compact chart supplies
the actual, jointly continuous matrix entries. -/
theorem continuous_absorbingRightBlockDensity_comp
    {A : Type*} [TopologicalSpace A] (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : A → ℝ) (w : A → ι → ℝ) (z : A → ι → I)
    (ht : Continuous t) (hw : Continuous w) (hz : Continuous z)
    (htpos : ∀ q, 0 < t q) (hwPhys : ∀ q i, w q i ∈ insert wall I) :
    Continuous (fun q => raw rank (t q) (w q) (fun i => (z q i).val)) := by
  unfold absorbingRightBlockDensity
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨m,hm⟩ := exists_common_right_chart R D' (W := W) (w q) (hwPhys q)
  obtain ⟨O,_,hChart,K,hK,J,_,_,_⟩ :=
    exists_absorbingRightBlock_joint_row_jets X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd rank m
  let e (r : A) : (ℝ × ℝ) × (ι → I) := ((t r,w r i),z r)
  have he : Continuous e := (ht.prodMk ((continuous_apply i).comp hw)).prodMk hz
  have hNear : ∀ᶠ r in 𝓝 q, w r i ∈ Icc (W.cutoff m) wall := by
    have hLower : ∀ᶠ r in 𝓝 q, w r i ∈ Ioi (W.cutoff m) :=
      ((continuous_apply i).comp hw).continuousAt.tendsto.eventually (Ioi_mem_nhds (hm i).1)
    exact hLower.mono fun r hr => ⟨le_of_lt hr, by
      rcases mem_insert_iff.mp (hwPhys r i) with h | h
      · exact h.le
      · exact (W.strict_side_of_mem R.ordConnected D'.endpoint_outside h).le⟩
  have hKcont : ContinuousAt (fun r => K (z r) i (t r) (w r i) j) q := by
    have hS : ∀ᶠ r in 𝓝 q, e r ∈ (Ioi (0 : ℝ) ×ˢ O) ×ˢ univ :=
      hNear.mono fun r hr => ⟨⟨htpos r,hChart hr⟩,mem_univ _⟩
    have hmem : e q ∈ (Ioi (0 : ℝ) ×ˢ O) ×ˢ univ :=
      ⟨⟨htpos q,hChart ⟨(hm i).1.le,(hm i).2⟩⟩,mem_univ _⟩
    exact ((J i j).value (e q) hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨he.continuousAt,hS⟩)
  apply hKcont.congr_of_eventuallyEq
  filter_upwards [hNear] with r hr
  exact (hK (z r) i j (t r) (w r i) (htpos r) hr).symm

include D hd q₀ huv hEnd in
set_option maxHeartbeats 900000 in
/-- Nonnegativity extends to moving contacts and to starts at the
physical reflecting wall. A small convex move toward the strict
terminal array makes the start strictly ranked in the interior. -/
theorem absorbingRightBlockDensity_nonneg_weak {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin n → ℝ) (y yp : Fin (n + 1) → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ insert wall I) (hyp : ∀ i, yp i ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ greaterYFlowRankEquiv n))
    (hTerminal : StrictMono (Sum.elim xp yp ∘ greaterYFlowRankEquiv n)) :
    0 ≤ raw (greaterYRankStep n) t (Sum.elim x y) (Sum.elim xp yp) := by
  let J := Fin n ⊕ Fin (n + 1)
  let w : J → ℝ := Sum.elim x y
  let s : J → ℝ := Sum.elim xp yp
  have hw (i : J) : w i ∈ insert wall I := by cases i with | inl i => exact hx i | inr i => exact hy i
  have hs (i : J) : s i ∈ I := by cases i with | inl i => exact hxp i | inr i => exact hyp i
  obtain ⟨m,hm⟩ := exists_common_right_chart R D' (W := W) (Sum.elim w s) (fun i => by
    cases i with
    | inl i => exact hw i
    | inr i => exact mem_insert_of_mem wall (hs i))
  have hwChart (i : J) : w i ∈ Ioc (W.cutoff m) wall := hm (.inl i)
  have hsChart (i : J) : s i ∈ Ioc (W.cutoff m) wall := hm (.inr i)
  have hsWall (i : J) : s i < wall := W.strict_side_of_mem R.ordConnected D'.endpoint_outside (hs i)
  let S := Icc (0 : ℝ) 1
  let wδ (δ : S) (i : J) := (1-δ.val) * w i + δ.val * s i
  have hwδ : Continuous wδ := continuous_pi fun i =>
    ((continuous_const.sub continuous_subtype_val).mul_const (w i)).add
      (continuous_subtype_val.mul_const (s i))
  have hwδChart (δ : S) (i : J) : wδ δ i ∈ Icc (W.cutoff m) wall := by
    have hδ : 0 ≤ δ.val := δ.property.1
    have hδ' : 0 ≤ 1-δ.val := sub_nonneg.mpr δ.property.2
    constructor
    · calc
        W.cutoff m = (1-δ.val) * W.cutoff m + δ.val * W.cutoff m := by ring
        _ ≤ wδ δ i := add_le_add (mul_le_mul_of_nonneg_left (hwChart i).1.le hδ')
          (mul_le_mul_of_nonneg_left (hsChart i).1.le hδ)
    · calc
        wδ δ i ≤ (1-δ.val) * wall + δ.val * wall :=
          add_le_add (mul_le_mul_of_nonneg_left (hwChart i).2 hδ')
            (mul_le_mul_of_nonneg_left (hsChart i).2 hδ)
        _ = wall := by ring
  have hwδPhys (δ : S) (i : J) : wδ δ i ∈ insert wall I :=
    W.chart_subset_state m (hwδChart δ i)
  have hInterior {δ : S} (hδ : 0 < δ.val) (i : J) : wδ δ i ∈ I := by
    apply W.inside m
    refine ⟨(hwδChart δ i).1,?_⟩
    calc
      wδ δ i < (1-δ.val) * wall + δ.val * wall :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hwChart i).2 (sub_nonneg.mpr δ.property.2))
          (mul_lt_mul_of_pos_left (hsWall i) hδ)
      _ = wall := by ring
  have hStrict {δ : S} (hδ : 0 < δ.val) : StrictMono (wδ δ ∘ greaterYFlowRankEquiv n) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hStart hij.le) (sub_nonneg.mpr δ.property.2))
      (mul_lt_mul_of_pos_left (hTerminal hij) hδ)
  let z (i : J) : I := ⟨s i,hs i⟩
  let Q (δ : S) := raw (greaterYRankStep n) (t : ℝ) (wδ δ) s
  have hQ : Continuous Q := continuous_absorbingRightBlockDensity_comp X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (greaterYRankStep n)
    (fun _ => (t : ℝ)) wδ (fun _ => z) continuous_const hwδ continuous_const
    (fun _ => NNReal.coe_pos.mpr ht) hwδPhys
  let δ₀ : S := ⟨0, le_rfl, zero_le_one⟩
  let δ (m : ℕ) : S := ⟨1/((m : ℝ)+1), by
    have h : 1 ≤ (m : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
    exact ⟨by positivity, div_le_one_of_le₀ h (by positivity)⟩⟩
  have hδ : Tendsto δ atTop (𝓝 δ₀) := tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim : Tendsto (fun m => Q (δ m)) atTop (𝓝 (Q δ₀)) := hQ.continuousAt.tendsto.comp hδ
  have hNonneg (m : ℕ) : 0 ≤ Q (δ m) := by
    let xδ (i : Fin n) := wδ (δ m) (.inl i)
    let yδ (i : Fin (n + 1)) := wδ (δ m) (.inr i)
    have hδPos : 0 < (δ m).val := by change 0 < 1 / ((m : ℝ) + 1); positivity
    have hxy : Sum.elim xδ yδ = wδ (δ m) := by funext i; cases i <;> rfl
    change 0 ≤ raw (greaterYRankStep n) (t : ℝ) (wδ (δ m)) (Sum.elim xp yp)
    rw [← hxy, absorbingRightBlockDensity_eq_diffusionBlockDensity X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd _ (NNReal.coe_pos.mpr ht) _ _ _ _
      (fun i => hInterior hδPos (.inr i)) hxp, Real.toNNReal_coe]
    exact regularAbsorbingRight_diffusionBlockDensity_nonneg_strict X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht xδ xp yδ yp (fun i => hInterior hδPos (.inl i)) hxp
      (fun i => hInterior hδPos (.inr i)) hyp (hxy ▸ hStrict hδPos) hTerminal
  have h0 : wδ δ₀ = w := by funext i; simp [wδ,δ₀]
  have hQ₀ := ge_of_tendsto hLim (Eventually.of_forall hNonneg)
  simpa only [Q,h0,w,s] using hQ₀

include D hd q₀ huv hEnd in
/-- Interior-source formula convenient for the weighted fibre integral,
whose starting interlacing inequalities are weak. -/
theorem regularAbsorbingRight_diffusionBlockDensity_nonneg_weak {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin n → ℝ) (y yp : Fin (n + 1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : Monotone (Sum.elim x y ∘ greaterYFlowRankEquiv n))
    (hTerminal : StrictMono (Sum.elim xp yp ∘ greaterYFlowRankEquiv n)) :
    0 ≤ diffusionBlockDensity (greaterYRankStep n) (p t) (X.absorbedRealCDF t)
      (pd t u v) mhat x xp y yp := by
  have h := absorbingRightBlockDensity_nonneg_weak X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd ht x xp y yp
    (fun i => mem_insert_of_mem wall (hx i)) hxp (fun i => mem_insert_of_mem wall (hy i)) hyp hStart hTerminal
  rwa [absorbingRightBlockDensity_eq_diffusionBlockDensity X Y G R R' D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd _ (NNReal.coe_pos.mpr ht) _ _ _ _ hy hxp, Real.toNNReal_coe] at h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
