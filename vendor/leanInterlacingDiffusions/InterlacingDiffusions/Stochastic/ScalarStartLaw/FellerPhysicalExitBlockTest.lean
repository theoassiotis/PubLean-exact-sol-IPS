module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualBlockGlobalBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest
public import InterlacingDiffusions.Analysis.BlockCollisionRowBound
import Mathlib.Tactic

/-! A physical Y exit makes the actual signed block test vanish on any
compact terminal carrier. Other live interior coordinates may approach
physical endpoints as well, since the matrix envelope bounds all starts. -/

@[expose] public section
noncomputable section
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx ny : ℕ} (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (hRank : ∀ i j, rank i j ∈ Icc 0 1)
  (q₀ : I)
  (hLower : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)

set_option quotPrecheck false

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "pN" => actualLifetimeRegularDensity F R hNull hc hk
local notation "phatN" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "block" => (fun t : ℝ => diffusionBlockMatrix rank (p t) (cdf t) (phat t) mhat)

include hRank hLower hUpper in
/-- All four actual scalar blocks have one uniform entry bound on any
compact pair of interior terminal carriers and positive time band. -/
theorem exists_actualBlockMatrix_entry_bound_all_interior_starts_of_nonregular
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I) {ε T : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc ε T, ∀ (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ),
      (∀ i, x i ∈ I) → (∀ j, y j ∈ I) → (∀ i, xp i ∈ KX) → (∀ j, yp j ∈ KY) →
      ∀ i j, |block t x xp y yp i j| ≤ C := by
  obtain ⟨A,hA⟩ := F.exists_actualDensityReal_bound_all_interior_starts R hNull hc hk hKX hKXI (T := T) hε
  obtain ⟨B,hB⟩ := hKY.exists_bound_of_continuousOn ((R.scaleDensity_continuousOn hc k).mono hKYI)
  obtain ⟨C,hC⟩ := exists_actualBlockC_bound_all_interior_starts_of_nonregular F G R hNull hc hk
    q₀ hLower hUpper hKX hKXI (T := T) hε
  obtain ⟨D,hD⟩ := exists_actualBlockD_bound_all_interior_starts G R hNull hc hk hKY hKYI (T := T) hε
  let M := max 1 (max (A : ℝ) (max B (max (C : ℝ) D)))
  have ha : (A : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc' : (C : ℝ) ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hd : (D : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨M,le_max_left _ _,fun t ht x xp y yp hx hy hxp hyp i j => ?_⟩
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hA t ht (x i) (hx i) (xp j) (hxp j)).trans ha
    | inr j =>
      change |mhat (yp j) * (F.absorbedRealCDF t.toNNReal (x i) (yp j) - rank i j)| ≤ M
      have hProb : F.absorbedRealCDF t.toNNReal (x i) (yp j) ∈ Icc 0 1 :=
        F.absorbedRealCDF_mem_unitInterval (hx i)
      rw [abs_mul]
      calc
        _ ≤ |mhat (yp j)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_sub_le_one_of_mem_unitInterval hProb (hRank i j)) (abs_nonneg _)
        _ ≤ M := by
          rw [mul_one]
          exact ((by simpa only [Real.norm_eq_abs] using hB (yp j) (hyp j) :
            |mhat (yp j)| ≤ B)).trans hb
  | inr i =>
    cases j with
    | inl j =>
      change |diffusionTerminalC (p t) mhat (y i) (xp j)| ≤ M
      exact (hC t ht (y i) (hy i) (xp j) (hxp j)).trans hc'
    | inr j =>
      exact (hD t ht (y i) (hy i) (yp j) (hyp j)).trans hd

private theorem compact_coordinate_carrier
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {n : ℕ}
    (X : A → Fin n → I) (hX : ∀ j, Continuous (fun z => X z j)) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ z j, (X z j).val ∈ K := by
  let K := ⋃ j : Fin n, Set.range (fun z : A => (X z j).val)
  refine ⟨K,isCompact_iUnion (fun j => isCompact_range (continuous_subtype_val.comp (hX j))),?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨z,rfl⟩ := hj
    exact (X z j).property
  · exact fun z j => mem_iUnion.mpr ⟨j,⟨z,rfl⟩⟩

variable {A : Type*} [MeasurableSpace A] [MetricSpace A] [CompactSpace A] [BorelSpace A]
  (μ : Measure A) [IsFiniteMeasure μ]
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)
  (hxp : ∀ i, Continuous (fun z => xp z i))
  (hyp : ∀ j, Continuous (fun z => yp z j))

local notation "Q" => actualFellerBlockTest F G R hNull hc hk μ rank xp yp
local notation "mx" => (fun (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (z : A) =>
  block t (fun i => w (Sum.inl i)) (fun i => (xp z i).val)
    (fun j => w (Sum.inr j)) (fun j => (yp z j).val))

include hRank hLower hUpper hxp hyp in
/-- The actual signed test has a deterministic envelope over all interior
configurations when its remaining time stays in a compact positive band. -/
theorem exists_actualFellerBlockTest_abs_bound_all_interior_starts
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) {ε T : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, θ-s ∈ Icc ε T →
      ∀ w : (Fin nx ⊕ Fin ny) → ℝ, (∀ i, w i ∈ I) → |Q f θ s w| ≤ C := by
  obtain ⟨KX,hKX,hKXI,hX⟩ := compact_coordinate_carrier xp hxp
  obtain ⟨KY,hKY,hKYI,hY⟩ := compact_coordinate_carrier yp hyp
  obtain ⟨D,hD,hBound⟩ := exists_actualBlockMatrix_entry_bound_all_interior_starts_of_nonregular
    F G R hNull hc hk rank hRank q₀ hLower hUpper hKX hKXI hKY hKYI (T := T) hε
  have hf' : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine ⟨determinantEnvelope (Fintype.card (Fin nx ⊕ Fin ny)) D * ∫ z, |f z| ∂μ,
    mul_nonneg (determinantEnvelope_nonneg (zero_le_one.trans hD)) (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro s hs w hw
  change |∫ z, f z * (mx (θ-s) w z).det ∂μ| ≤ _
  exact signed_det_action_envelope μ (mx (θ-s) w) f hf' (zero_le_one.trans hD)
    (fun z => hBound _ hs _ _ _ _ (fun i => hw (.inl i)) (fun j => hw (.inr j)) (hX z) (hY z))

include hRank hLower hUpper hxp hyp in
/-- Along physical Y exit cutoffs the actual signed test vanishes, even
when other coordinates approach a physical boundary. -/
theorem tendsto_actualFellerBlockTest_zero_of_physical_y_exit
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ)
    {ε T : ℝ} (hε : 0 < ε) (i : Fin ny)
    (s : ℕ → ℝ) (w : ℕ → (Fin nx ⊕ Fin ny) → ℝ)
    (hTrace : ∀ᶠ n in atTop, θ-s n ∈ Icc ε T ∧ ∀ j, w n j ∈ I)
    {e : EReal}
    (hExitCase : (e = scalarAbsorbingLower I ∧ scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (e = scalarAbsorbingUpper I ∧ scalarFellerUpperSigma a b I c k q₀.val = ⊤))
    (hEndpoint : Tendsto (fun n => (w n (.inr i) : EReal)) atTop (𝓝 e)) :
    Tendsto (fun n => Q f θ (s n) (w n)) atTop (𝓝 0) := by
  classical
  obtain ⟨KX,hKX,hKXI,hX⟩ := compact_coordinate_carrier xp hxp
  obtain ⟨KY,hKY,hKYI,hY⟩ := compact_coordinate_carrier yp hyp
  obtain ⟨D,hD,hBound⟩ := exists_actualBlockMatrix_entry_bound_all_interior_starts_of_nonregular
    F G R hNull hc hk rank hRank q₀ hLower hUpper hKX hKXI hKY hKYI (T := T) hε
  let u (n : ℕ) : I := if hn : w n (.inr i) ∈ I then ⟨w n (.inr i),hn⟩ else q₀
  have huEq : ∀ᶠ n in atTop, (u n).val = w n (.inr i) :=
    hTrace.mono fun n hn => congrArg Subtype.val (dite_eq_left (hn.2 _))
  have hu : Tendsto u atTop (scalarEndpointStartFilter I e) :=
    tendsto_comap_iff.mpr (hEndpoint.congr' (huEq.mono fun _ hn => congrArg Real.toEReal hn.symm))
  have hf' : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  change Tendsto (fun n => ∫ z, f z * (mx (θ-s n) (w n) z).det ∂μ) atTop (𝓝 0)
  apply tendsto_weighted_det_zero_of_uniform_small_row μ f hf' (fun n => mx (θ-s n) (w n)) (.inr i) hD
  · filter_upwards [hTrace] with n hn z j _ j'
    exact hBound _ hn.1 _ _ _ _ (fun l => hn.2 (.inl l)) (fun l => hn.2 (.inr l)) (hX z) (hY z) j j'
  · intro δ hδ
    have hSmall : ∀ᶠ y : I in scalarEndpointStartFilter I e,
        (∀ t : ℝ≥0, 0 < t → t ≤ T.toNNReal →
          ∀ x ∈ KX, |diffusionTerminalC (pN t) mhat y.val x| < δ) ∧
        (∀ t : ℝ≥0, 0 < t → t ≤ T.toNNReal →
          ∀ z ∈ KY, |phatN t y.val z| < δ) := by
      rcases hExitCase with ⟨rfl,hSigma⟩ | ⟨rfl,hSigma⟩
      · exact ((eventually_actualBlockC_abs_lt_compact_physLower_of_primalSigma F G R hNull hc hk
          hKX hKXI q₀ hSigma hUpper T.toNNReal hδ).and
          (eventually_actualBlockD_abs_lt_compact_physLower_of_primalSigma G R hNull hc hk
            hKY hKYI q₀ hSigma T.toNNReal hδ))
      · exact ((eventually_actualBlockC_abs_lt_compact_physUpper_of_primalSigma F G R hNull hc hk
          hKX hKXI q₀ hLower hSigma T.toNNReal hδ).and
          (eventually_actualBlockD_abs_lt_compact_physUpper_of_primalSigma G R hNull hc hk
            hKY hKYI q₀ hSigma T.toNNReal hδ))
    filter_upwards [hu.eventually hSmall,hTrace,huEq] with n hN hn hnEq z j
    have hpos : 0 < θ-s n := hε.trans_le hn.1.1
    have hpos' := Real.toNNReal_pos.mpr hpos
    have hT := Real.toNNReal_mono hn.1.2
    cases j with
    | inl j =>
      change |diffusionTerminalC (pN (θ-s n).toNNReal) mhat (w n (.inr i)) (xp z j).val| ≤ δ
      have h := hN.1 _ hpos' hT _ (hX z j)
      rw [hnEq] at h
      exact h.le
    | inr j =>
      change |phatN (θ-s n).toNNReal (w n (.inr i)) (yp z j).val| ≤ δ
      have h := hN.2 _ hpos' hT _ (hY z j)
      rw [hnEq] at h
      exact h.le

include hRank hUpper hxp hyp in
theorem tendsto_actualFellerBlockTest_zero_of_physicalLower
    (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (i : Fin ny) (s : ℕ → ℝ) (w : ℕ → (Fin nx ⊕ Fin ny) → ℝ)
    (hTrace : ∀ᶠ n in atTop, s n ∈ Icc 0 (T : ℝ) ∧ ∀ j, w n j ∈ I)
    (hEndpoint : Tendsto (fun n => (w n (.inr i) : EReal)) atTop (𝓝 (scalarAbsorbingLower I))) :
    Tendsto (fun n => Q f θ (s n) (w n)) atTop (𝓝 0) := by
  apply tendsto_actualFellerBlockTest_zero_of_physical_y_exit F G R hNull hc hk rank hRank
    q₀ (Or.inl hSigma) hUpper μ xp yp hxp hyp f hf θ
    (ε := θ-(T:ℝ)) (T := θ) (sub_pos.mpr hTθ) i s w _
    (Or.inl ⟨rfl,hSigma⟩) hEndpoint
  exact hTrace.mono fun n hn => ⟨⟨sub_le_sub_left hn.1.2 θ,sub_le_self θ hn.1.1⟩,hn.2⟩

include hRank hLower hxp hyp in
theorem tendsto_actualFellerBlockTest_zero_of_physicalUpper
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (i : Fin ny) (s : ℕ → ℝ) (w : ℕ → (Fin nx ⊕ Fin ny) → ℝ)
    (hTrace : ∀ᶠ n in atTop, s n ∈ Icc 0 (T : ℝ) ∧ ∀ j, w n j ∈ I)
    (hEndpoint : Tendsto (fun n => (w n (.inr i) : EReal)) atTop (𝓝 (scalarAbsorbingUpper I))) :
    Tendsto (fun n => Q f θ (s n) (w n)) atTop (𝓝 0) := by
  apply tendsto_actualFellerBlockTest_zero_of_physical_y_exit F G R hNull hc hk rank hRank
    q₀ hLower (Or.inl hSigma) μ xp yp hxp hyp f hf θ
    (ε := θ-(T:ℝ)) (T := θ) (sub_pos.mpr hTθ) i s w _
    (Or.inr ⟨rfl,hSigma⟩) hEndpoint
  exact hTrace.mono fun n hn => ⟨⟨sub_le_sub_left hn.1.2 θ,sub_le_self θ hn.1.1⟩,hn.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
