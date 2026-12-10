module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualTerminalDerivativeTrace
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! Locally uniform scalar endpoint traces are uniform on every compact
set of interior terminal coordinates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Eventual local estimates on an open cover combine into an eventual
estimate on the compact terminal set. -/
theorem eventually_forall_on_compact_of_local {α X : Type*} [TopologicalSpace X]
    {l : Filter α} {K : Set X} (hK : IsCompact K) {holds : α → X → Prop}
    (hLocal : ∀ y ∈ K, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ᶠ x in l, ∀ z ∈ U, holds x z) :
    ∀ᶠ x in l, ∀ z ∈ K, holds x z := by
  classical
  choose U hU hY hP using fun y : K => hLocal y.val y.property
  have hCover : K ⊆ ⋃ y : K, U y := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hY ⟨y,hy⟩⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hCover
  have hAll := (S.eventually_all (p := fun y x => ∀ z ∈ U y, holds x z)).mpr
    (fun y _ => hP y)
  filter_upwards [hAll] with x hx z hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hys,hyU⟩ := mem_iUnion.mp hy
  exact hx y hys z hyU

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k
local notation "rho" => (fun (t : ℝ≥0) (x z : ℝ) => p t x z / m z)

theorem eventually_actualDensity_abs_lt_compact_of_lowerN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |p t x.val z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingLower I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |p t x.val z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualDensity_lt_of_lowerN R hNull hc hk
        q₀ ⟨y,hKI hy⟩ hN
      refine ⟨U ∩ I,hU.inter R.isOpen,⟨hyU,hKI hy⟩,?_⟩
      filter_upwards [hTrace T ε hε] with x hx z hz t ht htT
      rw [abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x z)]
      exact hx t ht htT ⟨z,hz.2⟩ hz.1)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

theorem eventually_actualDensity_abs_lt_compact_of_upperN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |p t x.val z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingUpper I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |p t x.val z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualDensity_lt_of_upperN R hNull hc hk
        q₀ ⟨y,hKI hy⟩ hN
      refine ⟨U ∩ I,hU.inter R.isOpen,⟨hyU,hKI hy⟩,?_⟩
      filter_upwards [hTrace T ε hε] with x hx z hz t ht htT
      rw [abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x z)]
      exact hx t ht htT ⟨z,hz.2⟩ hz.1)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

private theorem eventually_normalizedActualDensity_abs_lt_compact_of_raw
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {l : Filter I}
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hTrace : ∀ η : ℝ, 0 < η → ∀ᶠ x : I in l,
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |p t x.val z| < η) :
    ∀ᶠ x : I in l, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |rho t x.val z| < ε := by
  have hInv : ContinuousOn (fun z => (m z)⁻¹) K :=
    ((R.speedDensity_continuousOn hc hk).mono hKI).inv₀
      (fun z hz => (R.speedDensity_pos hk (hKI hz)).ne')
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hInv
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hTrace (ε/C) (div_pos hε hC)] with x hx t ht htT z hz
  have hB' : |(m z)⁻¹| ≤ C :=
    ((by simpa only [Real.norm_eq_abs] using hB z hz : |(m z)⁻¹| ≤ B)).trans (le_max_left _ _)
  change |p t x.val z / m z| < ε
  rw [div_eq_mul_inv,abs_mul]
  calc
    _ ≤ |p t x.val z| * C := mul_le_mul_of_nonneg_left hB' (abs_nonneg _)
    _ < (ε/C) * C := mul_lt_mul_of_pos_right (hx t ht htT z hz) hC
    _ = ε := div_mul_cancel₀ _ hC.ne'

theorem eventually_normalizedActualDensity_abs_lt_compact_of_lowerN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hN : scalarFellerLowerN a b I c k q₀.val = ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |rho t x.val z| < ε :=
  F.eventually_normalizedActualDensity_abs_lt_compact_of_raw R hNull hc hk hK hKI T hε
    (fun _ hη => F.eventually_actualDensity_abs_lt_compact_of_lowerN R hNull hc hk hK hKI q₀ hN T hη)

theorem eventually_normalizedActualDensity_abs_lt_compact_of_upperN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hN : scalarFellerUpperN a b I c k q₀.val = ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |rho t x.val z| < ε :=
  F.eventually_normalizedActualDensity_abs_lt_compact_of_raw R hNull hc hk hK hKI T hε
    (fun _ hη => F.eventually_actualDensity_abs_lt_compact_of_upperN R hNull hc hk hK hKI q₀ hN T hη)

theorem eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |deriv (rho t x.val) z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingLower I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |deriv (rho t x.val) z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerN
        R hNull hc hk q₀ ⟨y,hKI hy⟩ hN
      refine ⟨U,hU,hyU,?_⟩
      exact (hTrace T ε hε).mono fun _ hx z hz t ht htT => hx t ht htT z hz)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

theorem eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperN
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |deriv (rho t x.val) z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingUpper I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |deriv (rho t x.val) z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperN
        R hNull hc hk q₀ ⟨y,hKI hy⟩ hN
      refine ⟨U,hU,hyU,?_⟩
      exact (hTrace T ε hε).mono fun _ hx z hz t ht htT => hx t ht htT z hz)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
