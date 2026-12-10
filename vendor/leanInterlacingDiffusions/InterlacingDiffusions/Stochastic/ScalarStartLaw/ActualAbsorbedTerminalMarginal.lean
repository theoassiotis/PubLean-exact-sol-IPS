module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFEndpointTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalFibrePositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Kernel.DiffusionBlockTerminalMass

/-! The literal terminal marginals and subprobability mass in the nonregular
source endpoint configurations. The remaining scalar density traces are
named in the endpoints and slots where compact terminal integration uses
them. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

include hv in
/-- The actual unequal-size absorbed block has the actual dual KM marginal
at every positive time, subject to the lower and upper dual density traces.
The two primal nonarrival conditions are the nonregular cases of (6)–(7). -/
theorem actual_absorbedUnequalDensity_terminal_marginal_of_nonregular {n : ℕ}
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : unequalInterlaces x y)
    (hTraceL : ∀ i, Tendsto (fun m => phat t (E.lower m) (y i)) atTop (𝓝 0))
    (hTraceU : ∀ i, Tendsto (fun m => phat t (E.upper m) (y i)) atTop (𝓝 0)) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
  let J := E.terminalCompactExhaustion
  let hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤ :=
    Or.inl hLower
  let hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤ :=
    Or.inl hUpper
  have hLo (m : ℕ) : E.lower m ∈ I := J.interval_subset m ⟨le_rfl,J.nonempty m⟩
  have hHi (m : ℕ) : E.upper m ∈ I := J.interval_subset m ⟨J.nonempty m,le_rfl⟩
  obtain ⟨hMass, hSupport⟩ :=
    actualLifetimeRegularKMMeasure_properties G R.dual hNull hc kd_pos
      y hy (monotone_unequalInterlaces_Y hStart) t ht
  have hMeas := measurable_actual_absorbedBlockDensity_terminal_indicator F G R hNull hc hk
    _ (isClosed_unequalInterlacing n) (fun i j => if i.val ≤ j.val then 1 else 0) ht x y hx hy
  have hNonneg (z : Fin n → ℝ) (hz : z ∈ interiorStrictChamber I n) :=
    actual_absorbedUnequalDensity_ae_nonneg_on_inverseFibre F G R hNull hc hk hv hL hU
      ht x y z hx hy hz.2 hStart
  apply diffusionUnequalDensity_terminal_marginal_of_collisionKilled I R.isOpen
    (p t) (F.absorbedRealCDF t) (phat t) mhat x y law rfl hSupport hMass
    (by simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hMeas) hNonneg
  intro z hz
  exact integral_diffusionUnequalDensity_terminal_of_compact_cutoffs J
    (p t) (F.absorbedRealCDF t) (phat t) mhat x y z hz.1.monotone hz.2
    (fun i => actual_absorbedTerminal_p_primitiveData F R hNull hc hk J ht ⟨x i,hx i⟩)
    (fun i => actual_absorbedTerminal_C_primitiveData F G R hNull hc hk hv hL hU J ht ⟨y i,hy i⟩)
    (fun i => F.absorbedRealCDF_lower_cutoff_tendsto_of_fellerSigma_eq_top R
      (fun N _ hN => hNull N hN) hc hk hv hLower ⟨x i,hx i⟩ t)
    (fun i => F.absorbedRealCDF_upper_cutoff_tendsto_of_fellerSigma_eq_top R
      (fun N _ hN => hNull N hN) hc hk hv hUpper ⟨x i,hx i⟩ t)
    (fun i => tendsto_actual_diffusionTerminalPrimitive_of_dual_density F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ E.lower hLo (hTraceL i))
    (fun i => tendsto_actual_diffusionTerminalPrimitive_of_dual_density F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ E.upper hHi (hTraceU i))
    (fun i => (scalarScaleDensity_pos a b c hk (y i)).ne')
    (fun i j => (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ ⟨z j,hz.2 j⟩).deriv)
    (fun i j => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z j,hz.2 j⟩ ⟨y i,hy i⟩)
    (hNonneg z hz)

include hv in
/-- The actual equal-size absorbed block has the actual dual KM marginal
at every positive time, subject to the upper dual density trace. The lower
CDF retains its possible absorbing atom. These are the nonregular cases of
(8)–(9). -/
theorem actual_absorbedEqualDensity_terminal_marginal_of_nonregular {n : ℕ}
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : equalInterlaces x y)
    (hTraceU : ∀ i, Tendsto (fun m => phat t (E.upper m) (y i)) atTop (𝓝 0)) :
    let μ := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
  let J := E.terminalCompactExhaustion
  let hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤ :=
    Or.inr hLower
  let hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤ :=
    Or.inl hUpper
  have hHi (m : ℕ) : E.upper m ∈ I := J.interval_subset m ⟨J.nonempty m,le_rfl⟩
  obtain ⟨hMass, hSupport⟩ :=
    actualLifetimeRegularKMMeasure_properties G R.dual hNull hc kd_pos
      y hy (monotone_equalInterlaces_Y hStart) t ht
  have hMeas := measurable_actual_absorbedBlockDensity_terminal_indicator F G R hNull hc hk
    _ (isClosed_equalInterlacing n) (fun i j => if i.val < j.val then 1 else 0) ht x y hx hy
  have hNonneg (z : Fin n → ℝ) (hz : z ∈ interiorStrictChamber I n) :=
    actual_absorbedEqualDensity_ae_nonneg_on_inverseFibre F G R hNull hc hk hv hL hU
      ht x y z hx hy hz.2 hStart
  apply diffusionEqualDensity_terminal_marginal_of_collisionKilled I R.isOpen
    (p t) (F.absorbedRealCDF t) (phat t) mhat x y law rfl hSupport hMass
    (by simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using hMeas) hNonneg
  intro z hz
  exact integral_diffusionEqualDensity_terminal_of_compact_cutoffs J
    (p t) (F.absorbedRealCDF t) (phat t) mhat x y z hz.1.monotone hz.2
    (fun i => actual_absorbedTerminal_p_primitiveData F R hNull hc hk J ht ⟨x i,hx i⟩)
    (fun i => actual_absorbedTerminal_C_primitiveData F G R hNull hc hk hv hL hU J ht ⟨y i,hy i⟩)
    (fun i => F.absorbedRealCDF_upper_cutoff_tendsto_of_fellerSigma_eq_top R
      (fun N _ hN => hNull N hN) hc hk hv hUpper ⟨x i,hx i⟩ t)
    (fun i => tendsto_actual_diffusionTerminalPrimitive_of_dual_density F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ E.upper hHi (hTraceU i))
    (fun i => (scalarScaleDensity_pos a b c hk (y i)).ne')
    (fun i j => (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ ⟨z j,hz.2 j⟩).deriv)
    (fun i j => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z j,hz.2 j⟩ ⟨y i,hy i⟩)
    (hNonneg z hz)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
