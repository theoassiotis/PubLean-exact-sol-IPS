module

public import InfiniteDyson.ConfigurationTightness
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Integral.Prod

/-! First-intensity bounds and finite-marginal tightness for the determinantal law predicate, as used in Proposition 2.10. -/


@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators CompactlySupported

namespace InfiniteDyson

noncomputable section

private theorem tsum_multiplicity_eq_mass (ξ : Configuration) (y : ℝ) :
    (∑' k : ℕ, if (k : ℝ≥0∞) < ξ.mass {y} then (1 : ℝ≥0∞) else 0) = ξ.mass {y} := by
  classical
  obtain ⟨m, hm⟩ := ξ.naturalMass {y} (measurableSet_singleton y) Bornology.isBounded_singleton
  rw [hm]
  calc
    (∑' k : ℕ, if (k : ℝ≥0∞) < (m : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range m, if (k : ℝ≥0∞) < (m : ℝ≥0∞) then 1 else 0 := by
      exact tsum_eq_sum fun k hk => ite_eq_right
        (by exact_mod_cast (show ¬ k < m from by simpa only [Finset.mem_range] using hk))
    _ = ∑ k ∈ Finset.range m, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact ite_eq_left (by exact_mod_cast (Finset.mem_range.mp hk))
    _ = m := by simp

private theorem tsum_singleton_restrict_eq_mass (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (∑' y : ℝ, if y ∈ A then ξ.mass {y} else 0) = ξ.mass A := by
  classical
  let ζ := ξ.restrict A hA
  obtain ⟨n, hn⟩ := ξ.naturalMass A hA hAb
  have hζ : ζ ∈ Configuration.fibre A n := by
    refine ⟨ξ.restrict_inside hA, ?_⟩
    change ξ.mass.restrict A A = _
    rw [Measure.restrict_apply_self, hn]
  obtain ⟨X, _, _, hRep⟩ := ζ.exists_finset_sum_smul_dirac_of_inside hA hζ.1 hζ.2
  have hzero (y : ℝ) (hy : y ∉ X) : ζ.mass {y} = 0 := by
    rw [hRep, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : z ≠ y := fun h => hy (h ▸ hz)
    simp [Measure.smul_apply, hne]
  have hterm (y : ℝ) : ζ.mass {y} = if y ∈ A then ξ.mass {y} else 0 := by
    simp only [ζ, Configuration.restrict, Measure.restrict_apply (measurableSet_singleton y)]
    by_cases hy : y ∈ A <;> simp [hy]
  have htotal : (∑ y ∈ X, ζ.mass {y}) = ξ.mass A := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) hRep
    simpa only [ζ, Configuration.restrict, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] using h.symm
  simp_rw [← hterm]
  exact (tsum_eq_sum hzero).trans htotal

/-- The one-point test selecting a bounded spatial window at the singleton time `t`. -/
def firstPointWindow (t : ℝ) (A : Set ℝ) :
    Set (Fin 1 → ({t} : Finset ℝ) × ℝ) := {u | (u 0).2 ∈ A}

theorem measurableSet_firstPointWindow (t : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (firstPointWindow t A) :=
  hA.preimage (measurable_snd.comp (measurable_pi_apply 0))

private theorem tsum_spaceTimeAtoms (J : Finset ℝ) (x : ℝ → Configuration)
    (f : (J × ℝ) × ℕ → ℝ≥0∞) :
    (∑' a : SpaceTimeAtoms J x, f a.val) =
      ∑' a : (J × ℝ) × ℕ, if (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} then f a else 0 := by
  let U : Set ((J × ℝ) × ℕ) := {a | (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2}}
  let e : SpaceTimeAtoms J x ≃ U :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑' a : U, f a.val := e.tsum_eq (fun a => f a.val)
    _ = ∑' a, U.indicator f a := tsum_subtype U f
    _ = _ := tsum_congr fun a => by
      by_cases ha : (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} <;> simp [U, ha]

/-- The embedding-based first factorial count is the ordinary count,
including every copy of an atom with multiplicity greater than one. -/
theorem factorialCount_one_firstPointWindow (t : ℝ) (x : ℝ → Configuration)
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    factorialCount {t} x 1 (firstPointWindow t A) = (x t).mass A := by
  classical
  let E := Equiv.uniqueEmbeddingEquivResult (α := Fin 1) (β := SpaceTimeAtoms {t} x)
  have he : factorialCount {t} x 1 (firstPointWindow t A) =
      ∑' a : SpaceTimeAtoms {t} x, if a.val.1.2 ∈ A then (1 : ℝ≥0∞) else 0 := by
    exact E.tsum_eq (fun a : SpaceTimeAtoms {t} x =>
      if a.val.1.2 ∈ A then (1 : ℝ≥0∞) else 0)
  rw [he]
  trans ∑' a : ((({t} : Finset ℝ) × ℝ) × ℕ),
    if (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} then
      (if a.1.2 ∈ A then (1 : ℝ≥0∞) else 0) else 0
  · exact tsum_spaceTimeAtoms {t} x (fun a => if a.1.2 ∈ A then 1 else 0)
  simp_rw [ENNReal.tsum_prod']
  have hinner (j : ({t} : Finset ℝ)) (y : ℝ) :
      (∑' k : ℕ, if (k : ℝ≥0∞) < (x j).mass {y} then
        (if y ∈ A then (1 : ℝ≥0∞) else 0) else 0) =
      if y ∈ A then (x j).mass {y} else 0 := by
    by_cases hy : y ∈ A
    · simpa only [hy, ite_true] using tsum_multiplicity_eq_mass (x j) y
    · simp [hy]
  simp_rw [hinner]
  simpa using tsum_singleton_restrict_eq_mass (x t) hA hAb

private theorem measurePreserving_firstPointPosition (t : ℝ) :
    MeasurePreserving (fun u : Fin 1 → ({t} : Finset ℝ) × ℝ => (u 0).2)
      (spaceTimeReference {t} 1) volume := by
  let : IsProbabilityMeasure (Measure.count : Measure ({t} : Finset ℝ)) :=
    ⟨by simp⟩
  exact measurePreserving_snd.comp
    (measurePreserving_funUnique ((Measure.count : Measure ({t} : Finset ℝ)).prod volume) (Fin 1))

private theorem lintegral_firstPointWindow (t : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in firstPointWindow t A, f (u 0).2 ∂spaceTimeReference {t} 1) =
      ∫⁻ y in A, f y :=
  (measurePreserving_firstPointPosition t).setLIntegral_comp_preimage hA hf

private theorem correlationDet_one (K : CorrelationKernel) (J : Finset ℝ)
    (u : Fin 1 → J × ℝ) : correlationDet K J 1 u =
      K (u 0).1 (u 0).2 (u 0).1 (u 0).2 := by
  simp [correlationDet]

/-- The first-intensity identity follows from the actual one-point factorial count,
with no simplicity assumption on configurations. -/
theorem Determinantal.expected_mass_eq_first_intensity {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (∫⁻ x, (x t).mass A ∂P) = ∫⁻ y in A, ENNReal.ofReal (K t y t y).re := by
  have hJ : (↑({t} : Finset ℝ) : Set ℝ) ⊆ S := by simpa
  have hc := (h.2.2 {t} hJ 1).2 (firstPointWindow t A) (measurableSet_firstPointWindow t hA)
  simp_rw [factorialCount_one_firstPointWindow t _ hA hAb] at hc
  have he (u : Fin 1 → ({t} : Finset ℝ) × ℝ) :
      correlationDet K {t} 1 u = K t (u 0).2 t (u 0).2 := by
    rw [correlationDet_one]
    have hu : ((u 0).1 : ℝ) = t := Finset.mem_singleton.mp (u 0).1.property
    rw [hu]
  simp_rw [he] at hc
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (K t y t y).re) :=
    (Complex.measurable_re.comp
      ((h.2.1 t ht t ht).1.comp (measurable_id.prodMk measurable_id))).ennreal_ofReal
  exact hc.2.trans (lintegral_firstPointWindow t hA _ hm)

/-- A diagonal kernel bound controls the expected particle count in a bounded window. -/
theorem Determinantal.expected_mass_le_of_diagonal_bound {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (C : ℝ) (hC : ∀ y ∈ A, ‖K t y t y‖ ≤ C) :
    (∫⁻ x, (x t).mass A ∂P) ≤ ENNReal.ofReal C * volume A := by
  rw [h.expected_mass_eq_first_intensity ht hA hAb]
  calc
    _ ≤ ∫⁻ _y in A, ENNReal.ofReal C := by
      apply setLIntegral_mono' hA
      intro y hy
      exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans (hC y hy))
    _ = _ := by simp

/-- Count bounds in every coordinate yield tightness on a finite product of
configuration spaces, using actual finite-product compact sets. -/
theorem isTightMeasureSet_configuration_pi_of_count_bounds
    {ι T : Type*} [Fintype T] (P : ι → Measure (T → Configuration))
    (B : T → ℕ → ℝ≥0∞) (hB : ∀ t n, B t n < ⊤)
    (hInt : ∀ i t n, (∫⁻ x, (x t).mass (Configuration.countWindow n) ∂P i) ≤ B t n) :
    IsTightMeasureSet (range P) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' T
  have hcoord (t : T) : ∃ K : Set Configuration, IsCompact K ∧
      ∀ i, ((P i).map (fun x => x t)) Kᶜ ≤ (δ t : ℝ≥0∞) := by
    apply Configuration.exists_isCompact_measure_compl_le_of_countWindow_bound
      (fun i => (P i).map (fun x => x t)) (B t) (hB t) ?_ (ENNReal.coe_pos.mpr (hδ t))
    intro i n
    rw [lintegral_map
      (measurable_configuration_mass_apply (A := Configuration.countWindow n) measurableSet_Icc)
      (measurable_pi_apply t)]
    exact hInt i t n
  choose K hK hPK using hcoord
  refine ⟨univ.pi K, isCompact_univ_pi hK, ?_⟩
  rintro μ ⟨i, rfl⟩
  have hcover : (univ.pi K)ᶜ ⊆ ⋃ t : T, {x : T → Configuration | x t ∈ (K t)ᶜ} := by
    intro x hx
    simpa only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_univ_pi, not_forall] using hx
  have hEach (t : T) : P i {x : T → Configuration | x t ∈ (K t)ᶜ} ≤ (δ t : ℝ≥0∞) := by
    have h := hPK t i
    rw [Measure.map_apply (f := fun x : T → Configuration => x t)
      (measurable_pi_apply t) (hK t).measurableSet.compl] at h
    exact h
  exact ((measure_mono hcover).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum hEach))).trans hδsum.le

theorem isProbabilityMeasure_marginals (J : Finset ℝ) (P : ConfigurationLaw)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (marginals J P) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr fun j : J => measurable_pi_apply (j : ℝ)).aemeasurable).mpr inferInstance

/-- The expected count under an finite marginal is exactly its path-space expectation. -/
theorem lintegral_mass_marginals (J : Finset ℝ) (P : ConfigurationLaw) (t : J)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ x, (x t).mass A ∂marginals J P) = ∫⁻ x, (x t).mass A ∂P := by
  exact lintegral_map ((measurable_configuration_mass_apply hA).comp (measurable_pi_apply t))
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ))

private theorem uniform_bound_of_locally_uniform_limit (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hf : Continuous f) (hconv : TendstoLocallyUniformly F f atTop)
    {A : Set ℝ} (hAc : IsCompact A)
    (hF : ∀ N, ∃ C : ℝ, ∀ y ∈ A, ‖F N y‖ ≤ C) :
    ∃ C : ℝ, ∀ N y, y ∈ A → ‖F N y‖ ≤ C := by
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hAc).mp
    hconv.tendstoLocallyUniformlyOn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hU) 1 zero_lt_one)
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp (hAc.image hf).isBounded
  choose D hD using hF
  let Q : ℝ := ∑ N ∈ Finset.range N₀, max 0 (D N)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨|C₀| + 1 + Q, fun N y hy => ?_⟩
  by_cases hN : N < N₀
  · have hterm : max 0 (D N) ≤ Q :=
      Finset.single_le_sum (fun k _ => le_max_left 0 (D k)) (Finset.mem_range.mpr hN)
    exact (hD N y hy).trans
      ((le_max_right _ _).trans (hterm.trans (by linarith [abs_nonneg C₀])))
  · have hdist := (hN₀ N (Nat.le_of_not_gt hN) y hy).le
    have hclose : ‖F N y - f y‖ ≤ 1 := by simpa only [dist_eq_norm, norm_sub_rev] using hdist
    have hbound : ‖F N y‖ ≤ C₀ + 1 := by
      calc
        ‖F N y‖ = ‖f y + (F N y - f y)‖ := by congr 1; abel
        _ ≤ ‖f y‖ + ‖F N y - f y‖ := norm_add_le _ _
        _ ≤ C₀ + 1 := add_le_add (hC₀ _ ⟨y, hy, rfl⟩) hclose
    exact hbound.trans (by linarith [le_abs_self C₀])

/-- Local uniform kernel convergence supplies uniform expected-count bounds in every
bounded window. Only same-time kernels are needed for this tightness step. -/
theorem exists_uniform_expected_window_bounds (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ t : J, Continuous (fun p : ℝ × ℝ => K t p.1 t p.2))
    (hconv : ∀ t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N t p.1 t p.2)
      (fun p : ℝ × ℝ => K t p.1 t p.2) atTop) :
    ∃ B : J → ℕ → ℝ≥0∞, (∀ t n, B t n < ⊤) ∧
      ∀ N (t : J) n, (∫⁻ x, (x t).mass (Configuration.countWindow n) ∂P N) ≤ B t n := by
  have hb (t : J) (n : ℕ) : ∃ C : ℝ,
      ∀ N y, y ∈ Configuration.countWindow n → ‖KN N t y t y‖ ≤ C := by
    apply uniform_bound_of_locally_uniform_limit
      (fun N y => KN N t y t y) (fun y => K t y t y)
      ((hK t).comp (continuous_id.prodMk continuous_id))
      ((hconv t).comp (fun y : ℝ => (y, y)) (continuous_id.prodMk continuous_id))
      isCompact_Icc
    intro N
    obtain ⟨C, hC⟩ := ((hD N).2.1 t t.property t t.property).2
      (Configuration.countWindow n ×ˢ Configuration.countWindow n) (isCompact_Icc.prod isCompact_Icc)
    exact ⟨C, fun y hy => hC (y, y) ⟨hy, hy⟩⟩
  choose C hC using hb
  refine ⟨fun t n => ENNReal.ofReal (C t n) * volume (Configuration.countWindow n), ?_, ?_⟩
  · intro t n
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Configuration.countWindow])
  · intro N t n
    exact (hD N).expected_mass_le_of_diagonal_bound t.property measurableSet_Icc
      (Metric.isBounded_Icc _ _) (C t n) (hC t n N)

/-- Finite marginals of determinantal laws are tight under local uniform kernel
convergence and continuity of the limiting spatial kernels. -/
theorem determinantal_marginals_tight_of_locally_uniform_kernel_convergence
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ t : J, Continuous (fun p : ℝ × ℝ => K t p.1 t p.2))
    (hconv : ∀ t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N t p.1 t p.2)
      (fun p : ℝ × ℝ => K t p.1 t p.2) atTop) :
    IsTightMeasureSet (range fun N => marginals J (P N)) := by
  obtain ⟨B, hB, hInt⟩ := exists_uniform_expected_window_bounds J P KN K hD hK hconv
  apply isTightMeasureSet_configuration_pi_of_count_bounds (fun N => marginals J (P N)) B hB
  intro N t n
  rw [lintegral_mass_marginals J (P N) t (A := Configuration.countWindow n) measurableSet_Icc]
  exact hInt N t n

private theorem locallyUniform_shift (F : ℕ → (ℝ × ℝ) → ℂ) (f : (ℝ × ℝ) → ℂ)
    (h : TendstoLocallyUniformly F f atTop) (N₀ : ℕ) :
    TendstoLocallyUniformly (fun N => F (N + N₀)) f atTop := by
  intro U hU p
  obtain ⟨V, hV, hN⟩ := h U hU p
  exact ⟨V, hV, (tendsto_add_atTop_nat N₀).eventually hN⟩

/-- The tightness conclusion used in Proposition 2.10 remains valid when the
finite time set belongs to the determinantal domains only eventually. The tail
index and probability status of every retained marginal are explicit. -/
theorem determinantal_marginals_eventually_tight
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2)
      (fun p : ℝ × ℝ => K s p.1 t p.2) atTop) :
    ∃ N₀ : ℕ,
      (∀ N, N₀ ≤ N → IsProbabilityMeasure (marginals J (P N))) ∧
      IsTightMeasureSet (range fun N => marginals J (P (N + N₀))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  refine ⟨N₀, ?_, ?_⟩
  · intro N hN
    let : IsProbabilityMeasure (P N) := (hN₀ N hN).1
    exact isProbabilityMeasure_marginals J (P N)
  · apply determinantal_marginals_tight_of_locally_uniform_kernel_convergence J
      (fun N => P (N + N₀)) (fun N => KN (N + N₀)) K
    · intro N
      exact hN₀ (N + N₀) (by omega)
    · exact fun t => hK t t
    · intro t
      exact locallyUniform_shift _ _ (hconv t t) N₀

/-- Restricting the time domain preserves every clause of the law predicate. -/
theorem Determinantal.restrict_times {S T : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) (hTS : T ⊆ S) : Determinantal T P K :=
  ⟨h.1, fun s hs t ht => h.2.1 s (hTS hs) t (hTS ht),
    fun J hJ n => h.2.2 J (hJ.trans hTS) n⟩

/-- A changing admissible time domain is enough once it eventually contains the
fixed finite set of observation times. -/
theorem determinantal_marginals_tight_of_eventual_time_domain
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (SN : ℕ → Set ℝ)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (SN N) (P N) (KN N))
    (hJ : ∀ᶠ N in atTop, (↑J : Set ℝ) ⊆ SN N)
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2)
      (fun p : ℝ × ℝ => K s p.1 t p.2) atTop) :
    ∃ N₀ : ℕ,
      (∀ N, N₀ ≤ N → IsProbabilityMeasure (marginals J (P N))) ∧
      IsTightMeasureSet (range fun N => marginals J (P (N + N₀))) :=
  determinantal_marginals_eventually_tight J P KN K
    (hJ.mono fun N hN => (hD N).restrict_times hN) hK hconv

end
end InfiniteDyson
