module

public import ExactSolIPS.DoobSemigroup
public import ExactSolIPS.TransitionExpectations
public import ExactSolIPS.ReflectedBiorthogonality

/-!
# Scalar transition and density composition

The conditional transition law implies Chapman--Kolmogorov for the
actual scalar transition measures. Tonelli's theorem and uniqueness of densities
then identify the scalar convolution almost everywhere. Pointwise pair
integrability and continuity of the convolution on the physical interval suffice
to recover the selected smooth density everywhere on that interval, supplying
the scalar premise used by `DoobSemigroup`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Mapping a past-measurable variable is unchanged by trimming the source
measure to that past sigma algebra. -/
theorem map_trim_of_measurable {Ω S : Type*} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω} [MeasurableSpace S] {μ : Measure[mΩ] Ω}
    (hm : m ≤ mΩ) {Y : Ω → S} (hY : Measurable[m] Y) :
    @Measure.map Ω S m _ Y (μ.trim hm) = @Measure.map Ω S mΩ _ Y μ := by
  ext A hA
  rw [Measure.map_apply hY hA, Measure.map_apply (hY.mono hm le_rfl) hA,
    trim_measurableSet_eq hm (hY hA)]

/-- The deterministic-time conditional transition identity yields the
actual marginal composition law, with the interior transition kernel extended
by Dirac rows only outside the physical interval. -/
theorem HasTransitions.scalar_marginal_bind {Ω : Type*} [MeasurableSpace Ω]
    {I : Interval} {C₀ : Coefficients} {P : Process Ω 1}
    (p : ScalarTransitions I C₀) (hP : HasTransitions P p.transition)
    (hInterior : ∀ᵐ ω ∂P.law, ∀ r, P.path r ω 0 ∈ I.carrier) (s t : ℝ≥0) :
    Measure.map (P.path (s + t)) P.law =
      (Measure.map (P.path s) P.law).bind (p.markovKernel t) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let κ : Kernel[P.filtration s] Ω (Fin 1 → ℝ) :=
    (p.markovKernel t).comap (P.path s) (P.adapted s).measurable
  have hEvent (A : Set (Fin 1 → ℝ)) (hA : MeasurableSet A) :
      condExp (P.filtration s) P.law (((P.path (s + t)) ⁻¹' A).indicator (fun _ => (1 : ℝ))) =ᵐ[P.law]
        (fun ω => (κ ω A).toReal) := by
    have heq : (((P.path (s + t)) ⁻¹' A).indicator (fun _ => (1 : ℝ))) =
        fun ω => A.indicator (fun _ => (1 : ℝ)) (P.path (s + t) ω) := by
      funext ω
      by_cases h : P.path (s + t) ω ∈ A <;> simp [Set.indicator, h]
    rw [heq]
    refine (hP s t A hA).trans ?_
    filter_upwards [hInterior] with ω hω
    change (p.transition t (P.path s ω) A).toReal =
      (p.markovKernel t (P.path s ω) A).toReal
    rw [p.markovKernel_apply t _ (hω s)]
  have h := map_restrict_eq_kernel_of_condExp_indicator (P.filtration.le s)
    ((P.adapted (s + t)).measurable.mono (P.filtration.le (s + t)) le_rfl)
    κ hEvent (A := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  change Measure.map (P.path (s + t)) P.law =
    @Measure.bind Ω (Fin 1 → ℝ) (P.filtration s) _ (P.law.trim (P.filtration.le s))
      (fun ω => p.markovKernel t (P.path s ω)) at h
  rw [← Measure.bind_map (P.adapted s).measurable.aemeasurable
    (p.markovKernel t).measurable.aemeasurable] at h
  rw [map_trim_of_measurable (P.filtration.le s) (P.adapted s).measurable] at h
  exact h

/-- Actual scalar transition Chapman--Kolmogorov follows from the Markov law and its deterministic initial state. -/

theorem ScalarTransitions.transition_chapmanKolmogorov {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (x : ℝ) (hx : x ∈ I.carrier) (s t : ℝ≥0) :
    p.transition (s + t) (fun _ => x) =
      (p.transition s (fun _ => x)).bind (p.markovKernel t) := by
  have hStart : ∀ᵐ ω ∂(p.law x).law, (p.law x).path 0 ω 0 = x := by
    filter_upwards [(p.dynamics x hx).2] with ω hω
    exact hω.1
  have hInterior : ∀ᵐ ω ∂(p.law x).law, ∀ r, (p.law x).path r ω 0 ∈ I.carrier := by
    filter_upwards [(p.dynamics x hx).2] with ω hω
    exact hω.2
  have h := HasTransitions.scalar_marginal_bind p (p.markov x hx) hInterior s t
  rw [HasTransitions.scalar_marginal p (p.markov x hx) hx hStart (s + t),
    HasTransitions.scalar_marginal p (p.markov x hx) hx hStart s] at h
  exact h

/-- The scalar transition law remains inside the physical interval. -/
theorem ScalarTransitions.transition_interior {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (x : ℝ) (hx : x ∈ I.carrier) (s : ℝ≥0) :
    ∀ᵐ z ∂p.transition s (fun _ => x), z 0 ∈ I.carrier := by
  have hStart : ∀ᵐ ω ∂(p.law x).law, (p.law x).path 0 ω 0 = x := by
    filter_upwards [(p.dynamics x hx).2] with ω hω using hω.1
  rw [← HasTransitions.scalar_marginal p (p.markov x hx) hx hStart s]
  apply (ae_map_iff (μ := (p.law x).law)
    (((p.law x).adapted s).measurable.mono ((p.law x).filtration.le s) le_rfl).aemeasurable
    ((measurable_pi_apply (0 : Fin 1)) I.measurableSet_carrier)).mpr
  filter_upwards [(p.dynamics x hx).2] with ω hω using hω.2 s

/-- Actual transition CK uses the unextended transition measure on
every state reached from an interior start. -/
theorem ScalarTransitions.transition_chapmanKolmogorov_raw {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (x : ℝ) (hx : x ∈ I.carrier) (s t : ℝ≥0) :
    p.transition (s + t) (fun _ => x) =
      (p.transition s (fun _ => x)).bind (p.transition t) := by
  rw [p.transition_chapmanKolmogorov x hx s t]
  apply Measure.bind_congr_right
  filter_upwards [p.transition_interior x hx s] with z hz
  exact p.markovKernel_apply t z hz

/-- The real-coordinate scalar Markov kernel. -/
def ScalarTransitions.coordinateKernel {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ≥0) : Kernel ℝ ℝ :=
  ((p.markovKernel t).comap (fun u => fun _ : Fin 1 => u) (by fun_prop)).map (fun z => z 0)

/-- At an interior start this is exactly the real-coordinate transition law
appearing in the density formula. -/
theorem ScalarTransitions.coordinateKernel_apply {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ≥0) (x : ℝ) (hx : x ∈ I.carrier) :
    p.coordinateKernel t x = Measure.map (fun z : Fin 1 → ℝ => z 0)
      (p.transition t (fun _ => x)) := by
  rw [ScalarTransitions.coordinateKernel, Kernel.map_apply _ (measurable_pi_apply _), Kernel.comap_apply]
  rw [p.markovKernel_apply t _ hx]

/-- The actual one-dimensional coordinate transition kernel composes as a
Markov kernel, not merely on polynomial tests. -/
theorem ScalarTransitions.coordinateKernel_chapmanKolmogorov {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (x : ℝ) (hx : x ∈ I.carrier) (s t : ℝ≥0) :
    p.coordinateKernel (s + t) x = (p.coordinateKernel s x).bind (p.coordinateKernel t) := by
  rw [p.coordinateKernel_apply (s + t) x hx, p.transition_chapmanKolmogorov x hx s t,
    Measure.map_bind (p.markovKernel t).measurable.aemeasurable (measurable_pi_apply 0).aemeasurable,
    p.coordinateKernel_apply s x hx,
    Measure.bind_map (measurable_pi_apply 0).aemeasurable (p.coordinateKernel t).measurable.aemeasurable]
  apply Measure.bind_congr_right
  apply ae_of_all
  intro z
  have hz : (fun _ : Fin 1 => z 0) = z := by ext i; rw [Fin.eq_zero i]
  change Measure.map (fun z : Fin 1 → ℝ => z 0) (p.markovKernel t z) = p.coordinateKernel t (z 0)
  rw [ScalarTransitions.coordinateKernel, Kernel.map_apply _ (measurable_pi_apply _), Kernel.comap_apply, hz]

/-- The positive-time coordinate law has exactly the density. -/
theorem ScalarTransitions.coordinateKernel_density {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    p.coordinateKernel t x = (volume.restrict I.carrier).withDensity
      (fun y => ENNReal.ofReal (p.density t x y)) := by
  rw [p.coordinateKernel_apply t x hx]
  exact p.densityFormula t ht x hx

/-- Tonelli's density formula for a mixture, with the fiber identity needed only
almost everywhere under the mixing law. -/
theorem bind_withDensity_formula {ν : Measure ℝ} [SFinite ν]
    {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable (Function.uncurry g)) (κ : Kernel ℝ ℝ)
    (hκ : ∀ᵐ u ∂ν.withDensity f, κ u = ν.withDensity (g u)) :
    (ν.withDensity f).bind κ =
      ν.withDensity (fun v => ∫⁻ u, f u * g u v ∂ν) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [Measure.lintegral_bind κ.measurable.aemeasurable hφ.aemeasurable]
  calc
    _ = ∫⁻ u, ∫⁻ v, g u v * φ v ∂ν ∂ν.withDensity f := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with u hu
      rw [hu]
      exact lintegral_withDensity_eq_lintegral_mul ν
        (show Measurable (g u) from hg.comp (measurable_const.prodMk measurable_id)) hφ
    _ = ∫⁻ u, f u * ∫⁻ v, g u v * φ v ∂ν ∂ν :=
      lintegral_withDensity_eq_lintegral_mul ν hf (by fun_prop)
    _ = ∫⁻ u, ∫⁻ v, (f u * g u v) * φ v ∂ν ∂ν := by
      congr with u
      rw [← lintegral_const_mul _ (by fun_prop)]
      simp only [mul_assoc]
    _ = ∫⁻ v, ∫⁻ u, (f u * g u v) * φ v ∂ν ∂ν :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ v, (∫⁻ u, f u * g u v ∂ν) * φ v ∂ν := by
      congr with v
      exact lintegral_mul_const'' _ (by fun_prop)
    _ = _ := (lintegral_withDensity_eq_lintegral_mul ν (by fun_prop) hφ).symm

/-- A jointly measurable representative of the positive-time density, extended
by zero outside the interval in both coordinates. -/
def ScalarTransitions.interiorDensity {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ) (a b : ℝ) : ℝ≥0∞ := by
  classical
  exact (I.carrier ×ˢ I.carrier).piecewise
    (fun z : ℝ × ℝ => ENNReal.ofReal (p.density t z.1 z.2)) (fun _ => 0) (a,b)

theorem ScalarTransitions.measurable_interiorDensity {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ) (ht : 0 < t) :
    Measurable (Function.uncurry (p.interiorDensity t)) := by
  classical
  unfold ScalarTransitions.interiorDensity Function.uncurry
  apply ContinuousOn.measurable_piecewise
  · exact ENNReal.continuous_ofReal.comp_continuousOn (p.smooth t ht).continuousOn
  · exact continuous_const.continuousOn
  · exact I.measurableSet_carrier.prod I.measurableSet_carrier

theorem ScalarTransitions.interiorDensity_eq {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t a b : ℝ) (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) :
    p.interiorDensity t a b = ENNReal.ofReal (p.density t a b) := by
  classical
  simp [ScalarTransitions.interiorDensity, ha, hb]

theorem ScalarTransitions.coordinateKernel_interiorDensity {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    p.coordinateKernel t x = (volume.restrict I.carrier).withDensity
      (p.interiorDensity t x) := by
  rw [p.coordinateKernel_density t ht x hx]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem I.measurableSet_carrier] with y hy
  exact (p.interiorDensity_eq t x y hx hy).symm

/-- Chapman–Kolmogorov identifies the convolution density almost everywhere;
this assertion uses no pointwise convolution premise. -/
theorem ScalarTransitions.interiorDensity_chapmanKolmogorov_ae
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    p.interiorDensity (s+t) x =ᵐ[volume.restrict I.carrier]
      (fun y => ∫⁻ u, p.interiorDensity s x u * p.interiorDensity t u y
        ∂volume.restrict I.carrier) := by
  have hsm := p.measurable_interiorDensity s (by exact_mod_cast hs)
  have htm := p.measurable_interiorDensity t (by exact_mod_cast ht)
  have hstm := p.measurable_interiorDensity (s+t) (by positivity)
  have hsf : Measurable (p.interiorDensity s x) :=
    hsm.comp (measurable_const.prodMk measurable_id)
  have hstf : Measurable (p.interiorDensity (s+t) x) :=
    hstm.comp (measurable_const.prodMk measurable_id)
  apply (withDensity_eq_iff_of_sigmaFinite hstf.aemeasurable (by fun_prop)).mp
  rw [← NNReal.coe_add, ← p.coordinateKernel_interiorDensity (s+t) (by positivity) x hx,
    p.coordinateKernel_chapmanKolmogorov x hx s t,
    p.coordinateKernel_interiorDensity s hs x hx]
  apply bind_withDensity_formula hsf htm
  apply (ae_withDensity_iff hsf).mpr
  filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
  intro _
  exact p.coordinateKernel_interiorDensity t ht u hu

/-- Scalar pair integrability suffices to convert the genuine measure
composition identity into real-valued density equality almost everywhere. -/
theorem ScalarTransitions.density_chapmanKolmogorov_ae
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier)
    (hInt : ∀ y ∈ I.carrier, IntegrableOn
      (fun u => p.density s x u * p.density t u y) I.carrier volume) :
    (fun y => p.density (s+t) x y) =ᵐ[volume.restrict I.carrier]
      (fun y => ∫ u in I.carrier, p.density s x u * p.density t u y) := by
  filter_upwards [p.interiorDensity_chapmanKolmogorov_ae s t hs ht x hx,
    ae_restrict_mem I.measurableSet_carrier] with y hy hyI
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hn : 0 ≤ᵐ[volume.restrict I.carrier]
      (fun u => p.density s x u * p.density t u y) := by
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
    exact mul_nonneg (p.nonnegative s hsR x hx u hu) (p.nonnegative t htR u hu y hyI)
  have hc : ENNReal.ofReal (∫ u in I.carrier, p.density s x u * p.density t u y) =
      ∫⁻ u in I.carrier, p.interiorDensity s x u * p.interiorDensity t u y := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt y hyI) hn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
    rw [p.interiorDensity_eq s x u hx hu, p.interiorDensity_eq t u y hu hyI,
      ENNReal.ofReal_mul (p.nonnegative s hsR x hx u hu)]
  rw [p.interiorDensity_eq (s+t) x y hx hyI, ← hc] at hy
  have hz := congrArg ENNReal.toReal hy
  simpa only [ENNReal.toReal_ofReal (p.nonnegative (s+t) (by positivity) x hx y hyI),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] using hz

/-- Continuity of the convolved density upgrades law equality to the selected
pointwise Chapman–Kolmogorov identity. Pair integrability and continuity are
analytic inputs, rather than an assumption of the desired identity. -/
theorem ScalarTransitions.density_chapmanKolmogorov
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier)
    (hInt : ∀ y ∈ I.carrier, IntegrableOn
      (fun u => p.density s x u * p.density t u y) I.carrier volume)
    (hCont : ContinuousOn
      (fun y => ∫ u in I.carrier, p.density s x u * p.density t u y) I.carrier)
    (y : ℝ) (hy : y ∈ I.carrier) :
    p.density (s+t) x y = ∫ u in I.carrier, p.density s x u * p.density t u y := by
  apply Measure.eqOn_of_ae_eq (p.density_chapmanKolmogorov_ae s t hs ht x hx hInt)
    _ hCont _ hy
  · exact (p.smooth (s+t) (by positivity)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hx,hz⟩)
  · rw [I.isOpen_carrier.interior_eq]
    exact subset_closure

/-- The explicit scalar analytic inputs supplying the density composition
premise of the determinant/Doob semigroup theorem. -/
theorem ScalarTransitions.scalarDensityChapmanKolmogorov
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hInt : ∀ s > 0, ∀ t > 0, ∀ x ∈ I.carrier, ∀ y ∈ I.carrier,
      IntegrableOn (fun u => p.density s x u * p.density t u y) I.carrier volume)
    (hCont : ∀ s > 0, ∀ t > 0, ∀ x ∈ I.carrier, ContinuousOn
      (fun y => ∫ u in I.carrier, p.density s x u * p.density t u y) I.carrier) :
    ScalarDensityChapmanKolmogorov I p.density := by
  intro s hs t ht x hx y hy
  refine ⟨hInt s hs t ht x hx y hy, ?_⟩
  simpa only [NNReal.coe_mk, NNReal.coe_add] using
    (p.density_chapmanKolmogorov (NNReal.mk s hs.le) (NNReal.mk t ht.le) hs ht x hx
      (hInt s hs t ht x hx) (hCont s hs t ht x hx) y hy).symm

end
end ExactSolIPS
