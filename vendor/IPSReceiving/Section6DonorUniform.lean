import Section6DonorGibbs
import InterlacingDiffusions.Kernel.MultilevelPhysicalProduct
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelLiveReference

/-! The Gibbs array fibre in Section 6.5, arXiv:2210.12450v2.
The Vandermonde ratios telescope to the uniform density on all lower rows. -/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal BigOperators ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

/-- Weakly interlacing lower rows below the fixed physical top. -/
def section6LowerRowsSet : ∀ n, GTPhysicalRow n → Set (LowerRows GTPhysicalRow n)
  | 0, _ => univ
  | n + 1, x => {p | p.1 ∈ fibre x ∧ p.2 ∈ section6LowerRowsSet n p.1}

/-- Product Lebesgue reference measure in descending order of the rows. -/
def section6LowerRowsVolume : ∀ n, Measure (LowerRows GTPhysicalRow n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => (volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)

instance section6LowerRowsVolume_sigmaFinite : ∀ n, SigmaFinite (section6LowerRowsVolume n)
  | 0 => inferInstanceAs (SigmaFinite (Measure.dirac PUnit.unit))
  | n + 1 => by
    let := section6LowerRowsVolume_sigmaFinite n
    change SigmaFinite ((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n))
    infer_instance

/-- The factorial factor for a fibre below a top row with n+1 coordinates. -/
def section6FibreFactorial : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n + 1).factorial : ℝ) * section6FibreFactorial n

theorem section6FibreFactorial_eq_prod (n : ℕ) :
    section6FibreFactorial n = ∏ j ∈ Finset.range n, ((j + 1).factorial : ℝ) := by
  induction n with
  | zero => simp [section6FibreFactorial]
  | succ n ih => rw [section6FibreFactorial, Finset.prod_range_succ, ih, mul_comm]

theorem section6FibreFactorial_pos (n : ℕ) : 0 < section6FibreFactorial n := by
  rw [section6FibreFactorial_eq_prod]
  exact Finset.prod_pos fun j _ => by positivity

/-- The uniform Gibbs law on weakly interlacing lower rows below x.
The index n corresponds to n+1 particles on the top row. -/
def section6UniformLowerRows (n : ℕ) (x : GTPhysicalRow n) :
    Measure (LowerRows GTPhysicalRow n) :=
  ENNReal.ofReal (section6FibreFactorial n / vandermonde x) •
    (section6LowerRowsVolume n).restrict (section6LowerRowsSet n x)

theorem measurableSet_section6LowerRowsGraph :
    ∀ n, MeasurableSet {z : GTPhysicalRow n × LowerRows GTPhysicalRow n |
      z.2 ∈ section6LowerRowsSet n z.1}
  | 0 => MeasurableSet.univ
  | n + 1 => by
    let A : Type := GTPhysicalRow (n + 1) × LowerRows GTPhysicalRow (n + 1)
    let topPair : A → GTPhysicalRow (n+1) × GTPhysicalRow n := fun z => (z.1, z.2.1)
    have htop : Measurable topPair := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    change MeasurableSet ({z : A | z.2.1 ∈ fibre z.1} ∩ {z : A | z.2.2 ∈ section6LowerRowsSet n z.2.1})
    have hbox : MeasurableSet {z : A | z.2.1 ∈ fibre z.1} := by
      simp only [mem_fibre_iff]
      exact (isClosed_unequalInterlacing (n+1)).measurableSet.preimage htop
    exact hbox.inter ((measurableSet_section6LowerRowsGraph n).preimage measurable_snd)

private theorem brownianDensity_mul_section6FibreDensity {n : ℕ}
    (x : GTPhysicalRow (n+1)) (y : GTPhysicalRow n) (hx : StrictMono x) (hy : StrictMono y) :
    ENNReal.ofReal (brownianDensity x y) *
      ENNReal.ofReal (section6FibreFactorial n / vandermonde y) =
      ENNReal.ofReal (section6FibreFactorial (n+1) / vandermonde x) := by
  have hd : 0 ≤ brownianDensity x y :=
    div_nonneg (mul_nonneg (by positivity) (vandermonde_pos hy).le) (vandermonde_pos hx).le
  rw [← ENNReal.ofReal_mul hd]
  congr 1
  change ((n + 1).factorial : ℝ) * vandermonde y / vandermonde x *
    (section6FibreFactorial n / vandermonde y) =
      (((n + 1).factorial : ℝ) * section6FibreFactorial n) / vandermonde x
  field_simp [(vandermonde_pos hx).ne', (vandermonde_pos hy).ne']

variable {I : Set ℝ}

                                                                               
def section6UniformLowerRowsKernel
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) (n : ℕ) :
    Kernel (GTInteriorRow I n) (LowerRows GTPhysicalRow n) :=
  (lowerRowsLink link n).map (mapLowerRows (fun _ x => x.val) n)

instance section6UniformLowerRowsKernel_isMarkov
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    [∀ n, IsMarkovKernel (link n)] (n : ℕ) :
    IsMarkovKernel (section6UniformLowerRowsKernel link n) :=
  Kernel.IsMarkovKernel.map _ (measurable_mapLowerRows _ (fun _ => measurable_subtype_coe) n)

/-- The adjacent Vandermonde ratios telescope in the full Gibbs product to
a constant density on exactly the source's interlacing fibre. -/
theorem section6UniformLowerRowsKernel_apply
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    [∀ n, IsMarkovKernel (link n)]
    (hLink : ∀ n (x : GTInteriorRow I (n+1)),
      Measure.map Subtype.val (link n x) = brownianMeasure x.val) :
    ∀ n (x : GTInteriorRow I n),
      section6UniformLowerRowsKernel link n x = section6UniformLowerRows n x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [section6UniformLowerRowsKernel, Kernel.map_apply _
      (measurable_mapLowerRows _ (fun _ => measurable_subtype_coe) _)]
    change Measure.map (fun _ : PUnit => (PUnit.unit : PUnit)) (Measure.dirac PUnit.unit) = _
    rw [Measure.map_dirac' measurable_const]
    simp [section6UniformLowerRows, section6LowerRowsVolume, section6LowerRowsSet,
      section6FibreFactorial, vandermonde]
  | succ n ih =>
    intro x
    let read (i : ℕ) (y : GTInteriorRow I i) : GTPhysicalRow i := y.val
    let f : LowerRows (GTInteriorRow I) n → LowerRows GTPhysicalRow n := mapLowerRows read n
    have hf : Measurable f := measurable_mapLowerRows read (fun _ => measurable_subtype_coe) n
    let F : LowerRows (GTInteriorRow I) (n+1) → LowerRows GTPhysicalRow (n+1) :=
      mapLowerRows read (n+1)
    have hF : Measurable F := measurable_mapLowerRows read (fun _ => measurable_subtype_coe) (n+1)
    ext s hs
    let q : Set (GTPhysicalRow n × LowerRows GTPhysicalRow n) :=
      s ∩ {z | z.2 ∈ section6LowerRowsSet n z.1}
    have hq : MeasurableSet q := hs.inter (measurableSet_section6LowerRowsGraph n)
    let G (y : GTPhysicalRow n) : ℝ≥0∞ := section6LowerRowsVolume n (Prod.mk y ⁻¹' q)
    have hG : Measurable G := measurable_measure_prodMk_left hq
    let w (y : GTPhysicalRow n) : ℝ≥0∞ := ENNReal.ofReal (section6FibreFactorial n / vandermonde y)
    have hw : Measurable w :=
      ENNReal.measurable_ofReal.comp (measurable_const.div continuous_vandermonde.measurable)
    change ((lowerRowsLink link (n+1)).map F x) s = _
    rw [Kernel.map_apply _ hF, Measure.map_apply hF hs]
    change (link n ⊗ₖ (lowerRowsLink link n).comap Prod.snd measurable_snd) x (F ⁻¹' s) = _
    rw [Kernel.compProd_apply (hF hs)]
    have hPull (y : GTInteriorRow I n) :
        (lowerRowsLink link n).comap Prod.snd
          (@measurable_snd (GTInteriorRow I (n+1)) (GTInteriorRow I n) inferInstance inferInstance) (x,y) (Prod.mk y ⁻¹' (F ⁻¹' s)) =
          w y.val * G y.val := by
      rw [Kernel.comap_apply]
      change lowerRowsLink link n y (f ⁻¹' (Prod.mk y.val ⁻¹' s)) = _
      have hSection : MeasurableSet (Prod.mk y.val ⁻¹' s) := measurable_prodMk_left hs
      rw [← Measure.map_apply hf hSection]
      have hy := ih y
      change (lowerRowsLink link n).map f y = _ at hy
      rw [← Kernel.map_apply _ hf, hy, section6UniformLowerRows, Measure.smul_apply,
        Measure.restrict_apply hSection]
      rfl
    simp_rw [hPull]
    have hMap : (∫⁻ y, w y * G y ∂(Measure.map (Subtype.val : GTInteriorRow I n → GTPhysicalRow n) (link n x))) =
        ∫⁻ y : GTInteriorRow I n, w y.val * G y.val ∂link n x :=
      lintegral_map (hw.mul hG) measurable_subtype_coe
    rw [← hMap, hLink n x, brownianMeasure]
    let ν : Measure (GTPhysicalRow n) := volume.restrict (fibre x.val)
    let D (y : GTPhysicalRow n) := ENNReal.ofReal (brownianDensity x.val y)
    have hD : Measurable D := ENNReal.measurable_ofReal.comp
      ((measurable_brownianDensity (n+1)).comp (measurable_const.prodMk measurable_id))
    have hDensity : (∫⁻ y, w y * G y ∂ν.withDensity D) =
        ∫⁻ y, D y * (w y * G y) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul ν hD (hw.mul hG)
    rw [hDensity]
    have hStrict : ∀ᵐ y ∂ν, StrictMono y := by
      have hInj : ∀ᵐ y ∂(volume : Measure (GTPhysicalRow n)), Function.Injective y := by
        rw [volume_pi]
        exact ae_injective_tuple volume (n+1)
      filter_upwards [ae_restrict_of_ae hInj, ae_restrict_mem (measurableSet_fibre x.val)] with y hi hy
      exact (monotone_of_mem_fibre x.property.1.monotone hy).strictMono_of_injective hi
    have hTel : (fun y : GTPhysicalRow n => ENNReal.ofReal (brownianDensity x.val y) *
          (w y * G y)) =ᵐ[ν]
        fun y => ENNReal.ofReal (section6FibreFactorial (n+1) / vandermonde x.val) * G y := by
      filter_upwards [hStrict] with y hy
      rw [← mul_assoc, brownianDensity_mul_section6FibreDensity _ _ x.property.1 hy]
    rw [lintegral_congr_ae hTel, lintegral_const_mul _ hG]
    let s' : Set (GTPhysicalRow n × LowerRows GTPhysicalRow n) := s
    let T : Set (GTPhysicalRow n × LowerRows GTPhysicalRow n) := section6LowerRowsSet (n+1) x.val
    have hs' : MeasurableSet s' := hs
    change _ = (ENNReal.ofReal (section6FibreFactorial (n+1) / vandermonde x.val) •
      ((volume : Measure (GTPhysicalRow n)).prod (section6LowerRowsVolume n)).restrict T) s'
    rw [Measure.smul_apply, Measure.restrict_apply hs']
    have hqeq : s' ∩ T = q ∩ (fibre x.val ×ˢ univ) := by
      ext p
      change (p ∈ s' ∧ p.1 ∈ fibre x.val ∧ p.2 ∈ section6LowerRowsSet n p.1) ↔
        (p ∈ s' ∧ p.2 ∈ section6LowerRowsSet n p.1) ∧ (p.1 ∈ fibre x.val ∧ True)
      constructor
      · rintro ⟨hp, hb, hr⟩
        exact ⟨⟨hp, hr⟩, hb, trivial⟩
      · rintro ⟨⟨hp, hr⟩, hb, _⟩
        exact ⟨hp, hb, hr⟩
    rw [hqeq, ← Measure.restrict_apply hq, ← Measure.restrict_prod_eq_prod_univ,
      Measure.prod_apply hq]
    rfl

end ExactSolIPS.Reuse
