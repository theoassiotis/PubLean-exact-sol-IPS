module

public import ExactSolIPS.ContinuousAndreief

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual ordered reference measure for one fixed-size row. -/
def orderedRowMeasure (I : Interval) (N : ℕ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N => volume).restrict {y | strictChamber I y}

/-- The scalar link determinant connecting two consecutive fixed-size rows. -/
def fixedRowLinkDeterminant {N : ℕ} (K : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) : ℝ :=
  (Matrix.of (fun i j => K (x i) (y j))).det

/-- Left boundary functions propagated through a finite chain of scalar links. -/
def propagatedChainFunctions {N : ℕ} (I : Interval) (f : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) : ℕ → Fin N → ℝ → ℝ
  | 0 => f
  | n + 1 => fun i v => ∫ u in I.carrier, propagatedChainFunctions I f K n i u * K n u v

/-- The actual iterated ordered integral of the left boundary determinant and
successive link determinants, with the last row fixed. No contraction is built
into this definition. -/
def orderedChainFold {N : ℕ} (I : Interval) (f : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) : ℕ → (Fin N → ℝ) → ℝ
  | 0 => fun y => (Matrix.of (fun i j => f i (y j))).det
  | n + 1 => fun y => ∫ z, orderedChainFold I f K n z * fixedRowLinkDeterminant (K n) z y
      ∂orderedRowMeasure I N

/-- The strict ordered chamber is Borel. -/
theorem measurableSet_strictChamber (I : Interval) (N : ℕ) :
    MeasurableSet {y : Fin N → ℝ | strictChamber I y} := by
  have hs : MeasurableSet {y : Fin N → ℝ | StrictMono y} := by
    simpa [permutationChamber] using measurableSet_permutationChamber (1 : Equiv.Perm (Fin N))
  have hi : MeasurableSet {y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) I.measurableSet_carrier)
  exact hi.inter hs

/-- The two-determinant contraction with the transition determinant in its
physical source/target orientation. -/
theorem ordered_boundary_link_contraction {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (y : Fin N → ℝ)
    (hpair : ∀ i j, IntegrableOn (fun u => f i u * K u (y j)) I.carrier volume) :
    Integrable (fun z => (Matrix.of (fun i j => f i (z j))).det * fixedRowLinkDeterminant K z y)
      (orderedRowMeasure I N) ∧
    (∫ z, (Matrix.of (fun i j => f i (z j))).det * fixedRowLinkDeterminant K z y
      ∂orderedRowMeasure I N) =
      (Matrix.of (fun i j => ∫ u in I.carrier, f i u * K u (y j))).det := by
  have heq : andreiefIntegrand f (fun j u => K u (y j)) = fun z =>
      (Matrix.of (fun i j => f i (z j))).det * fixedRowLinkDeterminant K z y := by
    funext z
    unfold andreiefIntegrand fixedRowLinkDeterminant
    have ht : (Matrix.of (fun i j : Fin N => K (z j) (y i))) =
        (Matrix.of (fun i j : Fin N => K (z i) (y j))).transpose := rfl
    rw [ht, Matrix.det_transpose]
  have h := integral_andreief_ordered_interval I f (fun j u => K u (y j)) hpair
  rw [heq] at h
  exact h

/-- Repeated continuous Andréief contracts the complete ordered chain, with its
last row fixed, into the determinant of scalar propagated boundary functions.
Only the scalar pairing integrability at the exact induction stages is assumed. -/
theorem orderedChainFold_eq_det {N : ℕ} (I : Interval) (f : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hpair : ∀ n < m, ∀ i v, v ∈ I.carrier →
      IntegrableOn (fun u => propagatedChainFunctions I f K n i u * K n u v) I.carrier volume)
    (y : Fin N → ℝ) (hy : ∀ j, y j ∈ I.carrier) :
    orderedChainFold I f K m y =
      (Matrix.of (fun i j => propagatedChainFunctions I f K m i (y j))).det := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [orderedChainFold]
      have hcon := ordered_boundary_link_contraction I (propagatedChainFunctions I f K m)
        (K m) y (fun i j => hpair m (by omega) i (y j) (hy j))
      calc
        _ = ∫ z, (Matrix.of (fun i j => propagatedChainFunctions I f K m i (z j))).det *
            fixedRowLinkDeterminant (K m) z y ∂orderedRowMeasure I N := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
            (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with z hz
          rw [ih (fun n hn => hpair n (by omega)) z hz.1]
        _ = _ := hcon.2

/-- Integrating the last boundary determinant leaves exactly the endpoint Gram
matrix determinant. This is an actual finite iterated chain integral, with the
exact ordered-chamber normalization one. -/
theorem orderedChainFold_endpoint_gram {N : ℕ} (I : Interval)
    (f g : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hpair : ∀ n < m, ∀ i v, v ∈ I.carrier →
      IntegrableOn (fun u => propagatedChainFunctions I f K n i u * K n u v) I.carrier volume)
    (hend : ∀ i j, IntegrableOn
      (fun u => propagatedChainFunctions I f K m i u * g j u) I.carrier volume) :
    Integrable (fun y => orderedChainFold I f K m y * (Matrix.of (fun i j => g i (y j))).det)
      (orderedRowMeasure I N) ∧
    (∫ y, orderedChainFold I f K m y * (Matrix.of (fun i j => g i (y j))).det
      ∂orderedRowMeasure I N) =
      (Matrix.of (fun i j => ∫ u in I.carrier, propagatedChainFunctions I f K m i u * g j u)).det := by
  have h := integral_andreief_ordered_interval I (propagatedChainFunctions I f K m) g hend
  have hae : (fun y => orderedChainFold I f K m y * (Matrix.of (fun i j => g i (y j))).det) =ᵐ[
      orderedRowMeasure I N] andreiefIntegrand (propagatedChainFunctions I f K m) g := by
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    rw [orderedChainFold_eq_det I f K m hpair y hy.1]
    rfl
  refine ⟨h.1.congr hae.symm, ?_⟩
  exact (integral_congr_ae hae).trans h.2

/-- Histories of `m` ordered rows, before a separately fixed terminal row.
The zero-row history is a harmless singleton. -/
def ChainHistory (N : ℕ) : ℕ → Type
  | 0 => Unit
  | m + 1 => ChainHistory N m × (Fin N → ℝ)

instance chainHistoryMeasurableSpace (N : ℕ) : (m : ℕ) → MeasurableSpace (ChainHistory N m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | m + 1 => MeasurableSpace.prod (chainHistoryMeasurableSpace N m) inferInstance

/-- The actual finite product reference measure on the history rows. -/
def chainHistoryMeasure (I : Interval) (N : ℕ) : (m : ℕ) → Measure (ChainHistory N m)
  | 0 => Measure.dirac ()
  | m + 1 => (chainHistoryMeasure I N m).prod (orderedRowMeasure I N)

instance sigmaFinite_orderedRowMeasure (I : Interval) (N : ℕ) :
    SigmaFinite (orderedRowMeasure I N) := by
  unfold orderedRowMeasure
  infer_instance

instance sigmaFinite_chainHistoryMeasure (I : Interval) (N m : ℕ) :
    SigmaFinite (chainHistoryMeasure I N m) := by
  induction m with
  | zero => change SigmaFinite (Measure.dirac () : Measure Unit); infer_instance
  | succ m ih =>
    let := ih
    change SigmaFinite ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))
    infer_instance

/-- Literal product of the left determinant and all scalar link determinants,
with a fixed last row. No integration or contracted expression occurs here. -/
def chainHistoryDensity {N : ℕ} (f : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) :
    (m : ℕ) → ChainHistory N m → (Fin N → ℝ) → ℝ
  | 0 => fun _ y => (Matrix.of (fun i j => f i (y j))).det
  | m + 1 => fun h y => chainHistoryDensity f K m h.1 h.2 * fixedRowLinkDeterminant (K m) h.2 y

/-- Explicit absolute-integrability input for each fixed-terminal prefix. This
is an analytic density bound, not a premise of the desired contraction identity. -/
def HasIntegrableChainPrefixes {N : ℕ} (I : Interval) (f : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ n ≤ m, ∀ y : Fin N → ℝ, (∀ j, y j ∈ I.carrier) →
    Integrable (fun h => chainHistoryDensity f K n h y) (chainHistoryMeasure I N n)

/-- Fubini identifies the genuine finite product-chain marginal with the
iterated ordered fold. All prefix absolute integrability is explicit. -/
theorem integral_chainHistoryDensity_eq_orderedChainFold {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hprefix : HasIntegrableChainPrefixes I f K m)
    (y : Fin N → ℝ) (hy : ∀ j, y j ∈ I.carrier) :
    (∫ h, chainHistoryDensity f K m h y ∂chainHistoryMeasure I N m) =
      orderedChainFold I f K m y := by
  induction m generalizing y with
  | zero =>
    change (∫ _ : Unit, (Matrix.of (fun i j => f i (y j))).det ∂Measure.dirac ()) = _
    rw [integral_dirac]
    rfl
  | succ m ih =>
    have hint : Integrable (fun h : ChainHistory N m × (Fin N → ℝ) =>
        chainHistoryDensity f K m h.1 h.2 * fixedRowLinkDeterminant (K m) h.2 y)
        ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)) :=
      hprefix (m + 1) (by omega) y hy
    change (∫ h : ChainHistory N m × (Fin N → ℝ),
      chainHistoryDensity f K m h.1 h.2 * fixedRowLinkDeterminant (K m) h.2 y
        ∂((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) = _
    rw [integral_prod_symm _ hint]
    simp_rw [integral_mul_const]
    rw [orderedChainFold]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with z hz
    rw [ih (fun n hn => hprefix n (by omega)) z hz.1]

/-- The full fixed-size product-chain density from Proposition 5.6. -/
def fixedSizeChainDensity {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ) (h : ChainHistory N m × (Fin N → ℝ)) : ℝ :=
  chainHistoryDensity f K m h.1 h.2 * (Matrix.of (fun i j => g i (h.2 j))).det

/-- Genuine finite product-chain integral equals the endpoint Gram determinant.
The exact ordered normalization is one. Stagewise scalar pairing integrability,
fixed-terminal prefix integrability, and full joint-density integrability are
all displayed; no Fubini interchange is justified only formally. -/
theorem integral_fixedSizeChainDensity_eq_gram {N : ℕ} (I : Interval)
    (f g : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hpair : ∀ n < m, ∀ i v, v ∈ I.carrier →
      IntegrableOn (fun u => propagatedChainFunctions I f K n i u * K n u v) I.carrier volume)
    (hend : ∀ i j, IntegrableOn
      (fun u => propagatedChainFunctions I f K m i u * g j u) I.carrier volume)
    (hprefix : HasIntegrableChainPrefixes I f K m)
    (hjoint : Integrable (fixedSizeChainDensity f g K m)
      ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) :
    (∫ h, fixedSizeChainDensity f g K m h
      ∂((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) =
        (Matrix.of (fun i j => ∫ u in I.carrier, propagatedChainFunctions I f K m i u * g j u)).det := by
  change Integrable (fun h : ChainHistory N m × (Fin N → ℝ) => chainHistoryDensity f K m h.1 h.2 *
    (Matrix.of (fun i j => g i (h.2 j))).det) _ at hjoint
  change (∫ h, chainHistoryDensity f K m h.1 h.2 * (Matrix.of (fun i j => g i (h.2 j))).det
    ∂((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) = _
  rw [integral_prod_symm _ hjoint]
  simp_rw [integral_mul_const]
  calc
    _ = ∫ y, orderedChainFold I f K m y * (Matrix.of (fun i j => g i (y j))).det
        ∂orderedRowMeasure I N := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
        (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
      rw [integral_chainHistoryDensity_eq_orderedChainFold I f K m hprefix y hy.1]
    _ = _ := (orderedChainFold_endpoint_gram I f g K m hpair hend).2

/-- The endpoint Gram matrix after all scalar links have been contracted. -/
def chainEndpointGram {N : ℕ} (I : Interval) (f g : Fin N → ℝ → ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => ∫ u in I.carrier, propagatedChainFunctions I f K m i u * g j u)

/-- A nonzero endpoint Gram determinant gives the exact finite signed-density
normalization. No positivity of the determinant product is asserted. -/
theorem normalized_fixedSizeChainDensity_integral {N : ℕ} (I : Interval)
    (f g : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hpair : ∀ n < m, ∀ i v, v ∈ I.carrier →
      IntegrableOn (fun u => propagatedChainFunctions I f K n i u * K n u v) I.carrier volume)
    (hend : ∀ i j, IntegrableOn
      (fun u => propagatedChainFunctions I f K m i u * g j u) I.carrier volume)
    (hprefix : HasIntegrableChainPrefixes I f K m)
    (hjoint : Integrable (fixedSizeChainDensity f g K m)
      ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)))
    (hgram : (chainEndpointGram I f g K m).det ≠ 0) :
    Integrable (fun h => fixedSizeChainDensity f g K m h / (chainEndpointGram I f g K m).det)
      ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)) ∧
    (∫ h, fixedSizeChainDensity f g K m h / (chainEndpointGram I f g K m).det
      ∂((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) = 1 := by
  refine ⟨hjoint.div_const _, ?_⟩
  rw [integral_div, integral_fixedSizeChainDensity_eq_gram I f g K m hpair hend hprefix hjoint]
  exact div_self hgram

/-- Biorthogonal endpoint functions make the unnormalized ordered chain have
mass exactly one, as required for the fixed-row density in Proposition 5.6. -/
theorem fixedSizeChainDensity_integral_eq_one_of_biorthogonal {N : ℕ} (I : Interval)
    (f g : Fin N → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (m : ℕ)
    (hpair : ∀ n < m, ∀ i v, v ∈ I.carrier →
      IntegrableOn (fun u => propagatedChainFunctions I f K n i u * K n u v) I.carrier volume)
    (hend : ∀ i j, IntegrableOn
      (fun u => propagatedChainFunctions I f K m i u * g j u) I.carrier volume)
    (hprefix : HasIntegrableChainPrefixes I f K m)
    (hjoint : Integrable (fixedSizeChainDensity f g K m)
      ((chainHistoryMeasure I N m).prod (orderedRowMeasure I N)))
    (hbiorthogonal : ∀ i j, (∫ u in I.carrier,
      propagatedChainFunctions I f K m i u * g j u) = if i = j then 1 else 0) :
    (∫ h, fixedSizeChainDensity f g K m h
      ∂((chainHistoryMeasure I N m).prod (orderedRowMeasure I N))) = 1 := by
  rw [integral_fixedSizeChainDensity_eq_gram I f g K m hpair hend hprefix hjoint]
  have hm : (Matrix.of (fun i j => ∫ u in I.carrier,
      propagatedChainFunctions I f K m i u * g j u)) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hbiorthogonal]
  rw [hm, Matrix.det_one]

end
end ExactSolIPS
