module

public import InterlacingDiffusions.Analysis.SpectralGroundState
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic

/-! Expansion (39) on the strict chamber follows from finite exterior
power Parseval and absolute summability of the increasing selections. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Matrix
open scoped Topology BigOperators InnerProductSpace

namespace InterlacingDiffusions

private theorem exterior_basis_repr_ιMulti
    {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ ι) (s : powersetCard ι n) :
    ((EuclideanSpace.basisFun ι ℝ).exteriorPower n).repr (exteriorPower.ιMulti ℝ n x) s =
      (Matrix.of fun i j => x j (powersetCard.ofFinEmbEquiv.symm s i)).det := by
  rw [← OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,← Matrix.det_transpose]
  congr 1

/-- Finite Cauchy–Binet for two real feature matrices. -/
theorem det_featurePair_eq_sum_minors
    {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}
    (u v : ι → Fin n → ℝ) :
    (Matrix.of fun i j => ∑ k, u k i * v k j).det =
      ∑ s : powersetCard ι n,
        (Matrix.of fun i j => u (powersetCard.ofFinEmbEquiv.symm s i) j).det *
          (Matrix.of fun i j => v (powersetCard.ofFinEmbEquiv.symm s i) j).det := by
  let x (i : Fin n) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k => u k i)
  let y (i : Fin n) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k => v k i)
  let z := exteriorPower.ιMulti ℝ n x
  let w := exteriorPower.ιMulti ℝ n y
  let B := (EuclideanSpace.basisFun ι ℝ).exteriorPower n
  have hLeft : inner ℝ z w = (Matrix.of fun i j => ∑ k, u k i*v k j).det := by
    rw [exteriorPower.inner_ιMulti_ιMulti,← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply,Matrix.of_apply,PiLp.inner_apply,
      RCLike.inner_apply,conj_trivial,x,y,mul_comm]
  rw [← hLeft,← B.sum_inner_mul_inner z w]
  apply Finset.sum_congr rfl
  intro s _
  rw [← real_inner_comm z (B s),← B.repr_apply_apply,← B.repr_apply_apply,
    show B.repr z s = _ from exterior_basis_repr_ιMulti x s,
    show B.repr w s = _ from exterior_basis_repr_ιMulti y s]

def spectralSelectionNatEmbedding (n N : ℕ) :
    powersetCard (Fin N) n ↪ powersetCard ℕ n where
  toFun := powersetCard.map n Fin.valEmbedding
  inj' := by
    intro s t h
    apply Subtype.ext
    exact Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)

/-- All increasing spectral selections whose indices lie below the
scalar truncation. -/
def spectralSelectionsBelow (n N : ℕ) : Finset (powersetCard ℕ n) :=
  Finset.univ.map (spectralSelectionNatEmbedding n N)

theorem mem_spectralSelectionsBelow {n N : ℕ} {s : powersetCard ℕ n} :
    s ∈ spectralSelectionsBelow n N ↔ ∀ k ∈ s, k < N := by
  constructor
  · intro hs k hk
    unfold spectralSelectionsBelow at hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hs
    change k ∈ powersetCard.map n Fin.valEmbedding t at hk
    obtain ⟨i,_,rfl⟩ := (powersetCard.mem_map_iff_mem_range n Fin.valEmbedding t k).mp hk
    exact i.isLt
  · intro hs
    let v := s.val.preimage (Fin.val : Fin N → ℕ) Fin.val_injective.injOn
    have hv : v.map Fin.valEmbedding = s.val := by
      ext k
      constructor
      · intro hk
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_preimage.mp hi
      · intro hk
        exact Finset.mem_map.mpr ⟨⟨k,hs k hk⟩,Finset.mem_preimage.mpr hk,rfl⟩
    have hCard : v.card = n := by rw [← Finset.card_map Fin.valEmbedding,hv,s.prop]
    unfold spectralSelectionsBelow
    exact Finset.mem_map.mpr ⟨⟨v,hCard⟩,Finset.mem_univ _,Subtype.ext hv⟩

theorem spectralSelectionsBelow_mono (n : ℕ) : Monotone (spectralSelectionsBelow n) :=
  fun _ _ h _ hs => mem_spectralSelectionsBelow.mpr (fun k hk => (mem_spectralSelectionsBelow.mp hs k hk).trans_le h)

theorem tendsto_spectralSelectionsBelow_atTop (n : ℕ) :
    Tendsto (spectralSelectionsBelow n) atTop atTop := by
  apply (spectralSelectionsBelow_mono n).tendsto_atTop_finset
  intro s
  exact ⟨s.val.sup id+1,mem_spectralSelectionsBelow.mpr
    (fun k hk => (Finset.le_sup (f := id) hk).trans_lt (Nat.lt_succ_self _))⟩

private theorem spectralSelectionNatEmbedding_enumeration {n N : ℕ}
    (s : powersetCard (Fin N) n) (i : Fin n) :
    powersetCard.ofFinEmbEquiv.symm (spectralSelectionNatEmbedding n N s) i =
      (powersetCard.ofFinEmbEquiv.symm s i : ℕ) := by
  let a : Fin n ↪o ℕ := powersetCard.ofFinEmbEquiv.symm (spectralSelectionNatEmbedding n N s)
  let b : Fin n ↪o Fin N := powersetCard.ofFinEmbEquiv.symm s
  have hb : StrictMono (fun i => (b i : ℕ)) := fun _ _ h => b.strictMono h
  apply congrFun (a.strictMono.eq_of_range_eq hb ?_) i
  ext k
  change k ∈ Set.range a ↔ k ∈ Set.range (fun i => (b i : ℕ))
  change k ∈ Set.range a ↔ k ∈ Set.range ((Fin.valEmbedding : Fin N → ℕ) ∘ b)
  rw [powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,Set.range_comp]
  change k ∈ powersetCard.map n Fin.valEmbedding s ↔ k ∈ (Fin.valEmbedding : Fin N → ℕ) '' Set.range b
  have hRange : Set.range b = (s : Set (Fin N)) := by
    ext j
    exact powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j
  rw [powersetCard.mem_map_iff_mem_range,hRange]

/-- The minor of a scalar feature family selected in increasing order. -/
def spectralFeatureMinor {n : ℕ} (u : ℕ → ℝ → ℝ)
    (s : powersetCard ℕ n) (x : Fin n → ℝ) : ℝ :=
  spectralDeterminant (fun i => u (powersetCard.ofFinEmbEquiv.symm s i)) x

/-- Exact Cauchy–Binet at an arbitrary natural scalar truncation. -/
theorem determinantKernel_truncation_eq_sum_spectralFeatureMinor {n : ℕ}
    (u : ℕ → ℝ → ℝ) (x y : Fin n → ℝ) (N : ℕ) :
    determinantKernel (fun x y => ∑ k ∈ Finset.range N, u k x * u k y) x y =
      ∑ s ∈ spectralSelectionsBelow n N, spectralFeatureMinor u s x * spectralFeatureMinor u s y := by
  have h := det_featurePair_eq_sum_minors
    (fun (k : Fin N) i => u k (x i)) (fun (k : Fin N) i => u k (y i))
  simp_rw [← Fin.sum_univ_eq_sum_range] at *
  rw [spectralSelectionsBelow,Finset.sum_map]
  rw [determinantKernel,h]
  apply Finset.sum_congr rfl
  intro s _
  simp only [spectralFeatureMinor,spectralDeterminant,spectralSelectionNatEmbedding_enumeration]

private theorem tendsto_spectralFeatureMinor_partialSum {n : ℕ}
    (u : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : Fin n → ℝ)
    (hQ : ∀ i j, HasSum (fun k => u k (x i) * u k (y j)) (q (x i) (y j))) :
    Tendsto (fun N => ∑ s ∈ spectralSelectionsBelow n N,
      spectralFeatureMinor u s x * spectralFeatureMinor u s y)
      atTop (𝓝 (determinantKernel q x y)) := by
  simp_rw [← determinantKernel_truncation_eq_sum_spectralFeatureMinor]
  apply continuous_id.matrix_det.continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => (hQ i j).tendsto_sum_nat))

/-- Diagonal spectral minors have a summable sum of squares. -/
theorem hasSum_spectralFeatureMinor_sq {n : ℕ}
    (u : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (hQ : ∀ i j, HasSum (fun k => u k (x i) * u k (x j)) (q (x i) (x j))) :
    HasSum (fun s : powersetCard ℕ n => (spectralFeatureMinor u s x)^2)
      (determinantKernel q x x) := by
  let a (s : powersetCard ℕ n) := (spectralFeatureMinor u s x)^2
  have ht : Tendsto (fun N => ∑ s ∈ spectralSelectionsBelow n N, a s)
      atTop (𝓝 (determinantKernel q x x)) := by
    simpa only [a,pow_two] using tendsto_spectralFeatureMinor_partialSum u q x x hQ
  have hCofinal := tendsto_spectralSelectionsBelow_atTop n
  have hs : Summable a := summable_of_sum_le (fun _ => sq_nonneg _) (fun F => by
    apply ge_of_tendsto ht
    filter_upwards [tendsto_atTop.mp hCofinal F] with N hNF
    exact Finset.sum_le_sum_of_subset_of_nonneg hNF (fun _ _ _ => sq_nonneg _))
  have he := tendsto_nhds_unique (hs.hasSum.comp hCofinal) ht
  exact he ▸ hs.hasSum

private theorem abs_mul_le_half_sq_add_sq (a b : ℝ) :
    ‖a*b‖ ≤ (a^2+b^2)/2 := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]

/-- The full determinant expansion is absolutely summable for every pair
of vectors where the scalar expansions hold, including both diagonals. -/
theorem hasSum_spectralFeatureMinor_mul {n : ℕ}
    (u : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : Fin n → ℝ)
    (hX : ∀ i j, HasSum (fun k => u k (x i) * u k (x j)) (q (x i) (x j)))
    (hY : ∀ i j, HasSum (fun k => u k (y i) * u k (y j)) (q (y i) (y j)))
    (hQ : ∀ i j, HasSum (fun k => u k (x i) * u k (y j)) (q (x i) (y j))) :
    HasSum (fun s : powersetCard ℕ n => spectralFeatureMinor u s x*spectralFeatureMinor u s y)
      (determinantKernel q x y) ∧
    Summable (fun s : powersetCard ℕ n => ‖spectralFeatureMinor u s x*spectralFeatureMinor u s y‖) := by
  let a (s : powersetCard ℕ n) := spectralFeatureMinor u s x*spectralFeatureMinor u s y
  have hs :=
    ((hasSum_spectralFeatureMinor_sq u q x hX).summable.add
      (hasSum_spectralFeatureMinor_sq u q y hY).summable).div_const 2
  have hNorm : Summable (fun s => ‖a s‖) := hs.of_norm_bounded fun s => by
    rw [Real.norm_of_nonneg (norm_nonneg (a s))]
    exact abs_mul_le_half_sq_add_sq _ _
  have hA := Summable.of_norm hNorm
  have he := tendsto_nhds_unique
    (hA.hasSum.comp (tendsto_spectralSelectionsBelow_atTop n))
    (tendsto_spectralFeatureMinor_partialSum u q x y hQ)
  exact ⟨he ▸ hA.hasSum,hNorm⟩

/-- The term of the printed expansion (39), with natural indices starting
at zero. -/
def spectralChamberExpansionTerm {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (s : powersetCard ℕ n) (x y : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin n, lam (powersetCard.ofFinEmbEquiv.symm s i))*t) *
    spectralFeatureMinor φ s x * spectralFeatureMinor φ s y

private theorem spectralChamberExpansionTerm_eq_featureMinor {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (s : powersetCard ℕ n) (x y : Fin n → ℝ) :
    spectralChamberExpansionTerm lam φ t s x y =
      spectralFeatureMinor (fun k z => Real.exp (-lam k*t/2)*φ k z) s x *
      spectralFeatureMinor (fun k z => Real.exp (-lam k*t/2)*φ k z) s y := by
  let f : Fin n → ℕ := powersetCard.ofFinEmbEquiv.symm s
  have hScale (z : Fin n → ℝ) :
      spectralFeatureMinor (fun k z => Real.exp (-lam k*t/2)*φ k z) s z =
        (∏ i, Real.exp (-lam (f i)*t/2)) * spectralFeatureMinor φ s z := by
    exact Matrix.det_mul_column (fun i => Real.exp (-lam (f i)*t/2))
      (Matrix.of fun i j => φ (f i) (z j))
  rw [hScale,hScale,← Real.exp_sum,spectralChamberExpansionTerm]
  change Real.exp (-(∑ i, lam (f i))*t) * _ * _ = _
  rw [show (∑ i, -lam (f i)*t/2) = -(∑ i, lam (f i))*t/2 by
    rw [← Finset.sum_div,← Finset.sum_mul,Finset.sum_neg_distrib]]
  rw [show Real.exp (-(∑ i, lam (f i))*t) =
      Real.exp (-(∑ i, lam (f i))*t/2)*Real.exp (-(∑ i, lam (f i))*t/2) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

private theorem halfTime_weight_mul (c t a b : ℝ) :
    (Real.exp (-c*t/2)*a)*(Real.exp (-c*t/2)*b) = Real.exp (-c*t)*a*b := by
  rw [mul_mul_mul_comm,← Real.exp_add]
  rw [show -c*t/2 + -c*t/2 = -c*t by ring]
  ring

/-- The ordered Karlin–McGregor expansion in equation (39) is an
absolutely summable series, under the scalar expansion on interior pairs. -/
theorem determinantKernel_spectral_hasSum {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ) (q : ℝ → ℝ → ℝ)
    (I : Set ℝ)
    (hQ : ∀ u ∈ I, ∀ v ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k u*φ k v) (q u v))
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    HasSum (fun s : powersetCard ℕ n => spectralChamberExpansionTerm lam φ t s x y)
      (determinantKernel q x y) ∧
    Summable (fun s : powersetCard ℕ n => ‖spectralChamberExpansionTerm lam φ t s x y‖) := by
  let u (k : ℕ) (z : ℝ) := Real.exp (-lam k*t/2)*φ k z
  have h (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) :
      HasSum (fun k => u k a*u k b) (q a b) := by
    apply (hQ a ha b hb).congr_fun
    intro k
    exact halfTime_weight_mul _ _ _ _
  simp_rw [spectralChamberExpansionTerm_eq_featureMinor]
  exact hasSum_spectralFeatureMinor_mul u q x y (fun i j => h _ (hx i) _ (hx j))
    (fun i j => h _ (hy i) _ (hy j)) (fun i j => h _ (hx i) _ (hy j))

/-- For nested finite sums, the mixed tail is controlled by the two
nonnegative diagonal tails. -/
private theorem norm_sum_mul_sub_le_of_subset {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) {S T : Finset ι} (hST : S ⊆ T) :
    ‖(∑ s ∈ T, a s*b s) - ∑ s ∈ S, a s*b s‖ ≤
      (((∑ s ∈ T, a s*a s) - ∑ s ∈ S, a s*a s) +
        ((∑ s ∈ T, b s*b s) - ∑ s ∈ S, b s*b s))/2 := by
  have hDiff (f : ι → ℝ) :
      (∑ s ∈ T, f s) - ∑ s ∈ S, f s = ∑ s ∈ T \ S, f s :=
    sub_eq_of_eq_add (Finset.sum_sdiff hST).symm
  rw [hDiff,hDiff,hDiff]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_le_sum (fun s _ => by
    simpa only [pow_two] using abs_mul_le_half_sq_add_sq (a s) (b s))

private theorem norm_detKernel_sub_spectralFeaturePartial_le {n : ℕ}
    (u : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : Fin n → ℝ)
    (hX : ∀ i j, HasSum (fun k => u k (x i)*u k (x j)) (q (x i) (x j)))
    (hY : ∀ i j, HasSum (fun k => u k (y i)*u k (y j)) (q (y i) (y j)))
    (hXY : ∀ i j, HasSum (fun k => u k (x i)*u k (y j)) (q (x i) (y j)))
    (N : ℕ) :
    let S (M : ℕ) (x y : Fin n → ℝ) := ∑ s ∈ spectralSelectionsBelow n M,
      spectralFeatureMinor u s x * spectralFeatureMinor u s y
    ‖determinantKernel q x y - S N x y‖ ≤
      ((determinantKernel q x x - S N x x) + (determinantKernel q y y - S N y y))/2 := by
  dsimp only
  apply le_of_tendsto_of_tendsto
    ((tendsto_spectralFeatureMinor_partialSum u q x y hXY).sub_const _).norm
    ((((tendsto_spectralFeatureMinor_partialSum u q x x hX).sub_const _).add
      ((tendsto_spectralFeatureMinor_partialSum u q y y hY).sub_const _)).div_const _)
  filter_upwards [eventually_ge_atTop N] with M hNM
  exact norm_sum_mul_sub_le_of_subset _ _ (spectralSelectionsBelow_mono n hNM)

/-- Increasing-selection Cauchy–Binet truncations converge uniformly on
each compact set of interior configurations. Positivity of the
diagonal terms makes Dini's theorem applicable. -/
theorem tendstoUniformlyOn_spectralFeatureMinor_partialSum {n : ℕ}
    (u : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) (I : Set ℝ)
    (hU : ∀ k, ContinuousOn (u k) I)
    (hQCont : ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) (I ×ˢ I))
    (hQ : ∀ a ∈ I, ∀ b ∈ I, HasSum (fun k => u k a*u k b) (q a b))
    (C : Set ((Fin n → ℝ) × (Fin n → ℝ))) (hC : IsCompact C)
    (hCI : ∀ p ∈ C, (∀ i, p.1 i ∈ I) ∧ (∀ i, p.2 i ∈ I)) :
    TendstoUniformlyOn (fun N p => ∑ s ∈ spectralSelectionsBelow n N,
      spectralFeatureMinor u s p.1 * spectralFeatureMinor u s p.2)
      (fun p => determinantKernel q p.1 p.2) atTop C := by
  let K : Set (Fin n → ℝ) := Prod.fst '' C ∪ Prod.snd '' C
  let S (N : ℕ) (x y : Fin n → ℝ) :=
     ∑ s ∈ spectralSelectionsBelow n N,spectralFeatureMinor u s x*spectralFeatureMinor u s y
  have hK : IsCompact K := (hC.image continuous_fst).union (hC.image continuous_snd)
  have hKI (z : Fin n → ℝ) (hz : z ∈ K) (i : Fin n) : z i ∈ I := by
    rcases hz with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (hCI p hp).1 i
    · exact (hCI p hp).2 i
  have hMinor (s : powersetCard ℕ n) : ContinuousOn (spectralFeatureMinor u s) K := by
    apply continuous_id.matrix_det.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hU _).comp (continuous_apply j).continuousOn (fun z hz => hKI z hz j)
  have hSDiag (N : ℕ) : ContinuousOn (fun z => S N z z) K :=
    continuousOn_finsetSum _ (fun s _ => (hMinor s).mul (hMinor s))
  have hSMono (z : Fin n → ℝ) : Monotone (fun N => S N z z) :=
    fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (spectralSelectionsBelow_mono n h)
      (fun _ _ _ => mul_self_nonneg _)
  have hDCont : ContinuousOn (fun z => determinantKernel q z z) K := by
    apply continuous_id.matrix_det.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact hQCont.comp (((continuous_apply i).prodMk (continuous_apply j)).continuousOn)
      (fun z hz => ⟨hKI z hz i,hKI z hz j⟩)
  have hDini : TendstoUniformlyOn (fun N z => S N z z)
      (fun z => determinantKernel q z z) atTop K :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto hK hSDiag (fun z _ => hSMono z) hDCont
      (fun z hz => tendsto_spectralFeatureMinor_partialSum u q z z
        (fun i j => hQ _ (hKI z hz i) _ (hKI z hz j)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDini ε hε] with N hN
  intro p hp
  have hX : p.1 ∈ K := Or.inl ⟨p,hp,rfl⟩
  have hY : p.2 ∈ K := Or.inr ⟨p,hp,rfl⟩
  have hDX : determinantKernel q p.1 p.1 - S N p.1 p.1 < ε :=
    (le_abs_self _).trans_lt (by simpa only [dist_eq_norm,Real.norm_eq_abs] using hN _ hX)
  have hDY : determinantKernel q p.2 p.2 - S N p.2 p.2 < ε :=
    (le_abs_self _).trans_lt (by simpa only [dist_eq_norm,Real.norm_eq_abs] using hN _ hY)
  rw [dist_eq_norm]
  apply (norm_detKernel_sub_spectralFeaturePartial_le u q p.1 p.2
    (fun i j => hQ _ (hKI _ hX i) _ (hKI _ hX j))
    (fun i j => hQ _ (hKI _ hY i) _ (hKI _ hY j))
    (fun i j => hQ _ (hKI _ hX i) _ (hKI _ hY j)) N).trans_lt
  dsimp only at *
  linarith only [hDX,hDY]

/-- Compact-uniform convergence of the literal ordered expansion (39). -/
theorem tendstoUniformlyOn_determinantKernel_spectral {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ) (q : ℝ → ℝ → ℝ)
    (I : Set ℝ) (hφ : ∀ k, ContinuousOn (φ k) I)
    (hQCont : ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) (I ×ˢ I))
    (hQ : ∀ a ∈ I, ∀ b ∈ I, HasSum
      (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q a b))
    (C : Set ((Fin n → ℝ) × (Fin n → ℝ))) (hC : IsCompact C)
    (hCI : ∀ p ∈ C, (∀ i, p.1 i ∈ I) ∧ (∀ i, p.2 i ∈ I)) :
    TendstoUniformlyOn (fun N p => ∑ s ∈ spectralSelectionsBelow n N,
      spectralChamberExpansionTerm lam φ t s p.1 p.2)
      (fun p => determinantKernel q p.1 p.2) atTop C := by
  simp_rw [spectralChamberExpansionTerm_eq_featureMinor]
  apply tendstoUniformlyOn_spectralFeatureMinor_partialSum _ _ I
    (fun k => continuousOn_const.mul (hφ k)) hQCont _ C hC hCI
  intro a ha b hb
  apply (hQ a ha b hb).congr_fun
  intro k
  exact halfTime_weight_mul _ _ _ _

end InterlacingDiffusions
