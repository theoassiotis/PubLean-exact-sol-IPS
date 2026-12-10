module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDisplacementTails
public import InterlacingDiffusions.Analysis.EdgeDeterminantReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
import Mathlib.Tactic

/-! Positive terminal primitives: actual density conversion and weighted
small-time estimates from actual lifetime moments and displacement tails. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

lemma edge_abs_sub_pow_bound (d : ℕ) {M y : ℝ} (hM : 0≤M) (hy : |y|≤M) (z : ℝ) :
    |y-z|^d≤(M+1)^d*edgeEvenMomentTest d z := by
  have hz := abs_nonneg z
  have hsub : |y-z|≤M+|z| := by linarith [abs_sub y z]
  have htest : 1≤edgeEvenMomentTest d z := by
    unfold edgeEvenMomentTest
    linarith [(even_two_mul (d+1)).pow_nonneg z]
  by_cases h : |z|≤1
  · exact (pow_le_pow_left₀ (abs_nonneg _) (hsub.trans (by linarith)) d).trans
      (le_mul_of_one_le_right (by positivity) htest)
  · have h1 : 1≤|z| := (lt_of_not_ge h).le
    have hs : |y-z|≤(M+1)*|z| := hsub.trans (by nlinarith)
    calc
      _ ≤ ((M+1)*|z|)^d := pow_le_pow_left₀ (abs_nonneg _) hs d
      _ = (M+1)^d*|z|^d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_pow_le_edgeEvenMomentTest d d (by omega) z) (by positivity)

/-- Weighted Young bounds a tail integral without a square root. -/
lemma edge_weighted_tail_integral_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : Set ℝ} (_hs : MeasurableSet s) (w : ℝ → ℝ)
    (hw : Integrable w μ) (hw2 : Integrable (fun z => w z^2) μ)
    (r : ℝ) (hr : 0<r) :
    (∫z in s,w z ∂μ) ≤ r*(∫z,w z^2 ∂μ)+r⁻¹*μ.real s := by
  have hp (z : ℝ) : w z≤r*w z^2+r⁻¹ := by
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add,mul_inv_cancel₀ hr.ne']
    nlinarith only [sq_nonneg (r*w z-(1/2:ℝ))]
  have hi := (hw2.const_mul r).add (integrable_const r⁻¹)
  calc
    _ ≤ ∫z in s,r*w z^2+r⁻¹ ∂μ := integral_mono (hw.restrict) hi.restrict hp
    _ = r*(∫z in s,w z^2 ∂μ)+r⁻¹*μ.real s := by
      rw [integral_add (hw2.const_mul r).restrict (integrable_const r⁻¹),integral_const_mul,integral_const]
      simp only [smul_eq_mul,Measure.real,Measure.restrict_apply_univ,mul_comm]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (s := s) hw2 (Eventually.of_forall fun z => sq_nonneg _)) hr.le
      linarith only [hh]

/-- Exact conversion of the literal positive primitive to the actual kernel
measure. A full density identity and its actual nonnegativity are explicit. -/
theorem edgeLowerScalarEntry_eq_kernel_integral {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) {t x : ℝ} {μ : Measure ℝ}
    (hp : Measurable (p t x)) (hpn : ∀z,0≤p t x z)
    (hμ : μ=volume.withDensity (fun z => ENNReal.ofReal (p t x z)))
    (d : ℕ) (y : ℝ) :
    edgeLowerScalarEntry I p ((d:ℤ)+1) t x y =
      ∫z in I∩Iic y,(y-z)^d/(d.factorial:ℝ) ∂μ := by
  have hm : (0:ℤ)<(d:ℤ)+1 := by omega
  have hd : (((d:ℤ)+1)-1).toNat=d := by omega
  rw [edgeLowerScalarEntry,ite_eq_left hm,hd,hμ,restrict_withDensity (hI.inter measurableSet_Iic)]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.restrict.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hpn z),smul_eq_mul,mul_comm]

theorem edgeLowerScalarEntry_abs_le_kernel_moment {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) {t x : ℝ} {μ : Measure ℝ}
    (hp : Measurable (p t x)) (hpn : ∀z,0≤p t x z)
    (hμ : μ=volume.withDensity (fun z => ENNReal.ofReal (p t x z)))
    (d : ℕ) (y : ℝ) (hw : Integrable (fun z => |y-z|^d) μ) :
    |edgeLowerScalarEntry I p ((d:ℤ)+1) t x y| ≤ ∫z in I∩Iic y,|y-z|^d ∂μ := by
  rw [edgeLowerScalarEntry_eq_kernel_integral hI p hp hpn hμ d y]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hw.restrict
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg d.factorial)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr d.factorial_ne_zero)

theorem edgeUpperScalarEntry_eq_kernel_integral {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) {t x : ℝ} {μ : Measure ℝ}
    (hp : Measurable (p t x)) (hpn : ∀z,0≤p t x z)
    (hμ : μ=volume.withDensity (fun z => ENNReal.ofReal (p t x z)))
    (d : ℕ) (y : ℝ) :
    edgeUpperScalarEntry I p ((d:ℤ)+1) t x y =
      -(∫z in I∩Ici y,(y-z)^d/(d.factorial:ℝ) ∂μ) := by
  have hm : (0:ℤ)<(d:ℤ)+1 := by omega
  have hd : (((d:ℤ)+1)-1).toNat=d := by omega
  rw [edgeUpperScalarEntry,ite_eq_left hm,hd,hμ,restrict_withDensity (hI.inter measurableSet_Ici)]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.restrict.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hpn z),smul_eq_mul,mul_comm]

theorem edgeUpperScalarEntry_abs_le_kernel_moment {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) {t x : ℝ} {μ : Measure ℝ}
    (hp : Measurable (p t x)) (hpn : ∀z,0≤p t x z)
    (hμ : μ=volume.withDensity (fun z => ENNReal.ofReal (p t x z)))
    (d : ℕ) (y : ℝ) (hw : Integrable (fun z => |y-z|^d) μ) :
    |edgeUpperScalarEntry I p ((d:ℤ)+1) t x y| ≤ ∫z in I∩Ici y,|y-z|^d ∂μ := by
  rw [edgeUpperScalarEntry_eq_kernel_integral hI p hp hpn hμ d y]
  rw [abs_neg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hw.restrict
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg d.factorial)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr d.factorial_ne_zero)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  {A B₀ : ℝ} (hA : 0≤A) (hB₀ : 0≤B₀)
  (ha : ∀z∈I,a z≤A*(1+z^2)) (hb : ∀z∈I,|b z|≤B₀*(1+|z|))

include hA hB₀ ha hb

/-- Actual uniformly bounded shifted moments on a bounded chart. -/
theorem LifetimeScalarKernelFamily.kernel_sub_abs_pow_uniform_bound
    (d : ℕ) (M : ℝ) (hM : 0≤M) (x : I) (hx : |x.val|≤M)
    (y : ℝ) (hy : |y|≤M) (t : ℝ≥0) (ht : t≤1) :
    Integrable (fun z => |y-z|^d) (F.kernel R (x,t)) ∧
    (∫z,|y-z|^d ∂F.kernel R (x,t)) ≤
      (M+1)^d * ((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d)) := by
  have hdom (z : ℝ) := edge_abs_sub_pow_bound d hM hy z
  have hfi := (F.integrable_kernel_evenMoment R hA hB₀ ha hb d x t).const_mul ((M+1)^d)
  have hwi : Integrable (fun z => |y-z|^d) (F.kernel R (x,t)) := by
    apply hfi.mono' (by fun_prop : Continuous (fun z : ℝ => |y-z|^d)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hdom z
  refine ⟨hwi,?_⟩
  have htest : edgeEvenMomentTest d x.val ≤ 1+M^(2*(d+1)) := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hx (2*(d+1))
    rw [← abs_pow,abs_of_nonneg ((even_two_mul (d+1)).pow_nonneg x.val)] at hp
    dsimp only [edgeEvenMomentTest]
    linarith only [hp]
  have he : Real.exp (edgeEvenMomentCoeff A B₀ d*t)≤Real.exp (edgeEvenMomentCoeff A B₀ d) := by
    apply Real.exp_le_exp.mpr
    have ht' : (t:ℝ)≤1 := by exact_mod_cast ht
    nlinarith [edgeEvenMomentCoeff_nonneg hA hB₀ d]
  calc
    _ ≤ ∫z,(M+1)^d*edgeEvenMomentTest d z ∂F.kernel R (x,t) := integral_mono hwi hfi hdom
    _ = (M+1)^d*(∫z,edgeEvenMomentTest d z ∂F.kernel R (x,t)) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((F.kernel_evenMoment_bound R hA hB₀ ha hb d x t).trans
        (mul_le_mul htest he (Real.exp_pos _).le (by positivity))) (by positivity)

/-- Uniform boundedness of every positive primitive on a bounded chart,
using a supplied actual density identity at the observation time. -/
theorem LifetimeScalarKernelFamily.edgeLower_positive_uniform_bound
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (M : ℝ) (hM : 0≤M)
    (x : I) (hx : |x.val|≤M) (y : ℝ) (hy : |y|≤M)
    (t : ℝ≥0) (ht : t≤1)
    (hp : Measurable (p t x.val)) (hpn : ∀z,0≤p t x.val z)
    (hdensity : F.kernel R (x,t)=volume.withDensity (fun z => ENNReal.ofReal (p t x.val z))) :
    |edgeLowerScalarEntry I p ((d:ℤ)+1) t x.val y| ≤
      (M+1)^d*((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d)) := by
  obtain ⟨hi,hbnd⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb d M hM x hx y hy t ht
  exact (edgeLowerScalarEntry_abs_le_kernel_moment R.isOpen.measurableSet p hp hpn hdensity d y hi).trans
    ((setIntegral_le_integral hi (Eventually.of_forall fun z => by positivity)).trans hbnd)

/-- Every positive lower primitive has every polynomial small-time order
strictly below the starting point. Constants are uniform on the compact chart;
the density is required to represent the actual lifetime kernel. -/
theorem LifetimeScalarKernelFamily.edgeLower_positive_offDiagonal_le_pow
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ)
    {l u δ M : ℝ} (hlu : l≤u) (hchart : Icc l u⊆I) (hδ : 0<δ)
    (hM : 0≤M) (hchartM : ∀z∈Icc l u,|z|≤M) :
    ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (x : I),x.val∈Icc l u → ∀ (y : ℝ),|y|≤M → y≤x.val-δ →
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 →
      Measurable (p t x.val) → (∀z,0≤p t x.val z) →
      F.kernel R (x,t)=volume.withDensity (fun z => ENNReal.ofReal (p t x.val z)) →
      |edgeLowerScalarEntry I p ((d:ℤ)+1) t x.val y|≤C N*(t:ℝ)^N := by
  obtain ⟨C,hC,hTail⟩ := F.kernel_displacement_tail_le_pow R hlu hchart hδ
  let W := (M+1)^(2*d)*((1+M^(2*(2*d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ (2*d)))
  have hW : 0≤W := by dsimp [W]; positivity
  refine ⟨fun N => W+C (2*N),fun N => add_nonneg hW (hC _),?_⟩
  intro x hx y hy hsep N t ht ht1 hp hpn hdensity
  let μ := F.kernel R (x,t)
  let s := I∩Iic y
  let w := fun z : ℝ => |y-z|^d
  let : IsFiniteKernel (F.kernel R) := F.kernel_finite R
  obtain ⟨hwi,_⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb d M hM x (hchartM _ hx) y hy t ht1
  obtain ⟨hwi2,hw2b⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb (2*d) M hM x (hchartM _ hx) y hy t ht1
  have hw2 : Integrable (fun z => w z^2) μ := by
    simpa only [w,← pow_mul,Nat.mul_comm d 2,μ] using hwi2
  have hw2bound : (∫z,w z^2 ∂μ)≤W := by
    simpa only [w,← pow_mul,Nat.mul_comm d 2,μ,W] using hw2b
  have hs : MeasurableSet s := R.isOpen.measurableSet.inter measurableSet_Iic
  have hsub : s⊆{z | δ≤|z-x.val|} := by
    intro z hz
    have hz' : z≤y := hz.2
    have hzx : z≤x.val := by linarith
    rw [mem_ofPred_eq,abs_of_nonpos (sub_nonpos.mpr hzx)]
    linarith
  have hmass : μ.real s≤C (2*N)*(t:ℝ)^(2*N) :=
    (measureReal_mono hsub).trans (hTail x hx (2*N) t)
  have hr : 0<(t:ℝ)^N := pow_pos (NNReal.coe_pos.mpr ht) _
  calc
    _ ≤ ∫z in s,w z ∂μ := edgeLowerScalarEntry_abs_le_kernel_moment R.isOpen.measurableSet p hp hpn hdensity d y hwi
    _ ≤ (t:ℝ)^N*(∫z,w z^2 ∂μ)+((t:ℝ)^N)⁻¹*μ.real s :=
      edge_weighted_tail_integral_bound hs w hwi hw2 _ hr
    _ ≤ (t:ℝ)^N*W+((t:ℝ)^N)⁻¹*(C (2*N)*(t:ℝ)^(2*N)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hw2bound hr.le)
        (mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hr.le))
    _ = (W+C (2*N))*(t:ℝ)^N := by
      rw [show 2*N=N*2 by omega,pow_mul]
      field_simp

/-- The canonical actual density supplies every density premise above. -/
theorem LifetimeScalarKernelFamily.actualDensity_edgeLower_positive_offDiagonal_le_pow
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c∈I) {k : ℝ} (hk : 0<k) (d : ℕ)
    {l u δ M : ℝ} (hlu : l≤u) (hchart : Icc l u⊆I) (hδ : 0<δ)
    (hM : 0≤M) (hchartM : ∀z∈Icc l u,|z|≤M) :
    ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (x : I),x.val∈Icc l u → ∀ (y : ℝ),|y|≤M → y≤x.val-δ →
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 →
      |edgeLowerScalarEntry I
        (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal)
        ((d:ℤ)+1) t x.val y|≤C N*(t:ℝ)^N := by
  obtain ⟨C,hC,hbound⟩ := F.edgeLower_positive_offDiagonal_le_pow R hA hB₀ ha hb
    (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal) d hlu hchart hδ hM hchartM
  refine ⟨C,hC,?_⟩
  intro x hx y hy hsep N t ht ht1
  have H := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  apply hbound x hx y hy hsep N t ht ht1
  · have hm : Measurable (fun z : ℝ => ((x,(⟨t,ht⟩ : {t : ℝ≥0 // 0<t})),z)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Real.toNNReal_coe] using
      (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp hm
  · simpa only [Real.toNNReal_coe] using H.2.1 x
  · simpa only [Real.toNNReal_coe] using (H.1 x).2

theorem LifetimeScalarKernelFamily.edgeUpper_positive_uniform_bound
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (M : ℝ) (hM : 0≤M)
    (x : I) (hx : |x.val|≤M) (y : ℝ) (hy : |y|≤M)
    (t : ℝ≥0) (ht : t≤1)
    (hp : Measurable (p t x.val)) (hpn : ∀z,0≤p t x.val z)
    (hdensity : F.kernel R (x,t)=volume.withDensity (fun z => ENNReal.ofReal (p t x.val z))) :
    |edgeUpperScalarEntry I p ((d:ℤ)+1) t x.val y| ≤
      (M+1)^d*((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d)) := by
  obtain ⟨hi,hbnd⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb d M hM x hx y hy t ht
  exact (edgeUpperScalarEntry_abs_le_kernel_moment R.isOpen.measurableSet p hp hpn hdensity d y hi).trans
    ((setIntegral_le_integral hi (Eventually.of_forall fun z => by positivity)).trans hbnd)

theorem LifetimeScalarKernelFamily.edgeUpper_positive_offDiagonal_le_pow
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ)
    {l u δ M : ℝ} (hlu : l≤u) (hchart : Icc l u⊆I) (hδ : 0<δ)
    (hM : 0≤M) (hchartM : ∀z∈Icc l u,|z|≤M) :
    ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (x : I),x.val∈Icc l u → ∀ (y : ℝ),|y|≤M → x.val+δ≤y →
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 →
      Measurable (p t x.val) → (∀z,0≤p t x.val z) →
      F.kernel R (x,t)=volume.withDensity (fun z => ENNReal.ofReal (p t x.val z)) →
      |edgeUpperScalarEntry I p ((d:ℤ)+1) t x.val y|≤C N*(t:ℝ)^N := by
  obtain ⟨C,hC,hTail⟩ := F.kernel_displacement_tail_le_pow R hlu hchart hδ
  let W := (M+1)^(2*d)*((1+M^(2*(2*d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ (2*d)))
  have hW : 0≤W := by dsimp [W]; positivity
  refine ⟨fun N => W+C (2*N),fun N => add_nonneg hW (hC _),?_⟩
  intro x hx y hy hsep N t ht ht1 hp hpn hdensity
  let μ := F.kernel R (x,t)
  let s := I∩Ici y
  let w := fun z : ℝ => |y-z|^d
  let : IsFiniteKernel (F.kernel R) := F.kernel_finite R
  obtain ⟨hwi,_⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb d M hM x (hchartM _ hx) y hy t ht1
  obtain ⟨hwi2,hw2b⟩ := F.kernel_sub_abs_pow_uniform_bound R hA hB₀ ha hb (2*d) M hM x (hchartM _ hx) y hy t ht1
  have hw2 : Integrable (fun z => w z^2) μ := by
    simpa only [w,← pow_mul,Nat.mul_comm d 2,μ] using hwi2
  have hw2bound : (∫z,w z^2 ∂μ)≤W := by
    simpa only [w,← pow_mul,Nat.mul_comm d 2,μ,W] using hw2b
  have hs : MeasurableSet s := R.isOpen.measurableSet.inter measurableSet_Ici
  have hsub : s⊆{z | δ≤|z-x.val|} := by
    intro z hz
    have hz' : y≤z := hz.2
    have hzx : x.val≤z := by linarith
    rw [mem_ofPred_eq,abs_of_nonneg (sub_nonneg.mpr hzx)]
    linarith
  have hmass : μ.real s≤C (2*N)*(t:ℝ)^(2*N) :=
    (measureReal_mono hsub).trans (hTail x hx (2*N) t)
  have hr : 0<(t:ℝ)^N := pow_pos (NNReal.coe_pos.mpr ht) _
  calc
    _ ≤ ∫z in s,w z ∂μ := edgeUpperScalarEntry_abs_le_kernel_moment R.isOpen.measurableSet p hp hpn hdensity d y hwi
    _ ≤ (t:ℝ)^N*(∫z,w z^2 ∂μ)+((t:ℝ)^N)⁻¹*μ.real s :=
      edge_weighted_tail_integral_bound hs w hwi hw2 _ hr
    _ ≤ (t:ℝ)^N*W+((t:ℝ)^N)⁻¹*(C (2*N)*(t:ℝ)^(2*N)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hw2bound hr.le)
        (mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hr.le))
    _ = (W+C (2*N))*(t:ℝ)^N := by
      rw [show 2*N=N*2 by omega,pow_mul]
      field_simp

theorem LifetimeScalarKernelFamily.actualDensity_edgeUpper_positive_offDiagonal_le_pow
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c∈I) {k : ℝ} (hk : 0<k) (d : ℕ)
    {l u δ M : ℝ} (hlu : l≤u) (hchart : Icc l u⊆I) (hδ : 0<δ)
    (hM : 0≤M) (hchartM : ∀z∈Icc l u,|z|≤M) :
    ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (x : I),x.val∈Icc l u → ∀ (y : ℝ),|y|≤M → x.val+δ≤y →
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 →
      |edgeUpperScalarEntry I
        (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal)
        ((d:ℤ)+1) t x.val y|≤C N*(t:ℝ)^N := by
  obtain ⟨C,hC,hbound⟩ := F.edgeUpper_positive_offDiagonal_le_pow R hA hB₀ ha hb
    (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal) d hlu hchart hδ hM hchartM
  refine ⟨C,hC,?_⟩
  intro x hx y hy hsep N t ht ht1
  have H := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  apply hbound x hx y hy hsep N t ht ht1
  · have hm : Measurable (fun z : ℝ => ((x,(⟨t,ht⟩ : {t : ℝ≥0 // 0<t})),z)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Real.toNNReal_coe] using
      (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp hm
  · simpa only [Real.toNNReal_coe] using H.2.1 x
  · simpa only [Real.toNNReal_coe] using (H.1 x).2

/-- Uniform boundedness for the canonical actual density, with no separation. -/
theorem LifetimeScalarKernelFamily.actualDensity_edgeLower_positive_uniform_bound
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c∈I) {k : ℝ} (hk : 0<k) (d : ℕ) (M : ℝ) (hM : 0≤M)
    (x : I) (hx : |x.val|≤M) (y : ℝ) (hy : |y|≤M)
    (t : ℝ≥0) (ht : 0<t) (ht1 : t≤1) :
    |edgeLowerScalarEntry I
      (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal)
      ((d:ℤ)+1) t x.val y| ≤
      (M+1)^d*((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d)) := by
  have H := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  apply F.edgeLower_positive_uniform_bound R hA hB₀ ha hb
    (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal) d M hM x hx y hy t ht1
  · have hm : Measurable (fun z : ℝ => ((x,(⟨t,ht⟩ : {t : ℝ≥0 // 0<t})),z)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Real.toNNReal_coe] using
      (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp hm
  · simpa only [Real.toNNReal_coe] using H.2.1 x
  · simpa only [Real.toNNReal_coe] using (H.1 x).2

/-- Uniform boundedness for the canonical actual density, with no separation. -/
theorem LifetimeScalarKernelFamily.actualDensity_edgeUpper_positive_uniform_bound
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c∈I) {k : ℝ} (hk : 0<k) (d : ℕ) (M : ℝ) (hM : 0≤M)
    (x : I) (hx : |x.val|≤M) (y : ℝ) (hy : |y|≤M)
    (t : ℝ≥0) (ht : 0<t) (ht1 : t≤1) :
    |edgeUpperScalarEntry I
      (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal)
      ((d:ℤ)+1) t x.val y| ≤
      (M+1)^d*((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d)) := by
  have H := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  apply F.edgeUpper_positive_uniform_bound R hA hB₀ ha hb
    (fun r => actualLifetimeRegularDensity F R hNull hc hk r.toNNReal) d M hM x hx y hy t ht1
  · have hm : Measurable (fun z : ℝ => ((x,(⟨t,ht⟩ : {t : ℝ≥0 // 0<t})),z)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Real.toNNReal_coe] using
      (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp hm
  · simpa only [Real.toNNReal_coe] using H.2.1 x
  · simpa only [Real.toNNReal_coe] using (H.1 x).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
