module

public import InfiniteDyson.FiniteStieltjesIto
public import InfiniteDyson.FiniteItoProducts
public import MatrixBougerol.CharacteristicIncrementLaw
public import Mathlib.Tactic.Push

/-! Finite complex Stieltjes process and its drift decomposition, as in
Assiotis–Li, Lemma 8.22 and (8.68), (8.71)–(8.72). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

/-- Finite driver sum of the projected actual Itô integrals in (8.72). -/
def FiniteDysonSolution.finiteResolventItoComponent (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) (L : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) (t : Time) (ω : Ω) : ℝ :=
  ∑ i : I, hX.projectedResolventIto hB i.property L hz t ω

theorem FiniteDysonSolution.finiteResolventItoComponent_martingale (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) (L : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Martingale (hX.finiteResolventItoComponent hB L hz) F P :=
  martingale_finset_sum F (fun i : I => hX.projectedResolventIto hB i.property L hz)
    Finset.univ fun i _ => (hX.projected_resolvent_ito hB i.property L hz).1

/-- The real component's simultaneous path continuity and zero initial value. -/
theorem FiniteDysonSolution.finiteResolventItoComponent_ae (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) (L : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Continuous (fun t => hX.finiteResolventItoComponent hB L hz t ω) ∧
      hX.finiteResolventItoComponent hB L hz 0 ω = 0 := by
  have h (i : I) := (hX.projectedResolventIto_properties hB i.property L hz).2
  filter_upwards [ae_all_iff.2 fun i : I => (h i).1, ae_all_iff.2 fun i : I => (h i).2]
    with ω hc hzero
  exact ⟨continuous_finsetSum _ fun i _ => hc i, by simp [finiteResolventItoComponent, hzero]⟩

/-- The two continuous real Itô projections specify the finite complex noise in (8.72). -/
def FiniteDysonSolution.finiteStieltjesIto (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (t : Time) (ω : Ω) : ℂ :=
  ⟨hX.finiteResolventItoComponent hB Complex.reCLM hz t ω,
    hX.finiteResolventItoComponent hB Complex.imCLM hz t ω⟩

omit [IsProbabilityMeasure P] in
/-- Reassembling two real martingales as one complex martingale preserves the filtration. -/
theorem martingale_complex_of_real {U V : Time → Ω → ℝ}
    (hU : Martingale U F P) (hV : Martingale V F P) :
    Martingale (fun t ω => (⟨U t ω, V t ω⟩ : ℂ)) F P := by
  let L := ((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM
  have h := (MatrixBougerol.CharacteristicIncrementLaw.martingale_continuousLinearMap
    F U hU Complex.ofRealCLM).add
    (MatrixBougerol.CharacteristicIncrementLaw.martingale_continuousLinearMap F V hV L)
  have heq : (fun t ω => (⟨U t ω, V t ω⟩ : ℂ)) =
      (fun t ω => Complex.ofRealCLM (U t ω)) + (fun t ω => L (V t ω)) := by
    funext t ω
    apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
  rwa [heq]

theorem FiniteDysonSolution.finiteStieltjesIto_martingale (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Martingale (hX.finiteStieltjesIto hB hz) F P :=
  martingale_complex_of_real (hX.finiteResolventItoComponent_martingale hB Complex.reCLM hz)
    (hX.finiteResolventItoComponent_martingale hB Complex.imCLM hz)

omit m in
/-- Before interaction symmetrization, the complex Itô drift of one resolvent. -/
def finiteResolventParticleDrift (β : ℝ) (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) (z : ℂ) : ℂ :=
  -(resolvent (x i) z ^ 2) * (↑(β / 2 * finiteDrift I x i) : ℂ) + resolvent (x i) z ^ 3

theorem sum_finiteResolventParticleDrift (β : ℝ) (I : Finset ℤ) (x : ℤ → ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) (hx : Set.InjOn x (↑I : Set ℤ)) :
    ∑ i ∈ I, finiteResolventParticleDrift β I x i z =
      burgersDrift β (finiteStieltjes I x) z := by
  rw [← finiteStieltjes_burgersDrift I x β hz hx]
  simp only [finiteResolventParticleDrift, finiteDrift, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_sub,
    neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [neg_add_eq_sub]
  apply congrArg (fun v : ℂ => (∑ i ∈ I, resolvent (x i) z ^ 3) - v)
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [div_eq_mul_inv]
  ring

omit m in
/-- Along an ordered continuous finite Dyson row, every resolvent drift summand is continuous. -/
theorem continuous_finiteResolventParticleDrift (β : ℝ) (I : Finset ℤ)
    (q : Time → ℤ → ℝ) (hc : ∀ i ∈ I, Continuous (fun t => q t i))
    (ho : ∀ t i j, i ∈ I → j ∈ I → i < j → q t i < q t j)
    {i : ℤ} (hi : i ∈ I) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous (fun t => finiteResolventParticleDrift β I (q t) i z) := by
  have hq := (contDiff_resolvent_particle hz).continuous.comp (hc i hi)
  have hd := (continuous_finiteDrift I q hc ho hi).const_mul (β / 2)
  exact ((hq.pow 2).neg.mul (Complex.continuous_ofReal.comp hd)).add (hq.pow 3)

/-- Scalar Itô on real and imaginary parts combines to the individual complex
identity, before summing and symmetrizing in (8.70). -/
theorem FiniteDysonSolution.ae_single_resolvent_ito (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {i : ℤ} (hi : i ∈ I)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      resolvent (X i T ω) z - resolvent (X i 0 ω) z =
        (⟨hX.projectedResolventIto hB hi Complex.reCLM hz T ω,
          hX.projectedResolventIto hB hi Complex.imCLM hz T ω⟩ : ℂ) +
        ∫ r in (0 : ℝ)..(T : ℝ),
          finiteResolventParticleDrift β I (fun j => X j r.toNNReal ω) i z := by
  have eq_re := (hX.projected_resolvent_ito hB hi Complex.reCLM hz).2.2
  have eq_im := (hX.projected_resolvent_ito hB hi Complex.imCLM hz).2.2
  filter_upwards [eq_re, eq_im, hX.2] with ω hRe hIm hω
  intro T
  let q := fun (t : Time) j => X j t ω
  let R := fun r : ℝ => resolvent (q r.toNNReal i) z
  let a := fun r : ℝ => β / 2 * finiteDrift I (q r.toNNReal) i
  have hR : Continuous R :=
    ((contDiff_resolvent_particle hz).continuous.comp (hω.1 i hi)).comp continuous_real_toNNReal
  have ha : Continuous a :=
    ((continuous_finiteDrift I q hω.1 hω.2.1 hi).comp continuous_real_toNNReal).const_mul _
  have hD : Continuous (fun r => -(R r ^ 2) * (a r : ℂ)) :=
    (hR.pow 2).neg.mul (Complex.continuous_ofReal.comp ha)
  have hint (L : ℂ →L[ℝ] ℝ) :
      L (∫ r in (0 : ℝ)..(T : ℝ), finiteResolventParticleDrift β I (q r.toNNReal) i z) =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), projectedResolventNoise X i L z r.toNNReal ω * a r) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), L (2 * R r ^ 3) := by
    have hproduct (r : ℝ) :
        L (-(R r ^ 2) * (a r : ℂ)) =
          projectedResolventNoise X i L z r.toNNReal ω * a r := by
      rw [mul_comm, ← Complex.real_smul, L.map_smul, smul_eq_mul, mul_comm]
      rfl
    have hsecond (r : ℝ) : L (2 * R r ^ 3) = 2 * L (R r ^ 3) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← Complex.real_smul, L.map_smul,
        smul_eq_mul]
    change L (∫ r in (0 : ℝ)..(T : ℝ), -(R r ^ 2) * (a r : ℂ) + R r ^ 3) = _
    rw [intervalIntegral.integral_add (f := fun r => -(R r ^ 2) * (a r : ℂ))
      (g := fun r => R r ^ 3) (hD.intervalIntegrable _ _) ((hR.pow 3).intervalIntegrable _ _),
      L.map_add, ← L.intervalIntegral_comp_comm (hD.intervalIntegrable _ _),
      ← L.intervalIntegral_comp_comm (f := fun r => R r ^ 3) ((hR.pow 3).intervalIntegrable _ _)]
    simp only [hproduct, hsecond, ← intervalIntegral.integral_of_le T.coe_nonneg]
    rw [intervalIntegral.integral_const_mul]
    ring
  apply Complex.ext
  · have hre := hint Complex.reCLM
    simp only [Complex.reCLM_apply] at hre
    simp only [Complex.sub_re, Complex.add_re]
    rw [hre, ← add_assoc]
    exact hRe T
  · have him := hint Complex.imCLM
    simp only [Complex.imCLM_apply] at him
    simp only [Complex.sub_im, Complex.add_im]
    rw [him, ← add_assoc]
    exact hIm T

/-- The finite stochastic Burgers equation (8.68). This is a common-time
identity at each fixed spectral parameter in the upper half-plane. -/
theorem FiniteDysonSolution.ae_finite_stieltjes_ito (hB : BrownianFamily P F B)
    (hX : FiniteDysonSolution P F B β I x X) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Continuous (fun t => hX.finiteStieltjesIto hB hz t ω) ∧
      hX.finiteStieltjesIto hB hz 0 ω = 0 ∧ ∀ T : Time,
      IntervalIntegrable (fun r : ℝ =>
        burgersDrift β (finiteStieltjes I (fun i => X i r.toNNReal ω)) z) volume 0 (T : ℝ) ∧
      finiteStieltjes I (fun i => X i T ω) z =
        finiteStieltjes I (fun i => X i 0 ω) z + hX.finiteStieltjesIto hB hz T ω +
          ∫ r in (0 : ℝ)..(T : ℝ),
            burgersDrift β (finiteStieltjes I (fun i => X i r.toNNReal ω)) z := by
  have hs (i : I) := hX.ae_single_resolvent_ito hB i.property hz
  filter_upwards [ae_all_iff.2 hs, hX.2, hX.finiteResolventItoComponent_ae hB Complex.reCLM hz,
    hX.finiteResolventItoComponent_ae hB Complex.imCLM hz] with ω hsω hω hRe hIm
  have hU : Continuous (fun t => hX.finiteStieltjesIto hB hz t ω) := by
    have hc := (Complex.continuous_ofReal.comp hRe.1).add
      ((Complex.continuous_ofReal.comp hIm.1).const_mul Complex.I)
    convert hc using 1
    funext t
    apply Complex.ext <;> simp [finiteStieltjesIto, Complex.mul_re, Complex.mul_im]
  have hU0 : hX.finiteStieltjesIto hB hz 0 ω = 0 := Complex.ext hRe.2 hIm.2
  refine ⟨hU, hU0, fun T => ?_⟩
  let q := fun (t : Time) i => X i t ω
  let D := fun (i : ℤ) (r : ℝ) => finiteResolventParticleDrift β I (q r.toNNReal) i z
  have hD (i : ℤ) (hi : i ∈ I) : Continuous (D i) :=
    (continuous_finiteResolventParticleDrift β I q hω.1 hω.2.1 hi hz).comp continuous_real_toNNReal
  have hBurgers (r : ℝ) : ∑ i ∈ I, D i r = burgersDrift β (finiteStieltjes I (q r.toNNReal)) z := by
    apply sum_finiteResolventParticleDrift β I _ hz
    intro i hi j hj he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hij
    · exact (ne_of_lt (hω.2.1 _ i j hi hj hij)) he
    · exact (ne_of_gt (hω.2.1 _ j i hj hi hij)) he
  have heq : (fun r : ℝ => burgersDrift β (finiteStieltjes I (q r.toNNReal)) z) =
      fun r => ∑ i ∈ I, D i r := funext fun r => (hBurgers r).symm
  change IntervalIntegrable (fun r : ℝ => burgersDrift β (finiteStieltjes I (q r.toNNReal)) z)
    volume 0 (T : ℝ) ∧
      finiteStieltjes I (q T) z = finiteStieltjes I (q 0) z + hX.finiteStieltjesIto hB hz T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), burgersDrift β (finiteStieltjes I (q r.toNNReal)) z
  rw [heq]
  refine ⟨(continuous_finsetSum I hD).intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hD i hi).intervalIntegrable _ _)]
  have hsum := congrArg (fun g : I → ℂ => ∑ i, g i)
    (funext fun i : I => hsω i T)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hNoise :
      (∑ i : I, (⟨hX.projectedResolventIto hB i.property Complex.reCLM hz T ω,
        hX.projectedResolventIto hB i.property Complex.imCLM hz T ω⟩ : ℂ)) =
        hX.finiteStieltjesIto hB hz T ω := by
    apply Complex.ext <;> simp [finiteStieltjesIto, finiteResolventItoComponent]
  rw [hNoise] at hsum
  unfold finiteStieltjes
  rw [← Finset.sum_attach I (fun i => resolvent (q T i) z),
    ← Finset.sum_attach I (fun i => resolvent (q 0 i) z),
    ← Finset.sum_attach I (fun i => ∫ r in (0 : ℝ)..(T : ℝ), D i r), Finset.attach_eq_univ]
  exact (sub_eq_iff_eq_add.mp hsum).trans (by abel)

end
end InfiniteDyson
