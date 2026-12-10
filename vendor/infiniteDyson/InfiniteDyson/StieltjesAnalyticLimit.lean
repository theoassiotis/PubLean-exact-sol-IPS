module

public import InfiniteDyson.FiniteStieltjesAlgebra
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! The Cauchy derivative and drift-limit steps of Proposition 8.24 in
Assiotis–Li, arXiv:2609.26386v1. These are pathwise conclusions from joint
locally uniform convergence in time and spectral parameter. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace InfiniteDyson

noncomputable section

theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The spectral derivative, with the time or other parameter held fixed. -/
def spectralDerivative {Q : Type*} (f : Q → ℂ → ℂ) (q : Q) : ℂ → ℂ :=
  deriv (f q)

/-- Cauchy's formula transfers locally uniform convergence to one spectral
derivative, uniformly also in a compact set of the auxiliary parameter. -/
theorem tendstoLocallyUniformlyOn_spectralDerivative
    {ι Q : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q] {l : Filter ι} [l.NeBot]
    {U : Set ℂ} (hU : IsOpen U)
    {F : ι → Q → ℂ → ℂ} {f : Q → ℂ → ℂ}
    (hF : ∀ᶠ n in l, ∀ q, DifferentiableOn ℂ (F n q) U)
    (hconv : TendstoLocallyUniformlyOn (fun n (p : Q × ℂ) => F n p.1 p.2)
      (fun p => f p.1 p.2) l (univ ×ˢ U)) :
    TendstoLocallyUniformlyOn
      (fun n (p : Q × ℂ) => spectralDerivative (F n) p.1 p.2)
      (fun p => spectralDerivative f p.1 p.2) l (univ ×ˢ U) := by
  have hopen : IsOpen ((univ : Set Q) ×ˢ U) := isOpen_univ.prod hU
  have hf (q : Q) : DifferentiableOn ℂ (f q) U := by
    have hMap : MapsTo (fun z : ℂ => (q, z)) U ((univ : Set Q) ×ˢ U) :=
      fun _ hz => ⟨mem_univ _, hz⟩
    have hc := hconv.comp (fun z : ℂ => (q, z)) hMap
      (continuous_const.prodMk continuous_id).continuousOn
    exact hc.differentiableOn (hF.mono fun n hn => hn q) hU
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hK hKc
  let Qt := Prod.fst '' K
  let Z := Prod.snd '' K
  have hQ : IsCompact Qt := hKc.image continuous_fst
  have hZ : IsCompact Z := hKc.image continuous_snd
  have hZU : Z ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hK hp).2
  obtain ⟨δ, hδ, hδU⟩ := hZ.exists_cthickening_subset_open hU hZU
  let H := Qt ×ˢ Metric.cthickening δ Z
  have hH : IsCompact H := hQ.prod hZ.cthickening
  have hHU : H ⊆ (univ : Set Q) ×ˢ U := fun _ hp => ⟨mem_univ _, hδU hp.2⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).1 hconv H hHU hH
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε * δ) (mul_pos hε hδ), hF]
    with n hnear hn p hp
  have hpQ : p.1 ∈ Qt := mem_image_of_mem _ hp
  have hpZ : p.2 ∈ Z := mem_image_of_mem _ hp
  have hδp : Metric.closedBall p.2 δ ⊆ U :=
    (Metric.closedBall_subset_cthickening hpZ δ).trans hδU
  have hsp : Metric.sphere p.2 δ ⊆ U := Metric.sphere_subset_closedBall.trans hδp
  have hsub (w : ℂ) (hw : w ∈ Metric.sphere p.2 δ) :
      ‖f p.1 w - F n p.1 w‖ < ε * δ := by
    have hwH : (p.1, w) ∈ H :=
      ⟨hpQ, Metric.closedBall_subset_cthickening hpZ δ (Metric.sphere_subset_closedBall hw)⟩
    simpa only [dist_eq_norm] using hnear (p.1, w) hwH
  have hd := Complex.norm_cderiv_sub_lt hδ hsub
    ((hf p.1).continuousOn.mono hsp) ((hn p.1).continuousOn.mono hsp)
  rw [Complex.cderiv_eq_deriv hU (hf p.1) hδ hδp,
    Complex.cderiv_eq_deriv hU (hn p.1) hδ hδp, mul_div_cancel_right₀ _ hδ.ne'] at hd
  simpa only [spectralDerivative, dist_eq_norm] using hd

/-- Iterating the Cauchy estimate gives every fixed spatial derivative in
the joint locally uniform convergence used in Proposition 8.24. -/
theorem tendstoLocallyUniformlyOn_iterated_spectralDerivative
    {ι Q : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q] {l : Filter ι} [l.NeBot]
    {U : Set ℂ} (hU : IsOpen U)
    {F : ι → Q → ℂ → ℂ} {f : Q → ℂ → ℂ}
    (hF : ∀ᶠ n in l, ∀ q, DifferentiableOn ℂ (F n q) U)
    (hconv : TendstoLocallyUniformlyOn (fun n (p : Q × ℂ) => F n p.1 p.2)
      (fun p => f p.1 p.2) l (univ ×ˢ U)) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n (p : Q × ℂ) => (spectralDerivative^[k]) (F n) p.1 p.2)
      (fun p => (spectralDerivative^[k]) f p.1 p.2) l (univ ×ˢ U) := by
  have hF' (j : ℕ) : ∀ᶠ n in l, ∀ q, DifferentiableOn ℂ ((spectralDerivative^[j]) (F n) q) U := by
    induction j with
    | zero => simpa using hF
    | succ j ih =>
      filter_upwards [ih] with n hn q
      simpa only [Function.iterate_succ_apply', spectralDerivative] using (hn q).deriv hU
  induction k with
  | zero => simpa using hconv
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using
      tendstoLocallyUniformlyOn_spectralDerivative hU (hF' k) ih

/-- The finite transform is holomorphic in the spectral variable at every time. -/
theorem differentiableOn_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) :
    DifferentiableOn ℂ (finiteStieltjes I x) upperHalfPlane :=
  fun _ hz => (hasDerivAt_finiteStieltjes I x
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz)).differentiableAt.differentiableWithinAt

/-- The exact derivatives of the finite Stieltjes transform, used for
joint continuity and holomorphy in (8.72) and Proposition 8.24. -/
theorem iterated_spectralDerivative_finiteStieltjes {Q : Type*} (I : Finset ℤ)
    (x : Q → ℤ → ℝ) (q : Q) (k : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (spectralDerivative^[k]) (fun s => finiteStieltjes I (x s)) q z =
      (k.factorial : ℂ) * ∑ i ∈ I, resolvent (x q i) z ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp [finiteStieltjes]
  | succ k ih =>
    rw [Function.iterate_succ_apply', spectralDerivative]
    have hlocal : (spectralDerivative^[k]) (fun s => finiteStieltjes I (x s)) q =ᶠ[𝓝 z]
        fun w => (k.factorial : ℂ) * ∑ i ∈ I, resolvent (x q i) w ^ (k + 1) := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw using ih hw
    rw [hlocal.deriv_eq]
    have H := HasDerivAt.const_mul (k.factorial : ℂ)
      (HasDerivAt.fun_sum (u := I) fun i _ =>
        (hasDerivAt_resolvent (x q i) (real_sub_ne_zero_of_mem_upperHalfPlane (x q i) hz)).pow (k + 1))
    have hD := H.deriv
    simp only [Pi.pow_apply] at hD
    rw [hD, Nat.factorial_succ, Nat.cast_mul]
    simp only [Nat.add_sub_cancel]
    rw [mul_comm (↑(k + 1) : ℂ) (k.factorial : ℂ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [pow_succ]
    ring

theorem continuousOn_iterated_spectralDerivative_finiteStieltjes {Q : Type*} [TopologicalSpace Q]
    (I : Finset ℤ) (x : Q → ℤ → ℝ) (hx : ∀ i ∈ I, Continuous (fun q => x q i)) (k : ℕ) :
    ContinuousOn (fun p : Q × ℂ =>
      (spectralDerivative^[k]) (fun s => finiteStieltjes I (x s)) p.1 p.2)
      (univ ×ˢ upperHalfPlane) := by
  have h (i : ℤ) (hi : i ∈ I) :
      ContinuousOn (fun q : Q × ℂ => resolvent (x q.1 i) q.2) (univ ×ˢ upperHalfPlane) :=
    (((Complex.continuous_ofReal.comp ((hx i hi).comp continuous_fst)).sub continuous_snd).continuousOn.inv₀
      fun p hp => real_sub_ne_zero_of_mem_upperHalfPlane (x p.1 i) hp.2)
  refine ((continuousOn_finsetSum I (fun i hi => (h i hi).pow (k + 1))).const_mul
    (k.factorial : ℂ)).congr ?_
  intro p hp
  exact iterated_spectralDerivative_finiteStieltjes I x p.1 k hp.2

theorem burgersDrift_eq_of_differentiableAt (β : ℝ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    burgersDrift β f z =
      (β : ℂ) / 2 * f z * deriv f z + (2 - (β : ℂ)) / 4 * deriv (deriv f) z := by
  unfold burgersDrift
  rw [show (fun w => f w ^ 2) = f ^ 2 from rfl, (hf.hasDerivAt.pow 2).deriv]
  ring

/-- If finite Stieltjes fields converge jointly as in Proposition 8.21,
their Burgers drifts converge locally uniformly to the limiting drift. -/
theorem tendstoLocallyUniformlyOn_burgersDrift_finiteStieltjes
    {Q : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q]
    (I : ℕ → Finset ℤ) (x : ℕ → Q → ℤ → ℝ) (β : ℝ)
    (hx : ∀ N i, i ∈ I N → Continuous (fun q => x N q i))
    {f : Q → ℂ → ℂ} (hconv : TendstoLocallyUniformlyOn
      (fun N (p : Q × ℂ) => finiteStieltjes (I N) (x N p.1) p.2)
      (fun p => f p.1 p.2) atTop (univ ×ˢ upperHalfPlane)) :
    TendstoLocallyUniformlyOn (fun N (p : Q × ℂ) =>
      burgersDrift β (finiteStieltjes (I N) (x N p.1)) p.2)
      (fun p => burgersDrift β (f p.1) p.2) atTop (univ ×ˢ upperHalfPlane) ∧
    (∀ q, DifferentiableOn ℂ (f q) upperHalfPlane) ∧
    ContinuousOn (fun p : Q × ℂ => burgersDrift β (f p.1) p.2) (univ ×ˢ upperHalfPlane) := by
  let F := fun N q => finiteStieltjes (I N) (x N q)
  let K := (univ : Set Q) ×ˢ upperHalfPlane
  have hF (N : ℕ) (q : Q) : DifferentiableOn ℂ (F N q) upperHalfPlane :=
    differentiableOn_finiteStieltjes (I N) (x N q)
  have hf (q : Q) : DifferentiableOn ℂ (f q) upperHalfPlane := by
    have hMap : MapsTo (fun z : ℂ => (q, z)) upperHalfPlane K := fun _ hz => ⟨mem_univ _, hz⟩
    exact (hconv.comp _ hMap (continuous_const.prodMk continuous_id).continuousOn).differentiableOn
      (Eventually.of_forall fun N => hF N q) isOpen_upperHalfPlane
  have hderiv (k : ℕ) := tendstoLocallyUniformlyOn_iterated_spectralDerivative
    isOpen_upperHalfPlane (Eventually.of_forall hF) hconv k
  have hcF (N k : ℕ) : ContinuousOn
      (fun p : Q × ℂ => (spectralDerivative^[k]) (F N) p.1 p.2) K :=
    continuousOn_iterated_spectralDerivative_finiteStieltjes (I N) (x N) (hx N) k
  have hcf (k : ℕ) : ContinuousOn
      (fun p : Q × ℂ => (spectralDerivative^[k]) f p.1 p.2) K :=
    (hderiv k).continuousOn ((Eventually.of_forall fun N => hcF N k).frequently)
  have hmp := TendstoLocallyUniformlyOn.fun_mul₀ (hderiv 0) (hderiv 1) (hcf 0) (hcf 1)
  have hconst (c : ℂ) : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : Q × ℂ) => c)
      (fun _ => c) atTop K := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have ha := TendstoLocallyUniformlyOn.fun_mul₀ (hconst ((β : ℂ) / 2)) hmp
    continuousOn_const ((hcf 0).mul (hcf 1))
  have hb := TendstoLocallyUniformlyOn.fun_mul₀ (hconst ((2 - (β : ℂ)) / 4)) (hderiv 2)
    continuousOn_const (hcf 2)
  have hlim := TendstoLocallyUniformlyOn.fun_add ha hb
  have hexp {g : Q → ℂ → ℂ} (hg : ∀ q, DifferentiableOn ℂ (g q) upperHalfPlane)
      (p : Q × ℂ) (hp : p ∈ K) :
      (β : ℂ) / 2 * ((spectralDerivative^[0]) g p.1 p.2 *
        (spectralDerivative^[1]) g p.1 p.2) +
        (2 - (β : ℂ)) / 4 * (spectralDerivative^[2]) g p.1 p.2 =
      burgersDrift β (g p.1) p.2 := by
    rw [burgersDrift_eq_of_differentiableAt β ((hg p.1).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hp.2))]
    simp only [Function.iterate_zero, Function.id_def, Function.iterate_succ_apply', spectralDerivative]
    ring
  refine ⟨(hlim.congr (fun N p hp => hexp (hF N) p hp)).congr_right
    (fun p hp => hexp hf p hp), hf, ?_⟩
  exact ((by
    exact (((hcf 0).mul (hcf 1)).const_mul ((β : ℂ) / 2)).add
      ((hcf 2).const_mul ((2 - (β : ℂ)) / 4)) :
    ContinuousOn (fun p : Q × ℂ => (β : ℂ) / 2 *
      ((spectralDerivative^[0]) f p.1 p.2 * (spectralDerivative^[1]) f p.1 p.2) +
        (2 - (β : ℂ)) / 4 * (spectralDerivative^[2]) f p.1 p.2) K)).congr (fun p hp => (hexp hf p hp).symm)

theorem continuous_timeSlice_of_continuousOn {f : Time → ℂ → ℂ}
    (hf : ContinuousOn (fun p : Time × ℂ => f p.1 p.2) (univ ×ˢ upperHalfPlane))
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous (fun t => f t z) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun t _ => ⟨mem_univ t, hz⟩)

/-- The integral in the Burgers residual of Proposition 8.24. -/
def stieltjesTimePrimitive (f : Time → ℂ → ℂ) (t : Time) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal z

/-- Locally uniform convergence passes through the time integrals in (8.75). -/
theorem tendstoLocallyUniformlyOn_stieltjesTimePrimitive
    {ι : Type*} {l : Filter ι} {F : ι → Time → ℂ → ℂ} {f : Time → ℂ → ℂ}
    (hF : ∀ᶠ n in l, ContinuousOn (fun p : Time × ℂ => F n p.1 p.2) (univ ×ˢ upperHalfPlane))
    (hf : ContinuousOn (fun p : Time × ℂ => f p.1 p.2) (univ ×ˢ upperHalfPlane))
    (hconv : TendstoLocallyUniformlyOn (fun n (p : Time × ℂ) => F n p.1 p.2)
      (fun p => f p.1 p.2) l (univ ×ˢ upperHalfPlane)) :
    TendstoLocallyUniformlyOn
      (fun n (p : Time × ℂ) => stieltjesTimePrimitive (F n) p.1 p.2)
      (fun p => stieltjesTimePrimitive f p.1 p.2) l (univ ×ˢ upperHalfPlane) := by
  have hOpen : IsOpen ((univ : Set Time) ×ˢ upperHalfPlane) := isOpen_univ.prod isOpen_upperHalfPlane
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen]
  intro K hK hKc
  let Z := Prod.snd '' K
  have hZ : IsCompact Z := hKc.image continuous_snd
  have hZH : Z ⊆ upperHalfPlane := by
    rintro z ⟨p, hp, rfl⟩
    exact (hK hp).2
  obtain ⟨T, hT⟩ := (hKc.image continuous_fst).bddAbove
  let K' := Icc (0 : Time) T ×ˢ Z
  have hK' : IsCompact K' := isCompact_Icc.prod hZ
  have hIncl : K' ⊆ (univ : Set Time) ×ˢ upperHalfPlane := fun p hp => ⟨mem_univ p.1, hZH hp.2⟩
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen).1 hconv K' hIncl hK'
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let C : ℝ := (T : ℝ) + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 huni (ε / C) (div_pos hε hC), hF]
    with n hnear hc p hp
  have ht : p.1 ≤ T := hT (mem_image_of_mem _ hp)
  have hz : p.2 ∈ upperHalfPlane := (hK hp).2
  have hZp : p.2 ∈ Z := mem_image_of_mem Prod.snd hp
  have hxf := (continuous_timeSlice_of_continuousOn hf hz).comp continuous_real_toNNReal
  have hxF := (continuous_timeSlice_of_continuousOn hc hz).comp continuous_real_toNNReal
  rw [dist_eq_norm, stieltjesTimePrimitive, stieltjesTimePrimitive,
    ← intervalIntegral.integral_sub (f := fun s : ℝ => f s.toNNReal p.2)
      (g := fun s : ℝ => F n s.toNNReal p.2) (hxf.intervalIntegrable _ _) (hxF.intervalIntegrable _ _)]
  calc
    _ ≤ ε / C * |(p.1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le p.1.coe_nonneg] at hs
      have hr : s.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
      exact (by
        simpa only [dist_eq_norm] using hnear (s.toNNReal, p.2)
          (show (s.toNNReal, p.2) ∈ K' from
            ⟨⟨bot_le, hr⟩, hZp⟩) :
        ‖f s.toNNReal p.2 - F n s.toNNReal p.2‖ < ε / C).le
    _ < ε := by
      rw [sub_zero, abs_of_nonneg p.1.coe_nonneg]
      have hpC : (p.1 : ℝ) < C :=
        (show (p.1 : ℝ) ≤ (T : ℝ) from ht).trans_lt (lt_add_one _)
      calc
        _ < ε / C * C := mul_lt_mul_of_pos_left hpC (div_pos hε hC)
        _ = ε := div_mul_cancel₀ _ hC.ne'


/-- Joint continuity of the time primitive, with its variable endpoint written
as integration over a fixed unit interval. -/
theorem continuousOn_stieltjesTimePrimitive {f : Time → ℂ → ℂ}
    (hf : ContinuousOn (fun p : Time × ℂ => f p.1 p.2) (univ ×ˢ upperHalfPlane)) :
    ContinuousOn (fun p : Time × ℂ => stieltjesTimePrimitive f p.1 p.2) (univ ×ˢ upperHalfPlane) := by
  let Q : Set (Time × ℂ) := univ ×ˢ upperHalfPlane
  have hQopen : IsOpen Q := isOpen_univ.prod isOpen_upperHalfPlane
  let g := fun (p : Time × ℂ) (r : ℝ) => f (r * (p.1 : ℝ)).toNNReal p.2
  have hre (p : Time × ℂ) : stieltjesTimePrimitive f p.1 p.2 =
      (p.1 : ℝ) • ∫ r in (0 : ℝ)..1, g p r := by
    simpa only [g, stieltjesTimePrimitive, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun s : ℝ => f s.toNNReal p.2) (p.1 : ℝ)).symm
  have hcTime : ContinuousOn (fun p : Time × ℂ => (p.1 : ℝ)) Q :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  refine (hcTime.smul ?_).congr fun p _ => hre p
  intro p hp
  obtain ⟨L, ⟨hLp, hLc⟩, hLQ⟩ := (compact_basis_nhds p).mem_iff.mp (hQopen.mem_nhds hp)
  let Z := Prod.snd '' L
  obtain ⟨T, hT⟩ := (hLc.image continuous_fst).bddAbove
  have hZ : IsCompact Z := hLc.image continuous_snd
  have hcap : Icc (0 : Time) T ×ˢ Z ⊆ Q := by
    rintro ⟨t, z⟩ ⟨_, hz⟩
    obtain ⟨p', hp', rfl⟩ := hz
    exact ⟨mem_univ _, (hLQ hp').2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hZ).bddAbove_image (hf.mono hcap).norm
  have hgC (q : Time × ℂ) (hq : q ∈ L) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      ‖g q r‖ ≤ C := by
    apply hC
    have htq : q.1 ≤ T := hT (mem_image_of_mem _ hq)
    have hrq : (r * (q.1 : ℝ)).toNNReal ≤ T := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      exact (mul_le_of_le_one_left q.1.coe_nonneg hr.2).trans (by exact_mod_cast htq)
    have hqZ : q.2 ∈ Z := mem_image_of_mem Prod.snd hq
    exact ⟨((r * (q.1 : ℝ)).toNNReal, q.2), ⟨⟨bot_le, hrq⟩, hqZ⟩, rfl⟩
  have hL' : L ∈ 𝓝[Q] p := nhdsWithin_le_nhds hLp
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
  · filter_upwards [hL'] with q hq
    exact ((continuous_timeSlice_of_continuousOn hf (hLQ hq).2).comp
      (continuous_real_toNNReal.comp (continuous_id.mul_const (q.1 : ℝ)))).aestronglyMeasurable
  · filter_upwards [hL'] with q hq
    exact Eventually.of_forall fun r hr => hgC q hq r (by simpa [uIoc_of_le zero_le_one] using hr)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun r _ => ?_
    have hcont : Continuous (fun (q : Time × ℂ) => ((r * (q.1 : ℝ)).toNNReal, q.2)) :=
      (continuous_real_toNNReal.comp
        ((continuous_subtype_val.comp continuous_fst).const_mul r)).prodMk continuous_snd
    exact (hf.comp hcont.continuousOn (fun q hq => ⟨mem_univ _, hq.2⟩)) p hp

/-- Cauchy differentiability of the time primitive on the pole-free upper
half-plane, using the compact bound on the jointly continuous derivative. -/
theorem hasDerivAt_stieltjesTimePrimitive {f : Time → ℂ → ℂ}
    (hf : ContinuousOn (fun p : Time × ℂ => f p.1 p.2) (univ ×ˢ upperHalfPlane))
    (hf' : ContinuousOn (fun p : Time × ℂ => deriv (f p.1) p.2) (univ ×ˢ upperHalfPlane))
    (hdiff : ∀ t, DifferentiableOn ℂ (f t) upperHalfPlane) (t : Time) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    HasDerivAt (stieltjesTimePrimitive f t)
      (stieltjesTimePrimitive (fun s => deriv (f s)) t z) z := by
  let Q : Set (Time × ℂ) := univ ×ˢ upperHalfPlane
  obtain ⟨R, hR, hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_upperHalfPlane.mem_nhds hz)
  let K := Icc (0 : Time) t ×ˢ Metric.closedBall z R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKQ : K ⊆ Q := fun p hp => ⟨mem_univ p.1, hBall hp.2⟩
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hf'.mono hKQ).norm
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let F := fun (w : ℂ) (r : ℝ) => f r.toNNReal w
  let D := fun (w : ℂ) (r : ℝ) => deriv (f r.toNNReal) w
  have hFc {w : ℂ} (hw : w ∈ upperHalfPlane) : Continuous (F w) :=
    (continuous_timeSlice_of_continuousOn hf hw).comp continuous_real_toNNReal
  have hDc {w : ℂ} (hw : w ∈ upperHalfPlane) : Continuous (D w) :=
    (continuous_timeSlice_of_continuousOn (f := fun s => deriv (f s)) hf' hw).comp
      continuous_real_toNNReal
  have hD_meas : AEStronglyMeasurable (D z) μ := (hDc hz).aestronglyMeasurable
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
    exact (hFc hw).aestronglyMeasurable
  have hF_int : Integrable (F z) μ := ((hFc hz).intervalIntegrable 0 (t : ℝ)).1
  have hbound : ∀ᵐ r ∂μ, ∀ w ∈ Metric.closedBall z R, ‖D w r‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr w hw => hC ?_
    exact ⟨(r.toNNReal, w), ⟨⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩, hw⟩, rfl⟩
  have hdiff' : ∀ᵐ r ∂μ, ∀ w ∈ Metric.closedBall z R, HasDerivAt (F · r) (D w r) w :=
    Eventually.of_forall fun r w hw => ((hdiff r.toNNReal).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds (hBall hw))).hasDerivAt
  have hm : Integrable (fun _ : ℝ => C) μ := integrable_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds _ hR) hF_meas hF_int hD_meas hbound hm hdiff').2
  unfold stieltjesTimePrimitive
  simpa only [intervalIntegral.integral_of_le t.coe_nonneg, F, D, μ] using h

/-- The derivative of the drift uses at most the third spectral derivative. -/
theorem hasDerivAt_burgersDrift (β : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlane) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt (burgersDrift β f)
      ((β : ℂ) / 2 * (deriv f z ^ 2 + f z * deriv (deriv f) z) +
        (2 - (β : ℂ)) / 4 * deriv (deriv (deriv f)) z) z := by
  have hU := isOpen_upperHalfPlane.mem_nhds hz
  have h₀ := (hf.differentiableAt hU).hasDerivAt
  have h₁ := ((hf.deriv isOpen_upperHalfPlane).differentiableAt hU).hasDerivAt
  have h₂ := (((hf.deriv isOpen_upperHalfPlane).deriv isOpen_upperHalfPlane).differentiableAt hU).hasDerivAt
  have hloc : (fun w => (β : ℂ) / 2 * f w * deriv f w +
    (2 - (β : ℂ)) / 4 * deriv (deriv f) w) =ᶠ[𝓝 z] burgersDrift β f := by
    filter_upwards [hU] with w hw
    exact (burgersDrift_eq_of_differentiableAt β (hf.differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hw))).symm
  apply HasDerivAt.congr_of_eventuallyEq _ hloc.symm
  convert ((h₀.const_mul ((β : ℂ) / 2)).mul h₁).add
    (h₂.const_mul ((2 - (β : ℂ)) / 4)) using 1
  ring

/-- The stochastic term defined as a residual in the proof of Proposition 8.24. -/
def burgersResidual (β : ℝ) (f : Time → ℂ → ℂ) (t : Time) (z : ℂ) : ℂ :=
  f t z - f 0 z - stieltjesTimePrimitive (fun s => burgersDrift β (f s)) t z

theorem burgersResidual_zero (β : ℝ) (f : Time → ℂ → ℂ) (z : ℂ) :
    burgersResidual β f 0 z = 0 := by
  simp [burgersResidual, stieltjesTimePrimitive]

/-- Joint continuity through three spatial derivatives supplies the holomorphic
residual field in the paper's pathwise limit argument. -/
theorem holomorphicField_burgersResidual (β : ℝ) {f : Time → ℂ → ℂ}
    (hf : ∀ t, DifferentiableOn ℂ (f t) upperHalfPlane)
    (hC : ∀ k ≤ 3, ContinuousOn (fun p : Time × ℂ =>
      (spectralDerivative^[k]) f p.1 p.2) (univ ×ˢ upperHalfPlane)) :
    HolomorphicField (burgersResidual β f) := by
  let Q : Set (Time × ℂ) := univ ×ˢ upperHalfPlane
  let g := fun t => burgersDrift β (f t)
  have hF0 : ContinuousOn (fun p : Time × ℂ => f p.1 p.2) Q := hC 0 (by decide)
  have hF1 : ContinuousOn (fun p : Time × ℂ => deriv (f p.1) p.2) Q := hC 1 (by decide)
  have hF2 : ContinuousOn (fun p : Time × ℂ => deriv (deriv (f p.1)) p.2) Q := hC 2 (by decide)
  have hF3 : ContinuousOn (fun p : Time × ℂ => deriv (deriv (deriv (f p.1))) p.2) Q := hC 3 (by decide)
  have hg : ContinuousOn (fun p : Time × ℂ => g p.1 p.2) Q := by
    apply (((hF0.const_mul ((β : ℂ) / 2)).mul hF1).add
      (hF2.const_mul ((2 - (β : ℂ)) / 4))).congr
    intro p hp
    exact burgersDrift_eq_of_differentiableAt β ((hf p.1).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hp.2))
  have hg' : ContinuousOn (fun p : Time × ℂ => deriv (g p.1) p.2) Q := by
    apply ((((hF1.pow 2).add (hF0.mul hF2)).const_mul ((β : ℂ) / 2)).add
      (hF3.const_mul ((2 - (β : ℂ)) / 4))).congr
    intro p hp
    exact (hasDerivAt_burgersDrift β (hf p.1) hp.2).deriv
  have hgd (t : Time) : DifferentiableOn ℂ (g t) upperHalfPlane :=
    fun _ hz => (hasDerivAt_burgersDrift β (hf t) hz).differentiableAt.differentiableWithinAt
  have hF0init : ContinuousOn (fun p : Time × ℂ => f 0 p.2) Q :=
    hF0.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨mem_univ _, hp.2⟩)
  have hGcont := continuousOn_stieltjesTimePrimitive (f := g) hg
  refine ⟨(hF0.sub hF0init).sub hGcont, fun t => ?_⟩
  apply ((hf t).sub (hf 0)).sub
  exact fun _ hz => (hasDerivAt_stieltjesTimePrimitive hg hg' hgd t hz).differentiableAt.differentiableWithinAt

/-- Analytic part of Proposition 8.24: the limit and its Burgers residual
are holomorphic fields, and the finite residuals converge locally uniformly. -/
theorem holomorphicField_and_residual_limit_of_finiteStieltjes
    (I : ℕ → Finset ℤ) (x : ℕ → Time → ℤ → ℝ) (β : ℝ)
    (hx : ∀ N i, i ∈ I N → Continuous (fun t => x N t i))
    {f : Time → ℂ → ℂ} (hconv : TendstoLocallyUniformlyOn
      (fun N (p : Time × ℂ) => finiteStieltjes (I N) (x N p.1) p.2)
      (fun p => f p.1 p.2) atTop (univ ×ˢ upperHalfPlane)) :
    HolomorphicField f ∧ HolomorphicField (burgersResidual β f) ∧
    TendstoLocallyUniformlyOn (fun N (p : Time × ℂ) =>
      burgersResidual β (fun t => finiteStieltjes (I N) (x N t)) p.1 p.2)
      (fun p => burgersResidual β f p.1 p.2) atTop (univ ×ˢ upperHalfPlane) := by
  let F := fun N t => finiteStieltjes (I N) (x N t)
  let Q : Set (Time × ℂ) := univ ×ˢ upperHalfPlane
  have hF (N : ℕ) (t : Time) : DifferentiableOn ℂ (F N t) upperHalfPlane :=
    differentiableOn_finiteStieltjes (I N) (x N t)
  have hFcont (N k : ℕ) : ContinuousOn (fun p : Time × ℂ =>
      (spectralDerivative^[k]) (F N) p.1 p.2) Q :=
    continuousOn_iterated_spectralDerivative_finiteStieltjes (I N) (x N) (hx N) k
  have hc (k : ℕ) : ContinuousOn (fun p : Time × ℂ =>
      (spectralDerivative^[k]) f p.1 p.2) Q :=
    (tendstoLocallyUniformlyOn_iterated_spectralDerivative isOpen_upperHalfPlane
      (Eventually.of_forall hF) hconv k).continuousOn
        ((Eventually.of_forall fun N => hFcont N k).frequently)
  obtain ⟨hdlim, hfd, hdc⟩ := tendstoLocallyUniformlyOn_burgersDrift_finiteStieltjes I x β hx hconv
  have hdcN (N : ℕ) : ContinuousOn (fun p : Time × ℂ => burgersDrift β (F N p.1) p.2) Q := by
    apply ((((hFcont N 0).const_mul ((β : ℂ) / 2)).mul (hFcont N 1)).add
      ((hFcont N 2).const_mul ((2 - (β : ℂ)) / 4))).congr
    intro p hp
    exact burgersDrift_eq_of_differentiableAt β ((hF N p.1).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hp.2))
  have hprim := tendstoLocallyUniformlyOn_stieltjesTimePrimitive
    (F := fun N t => burgersDrift β (F N t)) (f := fun t => burgersDrift β (f t))
    (Eventually.of_forall hdcN) hdc hdlim
  have hMap : MapsTo (fun p : Time × ℂ => ((0 : Time), p.2)) Q Q :=
    fun _ hp => ⟨mem_univ _, hp.2⟩
  have hInit := hconv.comp _ hMap (continuous_const.prodMk continuous_snd).continuousOn
  refine ⟨⟨hc 0, hfd⟩, holomorphicField_burgersResidual β hfd (fun k _ => hc k), ?_⟩
  exact TendstoLocallyUniformlyOn.fun_sub (TendstoLocallyUniformlyOn.fun_sub hconv hInit) hprim

end
end InfiniteDyson
