module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitiveSpatial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgePolynomialBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeBackwardDeterminantScalar
public import InterlacingDiffusions.Analysis.C12LocalTaylor

/-! Every positive primitive of the two literal edge determinants solves
its actual rank's backward equation, with joints in the terminal parameter. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB ℱ hBa hind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "V" => fun (upper : Bool) (i j : Fin (n+1)) (t x y : ℝ) =>
  edgeScalarEntryBySide upper I (p i) ((Fin.val i : ℤ) - Fin.val j) t x y
local notation "T" => Set.prod (Ioi (0 : ℝ)) I
local notation "D" => Set.prod T I

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
private theorem exists_actualEdgePositiveEntry_spatial (upper : Bool)
    {i : Fin n} {j : Fin (n+1)} (hij : j < i.succ) :
    ∃ u₁ u₂ : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun z : (ℝ × ℝ) × ℝ => u₁ z.1.1 z.1.2 z.2) D ∧
      ContinuousOn (fun z : (ℝ × ℝ) × ℝ => u₂ z.1.1 z.1.2 z.2) D ∧
      (∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
        HasDerivAt (fun r => V upper i.succ j t r y) (u₁ t x y) x) ∧
      (∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
        HasDerivAt (fun r => u₁ t r y) (u₂ t x y) x) := by
  let c (k : Fin (n+1)) (t : ℝ) := -Real.exp (b₁ k*t)
  let U₁ (t x y : ℝ) := c i.succ t * V upper i.castSucc j t x y
  have hj : j ≤ i.castSucc := by
    have hi := (Fin.lt_def.mp hij)
    exact Fin.le_def.mpr (by simpa only [Fin.val_castSucc] using Nat.le_of_lt_succ hi)
  have hCoeff (k : Fin (n+1)) :
      Continuous (fun z : (ℝ × ℝ) × ℝ => c k z.1.1) := by fun_prop
  have hVal {k l : Fin (n+1)} (hlk : l ≤ k) :
      ContinuousOn (fun z : (ℝ × ℝ) × ℝ => V upper k l z.1.1 z.1.2 z.2) D :=
    continuousOn_actualEdgeScalarEntry_of_nonnegative_index d families regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb upper hlk
  have hDiff (k : Fin n) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      HasDerivAt (fun r => V upper k.succ j t r y)
        (c k.succ t * V upper k.castSucc j t x y) x :=
    actualEdgeScalarEntry_start_deriv d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU upper ht hx hy k j
  have h₁ : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => U₁ z.1.1 z.1.2 z.2) D :=
    (hCoeff i.succ).continuousOn.mul (hVal hj)
  have hd₁ (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      HasDerivAt (fun r => V upper i.succ j t r y) (U₁ t x y) x :=
    hDiff i t ht x hx y hy
  by_cases hEq : j = i.castSucc
  · let f (t x y : ℝ) := deriv (fun r => p i.castSucc t r y) x
    have hf : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2) D := by
      have hc := (actualLifetimeRegularDensityReal_joint_start_derivs
        (families i.castSucc) (regular i.castSucc) hNull hanchor hscale).1
      let e (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := ((z.1.1,z.2),z.1.2)
      have he : Continuous e := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
      exact hc.comp he.continuousOn (fun _ hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩)
    refine ⟨U₁,fun t x y => c i.succ t * f t x y,h₁,
      (hCoeff i.succ).continuousOn.mul hf,hd₁,?_⟩
    intro t ht x hx y hy
    have hReg := (actualLifetimeRegularDensityReal_backward
      (families i.castSucc) (regular i.castSucc) hNull hanchor hscale ⟨y,hy⟩ ht).1
    have hDer := ((hReg.contDiffAt ((regular i.castSucc).isOpen.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt
    subst j
    cases upper <;>
      simpa [U₁,edgeScalarEntryBySide,edgeLowerScalarEntry,edgeUpperScalarEntry,
        actualLifetimeRegularDensityReal,actualEdgeRankDensity,f]
        using hDer.const_mul (c i.succ t)
  · have hlt : j < i.castSucc := lt_of_le_of_ne hj hEq
    have hne : i.castSucc ≠ 0 := by
      intro he
      have hh := Fin.lt_def.mp hlt
      rw [he,Fin.val_zero] at hh
      exact Nat.not_lt_zero _ hh
    obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero hne
    have hjk : j ≤ k.castSucc := by
      have hh := Fin.lt_def.mp (show j < k.succ from hk ▸ hlt)
      exact Fin.le_def.mpr (by simpa only [Fin.val_castSucc] using Nat.le_of_lt_succ hh)
    refine ⟨U₁,fun t x y => c i.succ t * (c k.succ t * V upper k.castSucc j t x y),h₁,
      (hCoeff i.succ).continuousOn.mul ((hCoeff k.succ).continuousOn.mul (hVal hjk)),hd₁,?_⟩
    intro t ht x hx y hy
    simpa only [U₁,← hk] using (hDiff k t ht x hx y hy).const_mul (c i.succ t)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 900000 in
theorem exists_actualEdgePositiveEntry_backward_parametric (upper : Bool)
    {i j : Fin (n+1)} (hij : j < i) :
    ∃ J : Analysis.ParametricC12JetsOn T (fun (y : I) t x => V upper i j t x y.val),
      ∀ y : I, ∀ t > 0, ∀ x ∈ I,
      (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + d i x * (J.jets y).space t x 1 := by
  have hi : i ≠ 0 := by
    intro he
    have hh := Fin.lt_def.mp hij
    rw [he, Fin.val_zero] at hh
    exact Nat.not_lt_zero _ hh
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨u₁,u₂,h₁,h₂,hd₁,hd₂⟩ := exists_actualEdgePositiveEntry_spatial d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU upper hij
  let U (y : I) (t x : ℝ) := V upper k.succ j t x y.val
  let W (y : I) (t x : ℝ) := a x * u₂ t x y.val + d k.succ x * u₁ t x y.val
  have hD : IsOpen T := isOpen_Ioi.prod (regular k.succ).isOpen
  have hVal : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => V upper k.succ j z.1.1 z.1.2 z.2) D :=
    continuousOn_actualEdgeScalarEntry_of_nonnegative_index d families regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb upper hij.le
  have hPull {f : ℝ → ℝ → ℝ → ℝ}
      (hf : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2) D) :
      ContinuousOn (fun z : (ℝ × ℝ) × I => f z.1.1 z.1.2 z.2.val) (T ×ˢ univ) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1,z.2.prop⟩)
  have hW : ContinuousOn (fun z : (ℝ × ℝ) × I => W z.2 z.1.1 z.1.2) (T ×ˢ univ) := by
    let e (z : (ℝ × ℝ) × I) := z.1.2
    have hc : Continuous e := continuous_fst.snd
    have hm : MapsTo e (T ×ˢ (univ : Set I)) I := fun _ hz => hz.1.2
    have ha' := (regular k.succ).diffusion.continuousOn.comp hc.continuousOn hm
    have hb' := (regular k.succ).drift.comp hc.continuousOn hm
    exact (ha'.mul (hPull h₂)).add (hb'.mul (hPull h₁))
  obtain ⟨A,B₀,hA,hB₀,hGa,hGb⟩ :=
    exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ (b₁ k.succ) (b₀ k.succ) ha (hb k.succ)
  let m : ℕ := k.succ.val-j.val-1
  have hm : (m : ℤ)+1 = (k.succ.val : ℤ)-j.val := by
    have h : j.val < k.succ.val := Fin.lt_def.mp hij
    dsimp only [m]
    simp only [Fin.val_succ] at h ⊢
    omega
  have hFixed (y : I) :
      ∃ J : Analysis.C12JetsOn T (U y), ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = u₁ t x y.val ∧ J.hessian t x 1 1 = u₂ t x y.val ∧
      J.time t x = W y t x := by
    let g := edgePositiveScalarPayoff upper I m y.val
    have hyM : 0 ≤ |y.val| := abs_nonneg _
    have he {t x : ℝ} (ht : 0 < t) (hx : x ∈ I) :
        U y t x = (families k.succ).edgeScalarAction (regular k.succ) g t x := by
      have h := actualEdgePositiveScalarEntry_eq_action (families k.succ) (regular k.succ)
        hNull hanchor hscale upper m ht hx y.val
      rw [hm] at h
      exact h
    have hSlice {f : ℝ → ℝ → ℝ → ℝ}
        (hf : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2) D) :
        ContinuousOn (uncurry (fun t x => f t x y.val)) T :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz,y.prop⟩)
    obtain ⟨J,hJ⟩ := (families k.succ).exists_edgeScalarAction_backward_jets (regular k.succ)
      hA hB₀ hGa hGb hNull hanchor hscale
      (measurable_edgePositiveScalarPayoff upper (regular k.succ).isOpen.measurableSet m y.val)
      m (show 0 ≤ (|y.val|+1)^m by positivity)
      (norm_edgePositiveScalarPayoff_le upper I m hyM le_rfl) (hSlice h₁) (hSlice h₂)
      (fun t ht x hx => (hd₁ t ht x hx y.val y.prop).congr_of_eventuallyEq (by
        filter_upwards [(regular k.succ).isOpen.mem_nhds hx] with r hr
        exact (he ht hr).symm))
      (fun t ht x hx => hd₂ t ht x hx y.val y.prop)
    refine ⟨J.congr hD (fun z hz => (he hz.1 hz.2).symm),?_⟩
    intro t ht x hx
    obtain ⟨hX,hXX,hTime⟩ := hJ t ht x hx
    refine ⟨hX,hXX,?_⟩
    change J.time t x = W y t x
    rw [hTime,hX,hXX]
  apply exists_scalarBackwardParametricJets (regular k.succ) hanchor hscale (hPull hVal) hW
  · intro y t ht x hx
    obtain ⟨J,hJ⟩ := hFixed y
    simpa only [(hJ t ht x hx).2.2] using J.hasDerivAt_time t x ⟨ht,hx⟩
  · intro y t ht
    obtain ⟨J,_⟩ := hFixed y
    exact (J.contDiffOn_space hD t).mono (fun _ hx => ⟨ht,hx⟩)
  · intro y t ht x hx
    obtain ⟨J,hJ⟩ := hFixed y
    change a x * deriv (deriv (U y t)) x + d k.succ x * deriv (U y t) x = W y t x
    rw [(J.scalar_hasDerivAt_space ⟨ht,hx⟩).deriv,
      (J.scalar_hasDerivAt_second hD ⟨ht,hx⟩).deriv,
      (hJ t ht x hx).1,(hJ t ht x hx).2.1]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
