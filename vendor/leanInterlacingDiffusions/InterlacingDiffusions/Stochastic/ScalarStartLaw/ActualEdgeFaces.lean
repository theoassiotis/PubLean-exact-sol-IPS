module

public import InterlacingDiffusions.Analysis.EdgeRankCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeFaceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarCumulative

/-! The actual canonical scalar densities give zero reflection derivatives
for the two literal edge determinants of §4. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}

/-- The two cumulative derivatives for two consecutive source ranks. -/
theorem actualEdgeRank_pairCumulative
    {b d : ℝ → ℝ} (hAdj : d = fun z => deriv a z + b z)
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (K : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (RK : ScalarDiffusionRegularOn a d I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
    {v : ℝ} (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I anchor scale v = ⊤)
    (hU : scalarFellerUpperSigma a b I anchor scale v = ⊤)
    (hb : ContDiffOn ℝ 1 b I) {c : ℝ} (hc : ∀ z ∈ I, deriv b z = c)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    let p := actualLifetimeRegularDensity F R hNull hanchor hscale t
    let q := actualLifetimeRegularDensity K RK hNull hanchor hscale t
    HasDerivAt (fun r => ∫ z in I ∩ Iic y.val, p r z)
      (-Real.exp (c * (t : ℝ)) * q x.val y.val) x.val ∧
    HasDerivAt (fun r => ∫ z in I ∩ Ici y.val, p r z)
      (Real.exp (c * (t : ℝ)) * q x.val y.val) x.val := by
  subst d
  exact ⟨F.hasDerivAt_edgeLowerCumulative G K R hNull hanchor hscale hv hL hU hb hc ht x y,
    F.hasDerivAt_edgeUpperCumulative G K R hNull hanchor hscale hv hL hU hb hc ht x y⟩

/-- Both literal determinants have zero derivative in the pushed coordinate
at the indicated adjacent face. All input density regularity and moments
are derived from the actual scalar kernels. The primal ends at each
successor rank are inaccessible, as required by the natural/entrance
assumption of §4. -/
theorem actualEdgeDeterminants_reflecting_face {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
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
    {t : ℝ} (ht : 0 < t) (x y : Fin (n+1) → ℝ) (i : Fin n)
    (hx : x i.castSucc ∈ I) (hy : ∀ j, y j ∈ I)
    (hcontact : x i.succ = x i.castSucc) :
    let p := actualEdgeRankDensity d families regular hNull hanchor hscale
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeLowerScalarEntry I (p k))
      t (update x i.succ r) y) 0 (x i.succ) ∧
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeUpperScalarEntry I (p k))
      t (update x i.succ r) y) 0 (x i.succ) := by
  let p := actualEdgeRankDensity d families regular hNull hanchor hscale
  let q (j : Fin n) := -Real.exp (b₁ j.succ * t)
  have hs (j : Fin n) : q j ≤ 0 := (neg_neg_of_pos (Real.exp_pos _)).le
  have hC (j : Fin n) (x y : I) :
      HasDerivAt (fun r => ∫ z in I ∩ Iic y.val, p j.succ t r z)
        (q j * p j.castSucc t x.val y.val) x.val ∧
      HasDerivAt (fun r => ∫ z in I ∩ Ici y.val, p j.succ t r z)
        (-q j * p j.castSucc t x.val y.val) x.val := by
    have hB : ContDiffOn ℝ 1 (d j.succ) I :=
      (show ContDiff ℝ 1 (fun z : ℝ => b₁ j.succ*z+b₀ j.succ) by fun_prop).contDiffOn.congr
        (fun z hz => hb j.succ z hz)
    have hSlope (z : ℝ) (hz : z ∈ I) : deriv (d j.succ) z = b₁ j.succ := by
      have hd : HasDerivAt (fun u => b₁ j.succ*u+b₀ j.succ) (b₁ j.succ) z := by
        simpa only [mul_one,id_eq] using
          (((hasDerivAt_id z).const_mul (b₁ j.succ)).add_const (b₀ j.succ))
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [(regular j.succ).isOpen.mem_nhds hz] with r hr
        exact hb j.succ r hr)).deriv
    have he := actualEdgeRank_pairCumulative (hAdj j) (families j.succ) (families j.castSucc)
      (dual j) (regular j.succ) (regular j.castSucc) hNull hanchor hscale v.prop (hL j) (hU j)
      hB hSlope (Real.toNNReal_pos.mpr ht) x y
    simpa only [p,actualEdgeRankDensity,q,neg_neg,Real.coe_toNNReal _ ht.le] using he
  obtain ⟨hData,hReflected⟩ := actualEdgeRankDensity_boundaryData d families regular hNull
    hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb ht
  exact ⟨hasDerivAt_edgeLowerDeterminant_of_rankCumulatives (regular 0).isOpen
      (regular 0).ordConnected p t q hData hs (fun j r hr z hz => (hC j ⟨r,hr⟩ ⟨z,hz⟩).1)
      x y i hx hy hcontact,
    hasDerivAt_edgeUpperDeterminant_of_rankCumulatives (regular 0).isOpen
      (regular 0).ordConnected p t q hReflected hs (fun j r hr z hz => (hC j ⟨r,hr⟩ ⟨z,hz⟩).2)
      x y i hx hy hcontact⟩

/-- Index the printed ranks by `Fin (n+1)`, with source rank one at
index zero. Each pair then has exactly the drift shift needed above. -/
theorem edgeRankDrift_fin_adjacent (a₀ a₁ a₂ b₀ b₁ : ℝ) {n : ℕ} (i : Fin n) :
    edgeRankDrift a₁ a₂ b₀ b₁ (n+1) (i.castSucc.val+1) =
      fun z => deriv (edgeQuadraticDiffusion a₀ a₁ a₂) z +
        edgeRankDrift a₁ a₂ b₀ b₁ (n+1) (i.succ.val+1) z := by
  exact edgeRankDrift_eq_edgeShift a₀ a₁ a₂ b₀ b₁ (n+1) (i.castSucc.val+1)

section SourceRank

variable (a₀ a₁ a₂ b₀ b₁ : ℝ) {n : ℕ}

local notation "a₄" => edgeQuadraticDiffusion a₀ a₁ a₂
local notation "d₄" => (fun i : Fin (n+1) => edgeRankDrift a₁ a₂ b₀ b₁ (n+1) (Fin.val i + 1))

/-- The actual right and left face calculations for the literal
quadratic coefficients and one-based rank drifts in the paper. -/
theorem actualEdgeDeterminants_reflecting_face_of_source
    (families : ∀ i, LifetimeScalarKernelFamily a₄ (d₄ i) E hB ℱ hBa hind)
    (dual : ∀ i : Fin n,
      LifetimeScalarKernelFamily a₄ (fun z => deriv a₄ z - d₄ i.succ z) E hB ℱ hBa hind)
    (regular : ∀ i, ScalarDiffusionRegularOn a₄ (d₄ i) I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
    (v : I)
    (hL : ∀ i : Fin n, scalarFellerLowerSigma a₄ (d₄ i.succ) I anchor scale v.val = ⊤)
    (hU : ∀ i : Fin n, scalarFellerUpperSigma a₄ (d₄ i.succ) I anchor scale v.val = ⊤)
    {t : ℝ} (ht : 0 < t) (x y : Fin (n+1) → ℝ) (i : Fin n)
    (hx : x i.castSucc ∈ I) (hy : ∀ j, y j ∈ I)
    (hcontact : x i.succ = x i.castSucc) :
    let p := actualEdgeRankDensity d₄ families regular hNull hanchor hscale
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeLowerScalarEntry I (p k))
      t (update x i.succ r) y) 0 (x i.succ) ∧
    HasDerivAt (fun r => edgeDeterminant (fun k => edgeUpperScalarEntry I (p k))
      t (update x i.succ r) y) 0 (x i.succ) := by
  apply actualEdgeDeterminants_reflecting_face d₄ families dual regular hNull hanchor hscale
    a₂ a₁ a₀ (fun i => b₁ + 2*(((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ))*a₂)
    (fun i => b₀ + (((n+1 : ℕ) : ℝ) - ((i.val+1 : ℕ) : ℝ))*a₁)
    _ _ (edgeRankDrift_fin_adjacent a₀ a₁ a₂ b₀ b₁) v hL hU ht x y i hx hy hcontact
  · intro z _
    unfold edgeQuadraticDiffusion
    ring
  · intro j z _
    unfold edgeRankDrift
    ring

end SourceRank

end InterlacingDiffusions.Stochastic.ScalarStartLaw
