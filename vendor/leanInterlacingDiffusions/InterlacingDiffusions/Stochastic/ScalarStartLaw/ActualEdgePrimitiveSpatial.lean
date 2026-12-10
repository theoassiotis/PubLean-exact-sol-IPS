module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeFaces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets

/-! The row derivative used on reflecting faces is also the spatial
derivative of each positive primitive in the interior. -/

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

include dual a₂ a₁ a₀ b₀ ha hb hAdj v hL hU in
/-- The exact adjacent-rank derivative of a literal entry, for either
orientation and at every interior start and terminal. -/
theorem actualEdgeScalarEntry_start_deriv (upper : Bool) {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ I) (hy : y ∈ I) (i : Fin n) (j : Fin (n+1)) :
    HasDerivAt (fun r => V upper i.succ j t r y)
      (-Real.exp (b₁ i.succ*t) * V upper i.castSucc j t x y) x := by
  let q (k : Fin n) := -Real.exp (b₁ k.succ * t)
  have hSign (k : Fin n) : q k ≤ 0 := (neg_neg_of_pos (Real.exp_pos _)).le
  have hC (k : Fin n) (r z : I) :
      HasDerivAt (fun u => ∫ w in I ∩ Iic z.val, p k.succ t u w)
        (q k * p k.castSucc t r.val z.val) r.val ∧
      HasDerivAt (fun u => ∫ w in I ∩ Ici z.val, p k.succ t u w)
        (-q k * p k.castSucc t r.val z.val) r.val := by
    have hB : ContDiffOn ℝ 1 (d k.succ) I :=
      (show ContDiff ℝ 1 (fun w : ℝ => b₁ k.succ*w+b₀ k.succ) by fun_prop).contDiffOn.congr
        (hb k.succ)
    have hSlope (w : ℝ) (hw : w ∈ I) : deriv (d k.succ) w = b₁ k.succ := by
      have hd : HasDerivAt (fun u => b₁ k.succ*u+b₀ k.succ) (b₁ k.succ) w := by
        simpa only [mul_one,id_eq] using
          (((hasDerivAt_id w).const_mul (b₁ k.succ)).add_const (b₀ k.succ))
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [(regular k.succ).isOpen.mem_nhds hw] with u hu
        exact hb k.succ u hu)).deriv
    have he := actualEdgeRank_pairCumulative (hAdj k) (families k.succ) (families k.castSucc)
      (dual k) (regular k.succ) (regular k.castSucc) hNull hanchor hscale v.prop (hL k) (hU k)
      hB hSlope (Real.toNNReal_pos.mpr ht) r z
    simpa only [actualEdgeRankDensity,q,neg_neg,Real.coe_toNNReal _ ht.le] using he
  obtain ⟨hD,hDR⟩ := actualEdgeRankDensity_boundaryData d families regular hNull
    hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb ht
  let m : ℤ := (i.succ.val : ℤ) - j.val
  have hm : m-1 = (i.castSucc.val : ℤ) - j.val := by
    dsimp [m]
    omega
  cases upper
  · have h := hasDerivAt_edgeLowerScalarEntry_of_rankCumulatives (regular 0).isOpen
      (regular 0).ordConnected p t q hSign (fun k r hr z hz => (hC k ⟨r,hr⟩ ⟨z,hz⟩).1)
      hD.measurable hD.nonnegative hD.continuousOn hD.moments
      hD.sourceDerivative_continuousOn hD.mixedDerivative i j hx hy
    change HasDerivAt (fun r => edgeLowerScalarEntry I (p i.succ) m t r y)
      (q i * edgeLowerScalarEntry I (p i.castSucc) (m-1) t x y) x at h
    change HasDerivAt (fun r => edgeLowerScalarEntry I (p i.succ) m t r y)
      (q i * edgeLowerScalarEntry I (p i.castSucc) ((i.castSucc.val : ℤ)-j.val) t x y) x
    rw [hm] at h
    exact h
  · let J := (fun z : ℝ => -z) ⁻¹' I
    let pr (k : Fin (n+1)) := edgeReflectDensity (p k)
    have hJ : IsOpen J := (regular 0).isOpen.preimage continuous_neg
    have hJC : OrdConnected J := (regular 0).ordConnected.preimage_anti (fun _ _ hab => neg_le_neg hab)
    have hCr (k : Fin n) (r : ℝ) (hr : r ∈ J) (z : ℝ) (hz : z ∈ J) :
        HasDerivAt (fun u => ∫ w in J ∩ Iic z, pr k.succ t u w)
          (q k * pr k.castSucc t r z) r :=
      hasDerivAt_edgeReflectedLowerCumulative I (p k.succ) (p k.castSucc) t r z (q k)
        ((hC k ⟨-r,hr⟩ ⟨-z,hz⟩).2)
    have hx' : -x ∈ J := by simpa [J] using hx
    have hy' : -y ∈ J := by simpa [J] using hy
    have h := hasDerivAt_edgeLowerScalarEntry_of_rankCumulatives hJ hJC pr t q hSign hCr
      hDR.measurable hDR.nonnegative hDR.continuousOn hDR.moments
      hDR.sourceDerivative_continuousOn hDR.mixedDerivative i j hx' hy'
    have he := hasDerivAt_edgeUpperScalarEntry_of_reflected_lower I (p i.succ) (p i.castSucc)
      m t x y (q i) h
    change HasDerivAt (fun r => edgeUpperScalarEntry I (p i.succ) m t r y)
      (q i * edgeUpperScalarEntry I (p i.castSucc) ((i.castSucc.val : ℤ)-j.val) t x y) x
    rw [hm] at he
    exact he

include a₂ a₁ a₀ b₁ b₀ ha hb in
theorem continuousOn_actualEdgeScalarEntry_of_nonnegative_index (upper : Bool)
    {i j : Fin (n+1)} (hij : j ≤ i) :
    ContinuousOn (fun z : (ℝ × ℝ) × ℝ => V upper i j z.1.1 z.1.2 z.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  by_cases hEq : i = j
  · subst j
    have hVal : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => p i z.1.1 z.1.2 z.2)
        ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
      let e (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2)
      have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
      intro z hz
      exact (((actualLifetimeRegularDensityReal_continuousAt (families i) (regular i)
        hNull hanchor hscale (z := e z) hz.1.1 hz.1.2 hz.2).comp
        (he.continuousAt (x := z))).continuousWithinAt)
    cases upper <;> simpa [edgeScalarEntryBySide,edgeLowerScalarEntry,edgeUpperScalarEntry] using hVal
  · have hlt : j.val < i.val := lt_of_le_of_ne hij (fun he => hEq (Fin.ext he.symm))
    let m : ℕ := i.val-j.val-1
    have hm : (m : ℤ)+1 = (i.val : ℤ)-j.val := by dsimp [m]; omega
    obtain ⟨A,B₀,hA,hB₀,hGa,hGb⟩ :=
      exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ (b₁ i) (b₀ i) ha (hb i)
    have h := continuousOn_actualEdgePositiveScalarEntry (families i) (regular i) hNull hanchor hscale
      hA hB₀ hGa hGb upper m
    rw [hm] at h
    exact h.mono (prod_mono Subset.rfl (subset_univ _))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
