module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
import Mathlib.Tactic

/-! Same-driver uniqueness of the source edge chain, including its two
regulators. A global quadratic diffusion modulus lets the comparison
keep the true random starts and all compact endpoints. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The quadratic extension of the linear modulus still has divergent
reciprocal integral at zero. -/
theorem edgeQuadraticYWModulus : Analysis.YWModulusData (fun r : ℝ => r + r ^ 2) where
  positive := fun x hx => add_pos_of_pos_of_nonneg hx (sq_nonneg x)
  monotone := by
    intro x hx y hy hxy
    exact add_le_add hxy (pow_le_pow_left₀ hx.le hxy _)
  reciprocal_diverges := by
    intro b hb M
    obtain ⟨a,ha,hab,hint⟩ := scalarLinearYWModulus.reciprocal_diverges b hb ((1+b)*M)
    have hfactor : 0 < 1+b := by linarith
    have hI (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
    have hQ (x : ℝ) (hx : x ∈ Icc a b) : 0 < x+x^2 :=
      add_pos_of_pos_of_nonneg (hI x hx) (sq_nonneg x)
    have hQcont : ContinuousOn (fun x : ℝ => x+x^2) (Icc a b) :=
      (continuous_id.add (continuous_id.pow 2)).continuousOn
    have hPred : ContinuousOn (fun x : ℝ => 1/(x+x^2)) (Icc a b) :=
      continuousOn_const.div hQcont (fun x hx => (hQ x hx).ne')
    have hLin : ContinuousOn (fun x : ℝ => 1/x) (Icc a b) :=
      continuousOn_const.div continuous_id.continuousOn (fun x hx => (hI x hx).ne')
    have hScaled : ContinuousOn (fun x : ℝ => (1+b)*(1/(x+x^2))) (Icc a b) :=
      continuousOn_const.mul hPred
    have hle : (∫ x in a..b, 1/x) ≤ ∫ x in a..b, (1+b)*(1/(x+x^2)) := by
      apply intervalIntegral.integral_mono_on hab.le
        (hLin.intervalIntegrable_of_Icc hab.le) (hScaled.intervalIntegrable_of_Icc hab.le)
      intro x hx
      rw [mul_one_div]
      apply (div_le_div_iff₀ (hI x hx) (hQ x hx)).2
      rw [one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hx.2 (hI x hx).le]
    rw [intervalIntegral.integral_const_mul] at hle
    exact ⟨a,ha,hab,lt_of_mul_lt_mul_left (hint.trans_le hle) hfactor.le⟩

/-- The square root of a quadratic has one Yamada–Watanabe modulus on its
nonnegative carrier, including on an unbounded state interval. -/
theorem edge_sqrt_quadratic_yw {q : ℝ → ℝ} {I : Set ℝ} (A B C : ℝ)
    (hq : ∀ x ∈ I, q x = A*x^2 + B*x + C) (hpos : ∀ x ∈ I, 0 ≤ q x) :
    ∃ K : ℝ≥0, ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (q x) - Real.sqrt (q y))^2 ≤
        (K : ℝ) * (|x-y| + |x-y|^2) := by
  let L := 1 + |2*A|
  let M := 1 + |B^2-4*A*C|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨⟨4*L^2+2*M,by positivity⟩,fun x hx y hy _ => ?_⟩
  let u := Real.sqrt (q x)
  let v := Real.sqrt (q y)
  let z := |u-v|
  let w := u+v
  let d := |x-y|
  let c := A*(x+y)+B
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u^2 = q x := Real.sq_sqrt (hpos x hx)
  have hv2 : v^2 = q y := Real.sq_sqrt (hpos y hy)
  have hw : 0 ≤ w := add_nonneg hu hv
  have hz : 0 ≤ z := abs_nonneg _
  have hd : 0 ≤ d := abs_nonneg _
  have hzw : z ≤ w := abs_le.mpr ⟨by dsimp [w]; linarith,by dsimp [w]; linarith⟩
  have hL2 : 2*A ≤ L^2 := by
    dsimp [L]
    have habs := le_abs_self (2*A)
    nlinarith only [habs, abs_nonneg (2*A), sq_nonneg |2*A|]
  have hM2 : B^2-4*A*C ≤ M^2 := by
    dsimp [M]
    have habs := le_abs_self (B^2-4*A*C)
    nlinarith only [habs, abs_nonneg (B^2-4*A*C), sq_nonneg |B^2-4*A*C|]
  have hc2 : c^2 = 2*A*(u^2+v^2) - (A*(x-y))^2 + (B^2-4*A*C) := by
    rw [hu2,hv2,hq x hx,hq y hy]
    dsimp only [c]
    ring
  have hC : |c| ≤ L*w+M := by
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg (mul_nonneg hL hw) hM)).mp
    rw [sq_abs,hc2]
    have h₁ := mul_le_mul_of_nonneg_right hL2 (add_nonneg (sq_nonneg u) (sq_nonneg v))
    have h₂ : u^2+v^2 ≤ w^2 := by dsimp [w]; nlinarith only [mul_nonneg hu hv]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg L)
    nlinarith only [h₁,h₃,hM2,sq_nonneg (A*(x-y)),mul_nonneg (mul_nonneg hL hw) hM]
  have hzwEq : z*w = d*|c| := by
    have he : (u-v)*w = (x-y)*c := by
      have he' : (u-v)*w = u^2-v^2 := by dsimp [w]; ring
      rw [he',hu2,hv2,hq x hx,hq y hy]
      dsimp only [c]
      ring
    simpa only [abs_mul,abs_of_nonneg hw,z,d] using congrArg abs he
  have hzwLe : z*w ≤ d*(L*w+M) := by
    rw [hzwEq]
    exact mul_le_mul_of_nonneg_left hC hd
  have hMain : z^2 ≤ (4*L^2+2*M)*(d+d^2) := by
    by_cases he : z ≤ 2*L*d
    · have hSq := (sq_le_sq₀ hz (by positivity : 0 ≤ 2*L*d)).mpr he
      nlinarith only [hSq,mul_nonneg (sq_nonneg L) hd,mul_nonneg hM hd,
        mul_nonneg hM (sq_nonneg d)]
    · have hp : 0 ≤ z-L*d := by linarith [le_of_not_ge he,mul_nonneg hL hd]
      have h₁ := mul_le_mul_of_nonneg_left hzw hp
      have h₂ := mul_nonneg (sub_nonneg.mpr (le_of_not_ge he)) hz
      nlinarith only [hzwLe,h₁,h₂,mul_nonneg (sq_nonneg L) hd,
        mul_nonneg (sq_nonneg L) (sq_nonneg d),mul_nonneg hM (sq_nonneg d)]
  change (Real.sqrt (q x)-Real.sqrt (q y))^2 ≤ (4*L^2+2*M)*(d+d^2)
  simpa only [z,u,v,sq_abs] using hMain


section Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ} {T : ℝ≥0} {lS uS lR uR : Ω → C(ℝ≥0, ℝ)}

omit [IsProbabilityMeasure P] in
private theorem edge_dummy_walls_strict (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, (ywDummyWalls X Y ω).1 t < X t ω ∧
      (ywDummyWalls X Y ω).1 t < Y t ω ∧
      X t ω < (ywDummyWalls X Y ω).2 t ∧ Y t ω < (ywDummyWalls X Y ω).2 t := by
  filter_upwards [hX,hY] with ω hx hy t
  simp only [ywDummyWalls,dite_eq_left (show _ ∧ _ from ⟨hx,hy⟩),ContinuousMap.coe_mk]
  exact ⟨by linarith [min_le_left (X t ω) (Y t ω)],
    by linarith [min_le_right (X t ω) (Y t ω)],
    by linarith [le_max_left (X t ω) (Y t ω)],
    by linarith [le_max_right (X t ω) (Y t ω)]⟩

private theorem edge_prefix_path_push_unique
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lS uS (fun _ => T))
    (R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lR uR (fun _ => T))
    (lo hi : Option (Ω → C(ℝ≥0, ℝ))) (hFree : lo = none ∨ hi = none)
    (hL : ∀ᵐ ω ∂P, ∀ t ≤ T, match lo with
      | none => lS ω t < S.path t ω ∧ lR ω t < R.path t ω
      | some l => lS ω t = l ω t ∧ lR ω t = l ω t)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ T, match hi with
      | none => S.path t ω < uS ω t ∧ R.path t ω < uR ω t
      | some u => uS ω t = u ω t ∧ uR ω t = u ω t)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω ∈ I)
    (hRD : ∀ᵐ ω ∂P, ∀ t ≤ T, R.path t ω ∈ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = R.path t ω ∧
      S.lowerPush ω t = R.lowerPush ω t ∧ S.upperPush ω t = R.upperPush ω t := by
  let l : Ω → C(ℝ≥0, ℝ) := lo.getD (fun ω => (ywDummyWalls S.path R.path ω).1)
  let u : Ω → C(ℝ≥0, ℝ) := hi.getD (fun ω => (ywDummyWalls S.path R.path ω).2)
  let q : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  let τ := boundedClosedExitTime q T
  have hτ (ω : Ω) : τ ω = T := yw_closed_exit_const_one T ω
  have hD := edge_dummy_walls_strict S.path R.path S.continuous_path R.continuous_path
  have hBounds : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      l ω t ≤ S.path t ω ∧ l ω t ≤ R.path t ω ∧
      S.path t ω ≤ u ω t ∧ R.path t ω ≤ u ω t ∧ l ω t < u ω t := by
    filter_upwards [hL,hU,hD,S.lower_bound,R.lower_bound,S.upper_bound,R.upper_bound]
      with ω hLo hHi hDummy hSL hRL hSU hRU t ht
    have ht' : t ≤ T := ht.trans_eq (hτ ω)
    have hLower : l ω t ≤ S.path t ω ∧ l ω t ≤ R.path t ω := by
      cases lo with
      | none => exact ⟨(hDummy t).1.le,(hDummy t).2.1.le⟩
      | some ll =>
        change ll ω t ≤ S.path t ω ∧ ll ω t ≤ R.path t ω
        rw [← (hLo t ht').1]
        exact ⟨hSL t ht',((hLo t ht').1.trans (hLo t ht').2.symm).le.trans (hRL t ht')⟩
    have hUpper : S.path t ω ≤ u ω t ∧ R.path t ω ≤ u ω t := by
      cases hi with
      | none => exact ⟨(hDummy t).2.2.1.le,(hDummy t).2.2.2.le⟩
      | some uu =>
        change S.path t ω ≤ uu ω t ∧ R.path t ω ≤ uu ω t
        exact ⟨(hSU t ht').trans_eq (hHi t ht').1,(hRU t ht').trans_eq (hHi t ht').2⟩
    refine ⟨hLower.1,hLower.2,hUpper.1,hUpper.2,?_⟩
    rcases hFree with h | h
    · have hs : l ω t < S.path t ω := by simpa only [l,h,Option.getD_none] using (hDummy t).1
      exact hs.trans_le hUpper.1
    · have hs : S.path t ω < u ω t := by simpa only [u,h,Option.getD_none] using (hDummy t).2.2.1
      exact hLower.1.trans_lt hs
  have hCL : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      (S.path t ω = lS ω t → S.path t ω = l ω t) ∧
      (R.path t ω = lR ω t → R.path t ω = l ω t) := by
    filter_upwards [hL] with ω h t ht
    have h := h t (ht.trans_eq (hτ ω))
    cases lo with
    | none =>
      exact ⟨fun he => (ne_of_lt h.1 he.symm).elim,fun he => (ne_of_lt h.2 he.symm).elim⟩
    | some ll => exact ⟨fun he => he.trans h.1,fun he => he.trans h.2⟩
  have hCU : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      (S.path t ω = uS ω t → S.path t ω = u ω t) ∧
      (R.path t ω = uR ω t → R.path t ω = u ω t) := by
    filter_upwards [hU] with ω h t ht
    have h := h t (ht.trans_eq (hτ ω))
    cases hi with
    | none => exact ⟨fun he => (ne_of_lt h.1 he).elim,fun he => (ne_of_lt h.2 he).elim⟩
    | some uu => exact ⟨fun he => he.trans h.1,fun he => he.trans h.2⟩
  have hcut : ∀ᵐ ω ∂P, τ ω ≤ T := .of_forall fun ω => (hτ ω).le
  let S' := S.restrictPrefixOfContact τ hcut l u
    (hBounds.mono fun _ h t ht => (h t ht).1)
    (hBounds.mono fun _ h t ht => (h t ht).2.2.1)
    (hCL.mono fun _ h t ht => (h t ht).1)
    (hCU.mono fun _ h t ht => (h t ht).1)
  let R' := R.restrictPrefixOfContact τ hcut l u
    (hBounds.mono fun _ h t ht => (h t ht).2.1)
    (hBounds.mono fun _ h t ht => (h t ht).2.2.2.1)
    (hCL.mono fun _ h t ht => (h t ht).2)
    (hCU.mono fun _ h t ht => (h t ht).2)
  have h := S'.path_push_unique_of_contact R' (fun _ => stronglyMeasurable_const)
    (.of_forall fun _ => continuous_const) hρ K hnoise
    (hSD.mono fun ω h t ht => h t (ht.trans_eq (hτ ω)))
    (hRD.mono fun ω h t ht => h t (ht.trans_eq (hτ ω))) L hb h0
    (hBounds.mono fun _ h t ht => (h t ht).2.2.2.2)
  filter_upwards [h] with ω h t ht
  exact h t (ht.trans_eq (hτ ω).symm)

end Scalar

section Chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {side : Bool}
  {ξ ζ : Ω → Fin (n+1) → ℝ}

/-- Same Brownian drivers and a.e. equal initial states identify any two
live solutions of the Section 4 equations, simultaneously at all times
and for the original two contact regulators at each rank. -/
theorem ActualEdgeChain.path_push_unique_of_modulus
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (R : ActualEdgeChain hB hBa hind I a b side ζ)
    (hξ : ξ =ᵐ[P] ζ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
    (L : Fin (n+1) → ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I) :
    ∀ᵐ ω ∂P, ∀ t, S.path t ω = R.path t ω ∧
      S.lowerPush t ω = R.lowerPush t ω ∧ S.upperPush t ω = R.upperPush t ω := by
  have hT (T : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), S.path t ω = R.path t ω ∧
      S.lowerPush t ω = R.lowerPush t ω ∧ S.upperPush t ω = R.upperPush t ω := by
    obtain ⟨U⟩ := S.finitePrefix (fun _ => (T : ℝ≥0))
    obtain ⟨V⟩ := R.finitePrefix (fun _ => (T : ℝ≥0))
    have hi (i : Fin (n+1)) : (U.equation i).path 0 =ᵐ[P] (V.equation i).path 0 := by
      filter_upwards [U.path_eq,V.path_eq,S.initial,R.initial,hξ] with ω hu hv hs hr he
      rw [hu 0 bot_le i,hv 0 bot_le i,hs,hr,he]
    have hS (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), (U.equation i).path t ω ∈ I := by
      filter_upwards [U.path_eq,S.interior] with ω he hm t ht
      rw [he t ht i]
      exact hm t i
    have hR (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), (V.equation i).path t ω ∈ I := by
      filter_upwards [V.path_eq,R.interior] with ω he hm t ht
      rw [he t ht i]
      exact hm t i
    have hEq (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0),
        (U.equation i).path t ω = (V.equation i).path t ω ∧
        (U.equation i).lowerPush ω t = (V.equation i).lowerPush ω t ∧
        (U.equation i).upperPush ω t = (V.equation i).upperPush ω t := by
      induction i using Fin.induction with
      | zero =>
        refine edge_prefix_path_push_unique (U.equation 0) (V.equation 0) none none
          (Or.inl rfl) ?_ ?_ hρ K hnoise (hS 0) (hR 0) (L 0) (hb 0) (hi 0)
        · filter_upwards [U.path_eq,V.path_eq,U.base_walls,V.base_walls] with ω hu hv hU hV t ht
          change U.lower 0 ω t < (U.equation 0).path t ω ∧ V.lower 0 ω t < (V.equation 0).path t ω
          rw [(hU t ht).1,(hV t ht).1,hu t ht 0,hv t ht 0]
          constructor <;> linarith
        · filter_upwards [U.path_eq,V.path_eq,U.base_walls,V.base_walls] with ω hu hv hU hV t ht
          change (U.equation 0).path t ω < U.upper 0 ω t ∧ (V.equation 0).path t ω < V.upper 0 ω t
          rw [(hU t ht).2,(hV t ht).2,hu t ht 0,hv t ht 0]
          constructor <;> linarith
      | succ j ih =>
        have hp : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), S.path t ω j.castSucc = R.path t ω j.castSucc := by
          filter_upwards [ih,U.path_eq,V.path_eq] with ω he hu hv t ht
          rw [← hu t ht j.castSucc,← hv t ht j.castSucc]
          exact (he t ht).1
        by_cases hside : side = false
        · refine edge_prefix_path_push_unique (U.equation j.succ) (V.equation j.succ)
            (some (U.lower j.succ)) none (Or.inr rfl)
            ?_ ?_ hρ K hnoise (hS _) (hR _) (L _) (hb _) (hi _)
          · filter_upwards [U.successor_walls,V.successor_walls,hp] with ω hU hV hp t ht
            have hlU := (hU t ht j).1
            have hlV := (hV t ht j).1
            change U.lower j.succ ω t = U.lower j.succ ω t ∧ V.lower j.succ ω t = U.lower j.succ ω t
            simp only [hside,Bool.false_eq_true,ite_false] at hlU hlV
            exact ⟨rfl,hlV.trans ((hp t ht).symm.trans hlU.symm)⟩
          · filter_upwards [U.successor_walls,V.successor_walls,U.path_eq,V.path_eq] with ω hU hV hu hv t ht
            have huU := (hU t ht j).2
            have huV := (hV t ht j).2
            simp only [hside,Bool.false_eq_true,ite_false] at huU huV
            change (U.equation j.succ).path t ω < U.upper j.succ ω t ∧
              (V.equation j.succ).path t ω < V.upper j.succ ω t
            rw [huU,huV,hu t ht j.succ,hv t ht j.succ]
            constructor <;> linarith
        · have hside' := Bool.eq_true_of_not_eq_false hside
          refine edge_prefix_path_push_unique (U.equation j.succ) (V.equation j.succ)
            none (some (U.upper j.succ)) (Or.inl rfl)
            ?_ ?_ hρ K hnoise (hS _) (hR _) (L _) (hb _) (hi _)
          · filter_upwards [U.successor_walls,V.successor_walls,U.path_eq,V.path_eq] with ω hU hV hu hv t ht
            have hlU := (hU t ht j).2
            have hlV := (hV t ht j).2
            simp only [hside',ite_true] at hlU hlV
            change U.lower j.succ ω t < (U.equation j.succ).path t ω ∧
              V.lower j.succ ω t < (V.equation j.succ).path t ω
            rw [hlU,hlV,hu t ht j.succ,hv t ht j.succ]
            constructor <;> linarith
          · filter_upwards [U.successor_walls,V.successor_walls,hp] with ω hU hV hp t ht
            have huU := (hU t ht j).1
            have huV := (hV t ht j).1
            change U.upper j.succ ω t = U.upper j.succ ω t ∧ V.upper j.succ ω t = U.upper j.succ ω t
            simp only [hside',ite_true] at huU huV
            exact ⟨rfl,huV.trans ((hp t ht).symm.trans huU.symm)⟩
    filter_upwards [ae_all_iff.mpr hEq,U.path_eq,V.path_eq,U.push_eq,V.push_eq] with ω he hu hv hU hV t ht
    refine ⟨funext fun i => (hu t ht i).symm.trans ((he i t ht).1.trans (hv t ht i)), ?_, ?_⟩
    · exact funext fun i => (hU t ht i).1.symm.trans ((he i t ht).2.1.trans (hV t ht i).1)
    · exact funext fun i => (hU t ht i).2.symm.trans ((he i t ht).2.2.trans (hV t ht i).2)
  filter_upwards [ae_all_iff.mpr hT] with ω h t
  exact h ⌈t⌉₊ t (Nat.le_ceil t)

/-- The polynomial and affine coefficients of Section 4 meet the
uniqueness hypotheses on the whole interior carrier. -/
theorem ActualEdgeChain.path_push_unique_of_quadratic_affine
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (R : ActualEdgeChain hB hBa hind I a b side ζ)
    (hξ : ξ =ᵐ[P] ζ) (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (ha : ∀ x ∈ I, a x = a₂*x^2+a₁*x+a₀)
    (hpos : ∀ x ∈ I, 0 ≤ a x)
    (hb : ∀ i, ∀ x ∈ I, b i x = b₁ i*x+b₀ i) :
    ∀ᵐ ω ∂P, ∀ t, S.path t ω = R.path t ω ∧
      S.lowerPush t ω = R.lowerPush t ω ∧ S.upperPush t ω = R.upperPush t ω := by
  obtain ⟨K,hK⟩ := edge_sqrt_quadratic_yw (q := fun x => 2*a x) (2*a₂) (2*a₁) (2*a₀)
    (fun x hx => by rw [ha x hx]; ring) (fun x hx => mul_nonneg (by norm_num) (hpos x hx))
  let L (i : Fin (n+1)) : ℝ≥0 := ⟨|b₁ i|,abs_nonneg _⟩
  refine S.path_push_unique_of_modulus R hξ edgeQuadraticYWModulus K hK L fun i => ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,hb i x hx,hb i y hy,show b₁ i*x+b₀ i-(b₁ i*y+b₀ i) = b₁ i*(x-y) by ring,
    abs_mul,Real.dist_eq]
  rfl

end Chain

end InterlacingDiffusions.Stochastic.ScalarStartLaw
