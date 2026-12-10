module

public import InterlacingDiffusions.Kernel.LampertiChamberJacobian

/-! Selection of a common small chart tube and time window around coincidence. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Topology

namespace InterlacingDiffusions

/-- A small Lamperti tube selects nearby physical terminals uniformly.
Its short-time Brownian likelihood lower bound can be made as close to
one as desired for any fixed rank. -/
theorem exists_lampertiTube_short_likelihood_near_one
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u x : ℝ} (hc : c ∈ I) (hx : x ∈ Ioo l u) (hseg : Icc l u ⊆ I)
    (n : ℕ) (L M : ℝ≥0) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    let φ := scalarLampertiPrimitive a c
    ∃ r > 0, ∃ T : ℝ≥0, 0 < T ∧
      Ioo (φ x - r) (φ x + r) ⊆ Ioo (φ l) (φ u) ∧
      (∀ z ∈ Ioo l u, φ z ∈ Ioo (φ x - r) (φ x + r) → dist z x < d) ∧
      ∀ t : ℝ≥0, t ≤ T → 1-e ≤
        Real.exp ((n : ℝ) * (-(M : ℝ)*(2*r) - (L : ℝ)*(t : ℝ) - (M : ℝ)^2/2*(t : ℝ))) := by
  let φ := scalarLampertiPrimitive a c
  let s := min (d/2) (min ((x-l)/2) ((u-x)/2))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hsd : s < d := (min_le_left _ _).trans_lt (by linarith)
  have hsl : s ≤ (x-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsu : s ≤ (u-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hBelow : x-s ∈ Ioo l u := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hAbove : x+s ∈ Ioo l u := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hMono := (R.strictMonoOn_lampertiPrimitive hc).mono hseg
  have hlx : φ (x-s) < φ x :=
    hMono (Ioo_subset_Icc_self hBelow) (Ioo_subset_Icc_self hx) (by linarith)
  have hxu : φ x < φ (x+s) :=
    hMono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hAbove) (by linarith)
  let f (z : ℝ × ℝ) := Real.exp ((n : ℝ) * (-(M : ℝ)*(2*z.1) - (L : ℝ)*z.2 - (M : ℝ)^2/2*z.2))
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f (0,0) = 1 := by simp [f]
  have hN : {z : ℝ × ℝ | 1-e < f z} ∈ 𝓝 ((0,0) : ℝ × ℝ) := by
    apply hf.continuousAt.preimage_mem_nhds
    apply Ioi_mem_nhds
    rw [h₀]
    linarith
  obtain ⟨v,hv,hvball⟩ := Metric.mem_nhds_iff.mp hN
  let r := min (v/2) (min (φ x - φ (x-s)) (φ (x+s) - φ x))
  have hr : 0 < r := lt_min (by positivity) (lt_min (sub_pos.mpr hlx) (sub_pos.mpr hxu))
  have hrl : r ≤ φ x - φ (x-s) := (min_le_right _ _).trans (min_le_left _ _)
  have hru : r ≤ φ (x+s) - φ x := (min_le_right _ _).trans (min_le_right _ _)
  let T : ℝ≥0 := ⟨v/2,by positivity⟩
  refine ⟨r,hr,T,by change 0 < v/2; positivity,?_,?_,?_⟩
  · intro z hz
    have hleft : φ l < φ (x-s) := hMono ⟨le_rfl,(hx.1.trans hx.2).le⟩
      (Ioo_subset_Icc_self hBelow) hBelow.1
    have hright : φ (x+s) < φ u := hMono (Ioo_subset_Icc_self hAbove)
      ⟨(hx.1.trans hx.2).le,le_rfl⟩ hAbove.2
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · intro z hz hzz
    have hleft : x-s < z := (hMono.lt_iff_lt (Ioo_subset_Icc_self hBelow)
      (Ioo_subset_Icc_self hz)).mp (by linarith [hzz.1])
    have hright : z < x+s := (hMono.lt_iff_lt (Ioo_subset_Icc_self hz)
      (Ioo_subset_Icc_self hAbove)).mp (by linarith [hzz.2])
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro t ht
    apply le_of_lt
    change (r,(t : ℝ)) ∈ {z | 1-e < f z}
    apply hvball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    have htime : (t : ℝ) ≤ v/2 := NNReal.coe_le_coe.mpr ht
    have hslope : r ≤ v/2 := min_le_left _ _
    change dist r 0 < v ∧ dist (t : ℝ) 0 < v
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hr,abs_of_nonneg t.coe_nonneg]
    exact ⟨by linarith,by linarith⟩

end InterlacingDiffusions
