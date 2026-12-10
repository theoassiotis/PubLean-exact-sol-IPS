module

public import InterlacingDiffusions.Analysis.RegularBlockCAbsorbingTrace
public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.ScalarOneWallExhaustion

/-- The primal coefficient times the speed of the Siegmund-dual diffusion
has a finite positive trace at the actual BC+ wall. -/
theorem exists_positive_scaleWeightedDiffusion_trace_of_bcPlus
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
    (E : ScalarOneWallExhaustion I isLower wall) (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (hc : c ∈ I) (hk : 0 < k) :
    ∃ d > 0, Tendsto (fun x => a x * scalarScaleDensity a b c k x) (𝓝[I] wall) (𝓝 d) := by
  obtain ⟨n,hn⟩ := (E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hc).exists
  have hc' : c ∈ Icc (E.lower n) (E.upper n) := Ioo_subset_Icc_self hn
  obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D n
  let v := fun x => A.diffusion x * scalarScaleDensity A.diffusion A.drift c k x
  have hv : Continuous v :=
    (continuousOn_univ.mp A.regular.diffusion.continuousOn).mul
      (continuousOn_univ.mp (A.regular.scaleDensity_continuousOn (mem_univ c) k))
  have hI : ∀ᶠ x in 𝓝[I] wall, x ∈ I := self_mem_nhdsWithin
  have hC : ∀ᶠ x in 𝓝[I] wall, x ∈ Icc (E.lower n) (E.upper n) := by
    cases isLower
    · have hGap : E.cutoff n < wall := E.wall_gap n
      have hN : ∀ᶠ x in 𝓝[I] wall, E.cutoff n < x := nhdsWithin_le_nhds (Ioi_mem_nhds hGap)
      filter_upwards [hN,hI] with x hx hxi
      exact ⟨hx.le,(E.strict_side_of_mem R.ordConnected D.endpoint_outside hxi).le⟩
    · have hGap : wall < E.cutoff n := E.wall_gap n
      have hN : ∀ᶠ x in 𝓝[I] wall, x < E.cutoff n := nhdsWithin_le_nhds (Iio_mem_nhds hGap)
      filter_upwards [hN,hI] with x hx hxi
      exact ⟨(E.strict_side_of_mem R.ordConnected D.endpoint_outside hxi).le,hx.le⟩
  refine ⟨v wall,mul_pos (A.regular.positive wall (mem_univ _)) (scalarScaleDensity_pos _ _ _ hk _),?_⟩
  apply (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hC] with x hx
  change A.diffusion x * scalarScaleDensity A.diffusion A.drift c k x = a x * scalarScaleDensity a b c k x
  rw [A.diffusion_eq hx,A.scaleDensity_eq hc' hx k]

/-- At an absorbing primal regular lower end the primal time-jet trace
suffices for the zero spatial derivative of the continued C entry. -/
theorem hasDerivWithinAt_Ici_regular_absorbing_C
    {a b : ℝ → ℝ} {S I : Set ℝ} {wall c k : ℝ}
    (E : ScalarOneWallExhaustion I true wall) (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (hc : c ∈ I) (hk : 0 < k)
    (hS : IsOpen S) {p : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
    {t : ℝ} (ht : t ∈ S)
    (hPDE : ∀ x ∈ I, J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)
    (hC : ContinuousWithinAt (scalarBlockCEntry a b c k p t) I wall)
    (hTime : Tendsto (J.time t) (𝓝[I] wall) (𝓝 0)) :
    HasDerivWithinAt (scalarBlockCEntry a b c k p t) 0 (Ici wall) wall := by
  have hSide : I ∈ 𝓝[>] wall :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨E.cutoff 0,E.wall_gap 0,E.inside 0⟩
  have hLe : 𝓝[>] wall ≤ 𝓝[I] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide)
  obtain ⟨d,hd,hDen⟩ := E.exists_positive_scaleWeightedDiffusion_trace_of_bcPlus R D hc hk
  exact R.hasDerivWithinAt_Ici_scalarBlockCEntry_zero_of_absorbing_trace hS hc hk J ht hPDE
    hSide hd.ne' hC (hTime.mono_left hLe) (hDen.mono_left hLe)

end InterlacingDiffusions.ScalarOneWallExhaustion
