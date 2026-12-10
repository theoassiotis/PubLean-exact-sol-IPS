module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAnchorElapsedMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerNormalizedDensityMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerTerminalDerivativeEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
import Mathlib.Tactic

/-! At a physical endpoint with divergent Feller N test, the terminal
derivative of the actual normalized density vanishes locally uniformly. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k
local notation "rho" => (fun (t : ℝ≥0) (x z : ℝ) => p t x z / m z)

private theorem actualNormalizedDensity_terminalDeriv_le_of_anchorMixture
    (x q : I) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ I) (hqU : q.val ∉ U)
    (η : Measure ℝ≥0) (hη : η univ ≤ P ((F.interior x).hitsInteriorLevelBy q.val t))
    (hMix : ∀ A ⊆ U, MeasurableSet A → F.kernel R (x,t) A =
      ∫⁻ s, F.kernel R (q,s) A ∂η)
    (L M : ℝ≥0) (hLip : ∀ s : ℝ≥0, 0 < s → LipschitzOnWith L (rho s q.val) U)
    (hBnd : ∀ (s : ℝ≥0), 0 < s → ∀ z ∈ U, |rho s q.val z| ≤ (M : ℝ))
    (z : ℝ) (hz : z ∈ U) :
    |deriv (rho t x.val) z| ≤ (L : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T) := by
  let : IsFiniteMeasure η := ⟨(hη.trans prob_le_one).trans_lt ENNReal.one_lt_top⟩
  have hRho := F.actualNormalizedDensity_terminal_lipschitz_of_elapsedMix R hNull hc hk
    x q ht hU hUI hqU η hMix L M hLip hBnd
  have hd := norm_deriv_le_of_lipschitzOn (hU.mem_nhds hz) hRho
  have hη' : (η univ).toReal ≤ P.real ((F.interior x).hitsInteriorLevelBy q.val t) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hη
  have hMono : P.real ((F.interior x).hitsInteriorLevelBy q.val t) ≤
      P.real ((F.interior x).hitsInteriorLevelBy q.val T) := by
    apply measureReal_mono _ (measure_ne_top P _)
    rintro ω ⟨s,hs,hl,hq⟩
    exact ⟨s,hs.trans htT,hl,hq⟩
  rw [Real.norm_eq_abs,NNReal.coe_mul] at hd
  change |deriv (rho t x.val) z| ≤ (L : ℝ)*(η univ).toReal at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (hη'.trans hMono) L.coe_nonneg)

private theorem exists_separated_terminal_neighborhood (y : I) :
    ∃ (qL qR : I) (u₁ u₂ : ℝ) (LL ML LR MR : ℝ≥0),
      qL.val < u₁ ∧ u₂ < qR.val ∧ y.val ∈ Ioo u₁ u₂ ∧ Ioo u₁ u₂ ⊆ I ∧
      (∀ t : ℝ≥0, 0 < t → LipschitzOnWith LL (rho t qL.val) (Ioo u₁ u₂) ∧
        ∀ z ∈ Ioo u₁ u₂, |rho t qL.val z| ≤ (ML : ℝ)) ∧
      (∀ t : ℝ≥0, 0 < t → LipschitzOnWith LR (rho t qR.val) (Ioo u₁ u₂) ∧
        ∀ z ∈ Ioo u₁ u₂, |rho t qR.val z| ≤ (MR : ℝ)) := by
  obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen y.property
  let d := min (y.val-l) (r-y.val) / 5
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hly) (sub_pos.mpr hyr)) (by norm_num)
  have hdl : 5*d ≤ y.val-l := by
    have h := min_le_left (y.val-l) (r-y.val)
    dsimp [d]; linarith
  have hdr : 5*d ≤ r-y.val := by
    have h := min_le_right (y.val-l) (r-y.val)
    dsimp [d]; linarith
  let v := y.val-3*d
  let w := y.val+3*d
  let u₁ := y.val-d
  let u₂ := y.val+d
  have hv : l < v := by dsimp [v]; linarith
  have hw : w < r := by dsimp [w]; linarith
  have hvw : v ≤ w := by dsimp [v,w]; linarith
  have hIn : Icc v w ⊆ I := (Icc_subset_Icc hv.le hw.le).trans hJ
  have hqL : y.val-2*d ∈ Icc v w := by
    constructor <;> dsimp [v,w] <;> linarith
  have hqR : y.val+2*d ∈ Icc v w := by
    constructor <;> dsimp [v,w] <;> linarith
  let qL : I := ⟨y.val-2*d,hIn hqL⟩
  let qR : I := ⟨y.val+2*d,hIn hqR⟩
  have hSegment : Ioo u₁ u₂ ⊆ Icc v w := by
    intro z hz
    have hz₁ : y.val-d < z := hz.1
    have hz₂ : z < y.val+d := hz.2
    constructor <;> dsimp [v,w] <;> linarith
  have hqL' : qL.val < u₁ := by dsimp [qL,u₁]; linarith
  have hqR' : u₂ < qR.val := by dsimp [qR,u₂]; linarith
  have hLeft (z : ℝ) (hz : z ∈ Ioo u₁ u₂) : d ≤ |z-qL.val| := by
    have h := sub_pos.mpr (hqL'.trans hz.1)
    rw [abs_of_pos h]
    have hz' : y.val-d < z := hz.1
    dsimp [qL]; linarith
  have hRight (z : ℝ) (hz : z ∈ Ioo u₁ u₂) : d ≤ |z-qR.val| := by
    have h := sub_neg.mpr (hz.2.trans hqR')
    rw [abs_of_neg h]
    have hz' : z < y.val+d := hz.2
    dsimp [qR]; linarith
  obtain ⟨LL,ML,hLeft'⟩ := exists_actualNormalizedDensity_terminalLip_of_separated_Ioo
    F R hNull hc hk hv hvw hw hJ hd qL hqL hSegment hLeft
  obtain ⟨LR,MR,hRight'⟩ := exists_actualNormalizedDensity_terminalLip_of_separated_Ioo
    F R hNull hc hk hv hvw hw hJ hd qR hqR hSegment hRight
  exact ⟨qL,qR,u₁,u₂,LL,ML,LR,MR,hqL',hqR',⟨sub_lt_self _ hd,lt_add_of_pos_right _ hd⟩,
    hSegment.trans hIn,hLeft',hRight'⟩

private theorem tendsto_hitMass_mul_on_endpoint {e : EReal} (q : I) (T L : ℝ≥0)
    (hHit : Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I e) (𝓝 0)) :
    Tendsto (fun x : I => (L : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I e) (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hHit
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero,mul_zero] using h.const_mul (L : ℝ)

/-- A vanishing actual anchor hit at the lower endpoint gives the locally
uniform normalized terminal derivative trace. -/
theorem exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerHitLimit
    (y : I) (hHitLimit : ∀ (q : I) (T : ℝ≥0),
      Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
        (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0)) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ U, |deriv (rho t x.val) z| < ε := by
  obtain ⟨q,_,u₁,u₂,L,M,_,_,hqu,_,hy,hUI,hEnvelope,_⟩ :=
    F.exists_separated_terminal_neighborhood R hNull hc hk y
  let U := Ioo u₁ u₂
  have hU : IsOpen U := isOpen_Ioo
  have hUq : U ⊆ Ioi q.val := fun _ hz => hqu.trans hz.1
  have hqU : q.val ∉ U := fun hz => (lt_irrefl _) (hUq hz)
  refine ⟨U,hU,hy,fun T ε hε => ?_⟩
  have hHit := hHitLimit q T
  have hLim := F.tendsto_hitMass_mul_on_endpoint q T L hHit
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen q.property)), hLim.eventually (gt_mem_nhds hε)]
    with x hx hSmall t ht htT z hz
  obtain ⟨η,hη,_,hMix⟩ := F.exists_kernel_upperSet_eq_hitAnchor_elapsedMix R hNull hc hk
    x q (EReal.coe_lt_coe_iff.mp hx) t
  have hMix' (A : Set ℝ) (hAU : A ⊆ U) (hA : MeasurableSet A) :=
    hMix A (hAU.trans (hUq.trans Ioi_subset_Ici_self)) hA
  exact (F.actualNormalizedDensity_terminalDeriv_le_of_anchorMixture R hNull hc hk
    x q ht htT hU hUI hqU η hη hMix' L M (fun s hs => (hEnvelope s hs).1)
    (fun s hs => (hEnvelope s hs).2) z hz).trans_lt hSmall


theorem exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerN
    (q₀ y : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ U, |deriv (rho t x.val) z| < ε :=
  F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerHitLimit R hNull hc hk y
    (fun q T => F.tendsto_upperHitBy_of_lowerN R (fun N _ hN => hNull N hN) hc hk q.property
      ((R.fellerLowerN_eq_top_iff_anchor hc hk q₀.property q.property).mp hN) T)

/-- A vanishing actual anchor hit at the upper endpoint gives the locally
uniform normalized terminal derivative trace. -/
theorem exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperHitLimit
    (y : I) (hHitLimit : ∀ (q : I) (T : ℝ≥0),
      Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
        (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0)) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ U, |deriv (rho t x.val) z| < ε := by
  obtain ⟨_,q,u₁,u₂,_,_,L,M,_,huq,hy,hUI,_,hEnvelope⟩ :=
    F.exists_separated_terminal_neighborhood R hNull hc hk y
  let U := Ioo u₁ u₂
  have hU : IsOpen U := isOpen_Ioo
  have hUq : U ⊆ Iio q.val := fun _ hz => hz.2.trans huq
  have hqU : q.val ∉ U := fun hz => (lt_irrefl _) (hUq hz)
  refine ⟨U,hU,hy,fun T ε hε => ?_⟩
  have hHit := hHitLimit q T
  have hLim := F.tendsto_hitMass_mul_on_endpoint q T L hHit
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen q.property)), hLim.eventually (gt_mem_nhds hε)]
    with x hx hSmall t ht htT z hz
  obtain ⟨η,hη,_,hMix⟩ := F.exists_kernel_lowerSet_eq_hitAnchor_elapsedMix R hNull hc hk
    x q (EReal.coe_lt_coe_iff.mp hx) t
  have hMix' (A : Set ℝ) (hAU : A ⊆ U) (hA : MeasurableSet A) :=
    hMix A (hAU.trans (hUq.trans Iio_subset_Iic_self)) hA
  exact (F.actualNormalizedDensity_terminalDeriv_le_of_anchorMixture R hNull hc hk
    x q ht htT hU hUI hqU η hη hMix' L M (fun s hs => (hEnvelope s hs).1)
    (fun s hs => (hEnvelope s hs).2) z hz).trans_lt hSmall


theorem exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperN
    (q₀ y : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ U, |deriv (rho t x.val) z| < ε :=
  F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperHitLimit R hNull hc hk y
    (fun q T => F.tendsto_lowerHitBy_of_upperN R (fun N _ hN => hNull N hN) hc hk q.property
      ((R.fellerUpperN_eq_top_iff_anchor hc hk q₀.property q.property).mp hN) T)

theorem actualNormalizedDensity_terminalDeriv_tendsto_zero_physLower
    (q₀ y : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => deriv (rho t x.val) y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  obtain ⟨U,_,hy,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerN
    R hNull hc hk q₀ y hN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hTrace t ε hε] with x hx
  rw [Real.dist_eq,sub_zero]
  exact hx t ht le_rfl y.val hy

theorem actualNormalizedDensity_terminalDeriv_tendsto_zero_physUpper
    (q₀ y : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => deriv (rho t x.val) y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  obtain ⟨U,_,hy,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperN
    R hNull hc hk q₀ y hN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hTrace t ε hε] with x hx
  rw [Real.dist_eq,sub_zero]
  exact hx t ht le_rfl y.val hy

private theorem exists_actualNormalizedDensity_terminalDeriv_bound_near
    (y : I) {δ T : ℝ≥0} (hδ : 0 < δ) :
    ∃ (U : Set ℝ) (M : ℝ≥0), IsOpen U ∧ y.val ∈ U ∧
      ∀ t ∈ Icc δ T, ∀ x : I, ∀ z ∈ U, |deriv (rho t x.val) z| ≤ (M : ℝ) := by
  obtain ⟨qL,qR,u₁,u₂,LL,ML,LR,MR,hL,hR,hy,hUI,hEnvL,hEnvR⟩ :=
    F.exists_separated_terminal_neighborhood R hNull hc hk y
  let U := Ioo u₁ u₂
  have hU : IsOpen U := isOpen_Ioo
  have hUl : U ⊆ Ioi qL.val := fun _ hz => hL.trans hz.1
  have hUr : U ⊆ Iio qR.val := fun _ hz => hz.2.trans hR
  have hJ : Icc qL.val qR.val ⊆ I := R.ordConnected.out qL.property qR.property
  have hUJ : U ⊆ Icc qL.val qR.val := fun _ hz => ⟨(hUl hz).le,(hUr hz).le⟩
  let K := (Icc (δ:ℝ) (T:ℝ) ×ˢ Icc qL.val qR.val) ×ˢ Icc qL.val qR.val
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let pR := actualLifetimeRegularDensityReal F R hNull hc hk
  let g (v : (ℝ × ℝ) × ℝ) := deriv (fun z => pR v.1.1 z v.1.2) v.2 / m v.1.2
  have hD : K ⊆ (Ioi (0 : ℝ) ×ˢ I) ×ˢ I :=
    fun _ hz => ⟨⟨(NNReal.coe_pos.mpr hδ).trans_le hz.1.1.1,hJ hz.1.2⟩,hJ hz.2⟩
  have hm : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => m v.1.2) K :=
    (R.speedDensity_continuousOn hc hk).comp (continuous_snd.comp continuous_fst).continuousOn
      (fun _ hv => hJ hv.1.2)
  have hG : ContinuousOn g K :=
    ((actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk).1.mono hD).div hm
      (fun _ hv => (R.speedDensity_pos hk (hJ hv.1.2)).ne')
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hG
  let M := max (max LL LR) C.toNNReal
  refine ⟨U,M,hU,hy,?_⟩
  intro t ht x z hz
  have ht₀ := hδ.trans_le ht.1
  have hOutside (q : I) (L B : ℝ≥0) (hqU : q.val ∉ U)
      (hEnv : ∀ s : ℝ≥0, 0 < s → LipschitzOnWith L (rho s q.val) U ∧
        ∀ z ∈ U, |rho s q.val z| ≤ (B : ℝ))
      (η : Measure ℝ≥0) (hη : η univ ≤ P ((F.interior x).hitsInteriorLevelBy q.val t))
      (hMix : ∀ A ⊆ U, MeasurableSet A → F.kernel R (x,t) A = ∫⁻ s, F.kernel R (q,s) A ∂η) :
      |deriv (rho t x.val) z| ≤ (L : ℝ) :=
    (F.actualNormalizedDensity_terminalDeriv_le_of_anchorMixture R hNull hc hk
      x q ht₀ le_rfl hU hUI hqU η hη hMix L B (fun s hs => (hEnv s hs).1)
      (fun s hs => (hEnv s hs).2) z hz).trans
      (mul_le_of_le_one_right L.coe_nonneg measureReal_le_one)
  by_cases hmid : x.val ∈ Icc qL.val qR.val
  · have hzI : z ∈ I := hUI hz
    have hDeriv : deriv (rho t x.val) z = deriv (fun v => p t v x.val) z / m x.val :=
      (hasDerivAt_actualNormalizedDensity_terminal F R hNull hc hk ht₀ x ⟨z,hzI⟩).deriv
    have hMem : (((t:ℝ),x.val),z) ∈ K :=
      ⟨⟨⟨NNReal.coe_le_coe.mpr ht.1,NNReal.coe_le_coe.mpr ht.2⟩,hmid⟩,hUJ hz⟩
    rw [hDeriv]
    have hMid : |deriv (fun v => p t v x.val) z / m x.val| ≤ C := by
      simpa only [g,pR,actualLifetimeRegularDensityReal,Real.toNNReal_coe,Real.norm_eq_abs] using
        hC _ hMem
    exact (hMid.trans (Real.le_coe_toNNReal _)).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  · have hFar : x.val < qL.val ∨ qR.val < x.val := by
      simpa only [mem_Icc,not_and_or,not_le] using hmid
    rcases hFar with hxl | hxr
    · obtain ⟨η,hη,_,hMix⟩ := F.exists_kernel_upperSet_eq_hitAnchor_elapsedMix R hNull hc hk x qL hxl t
      exact (hOutside qL LL ML (fun h => (lt_irrefl _) (hUl h)) hEnvL η hη
        (fun A hAU hA => hMix A (hAU.trans (hUl.trans Ioi_subset_Ici_self)) hA)).trans
        (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_left _ _)))
    · obtain ⟨η,hη,_,hMix⟩ := F.exists_kernel_lowerSet_eq_hitAnchor_elapsedMix R hNull hc hk x qR hxr t
      exact (hOutside qR LR MR (fun h => (lt_irrefl _) (hUr h)) hEnvR η hη
        (fun A hAU hA => hMix A (hAU.trans (hUr.trans Iio_subset_Iic_self)) hA)).trans
        (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_left _ _)))

/-- For a compact interior terminal family and any compact positive time
band, the actual normalized terminal derivative is uniformly bounded over
all interior starts, including those near the physical boundaries. -/
theorem exists_actualNormalizedDensity_terminalDeriv_bound_all_interior_starts
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {δ T : ℝ≥0} (hδ : 0 < δ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc δ T, ∀ x : I, ∀ z ∈ K, |deriv (rho t x.val) z| ≤ (M : ℝ) := by
  classical
  have hLocal (y : K) := F.exists_actualNormalizedDensity_terminalDeriv_bound_near
    R hNull hc hk (T := T) ⟨y.val,hKI y.property⟩ hδ
  choose U M hOpen hY hBound using hLocal
  have hCover : K ⊆ ⋃ y : K, U y := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hY ⟨y,hy⟩⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hOpen hCover
  refine ⟨S.sup M,fun t ht x z hz => ?_⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hys,hyU⟩ := mem_iUnion.mp hy
  exact (hBound y t ht x z hyU).trans (NNReal.coe_le_coe.mpr (Finset.le_sup hys))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
