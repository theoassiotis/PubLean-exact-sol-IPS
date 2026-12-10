module

public import InterlacingDiffusions.Kernel.MultilevelReadoutComposition
public import InterlacingDiffusions.Kernel.MarkovInitialLabel

/-! The forward and reverse initial Gibbs laws and the fresh upper drivers
on the same probability space as an already constructed lower path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

variable {Ω : Type*} [MeasurableSpace Ω]
  {Row Noise : ℕ → Type*} [∀ n, MeasurableSpace (Row n)] [∀ n, MeasurableSpace (Noise n)]

/-- Extend the measurable full-path factor for the lower array by the
next row's local full-path factor. The result reads only the original
initial rows and the corresponding driver blocks. -/
theorem adjacent_full_path_factor {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    (μ : Measure Ω) (ξ : ∀ n, Ω → Row n) (noise : ∀ n, Ω → Noise n) (n : ℕ)
    (lower : Ω → W) (upper : Ω → V)
    (readLower : (Row n × LowerRows Row n) × DriverPrefix Noise n → W)
    (hReadLower : Measurable readLower)
    (hLower : (fun ω => readLower ((ξ n ω,lowerRowsAt (fun i _ => ξ i) 0 n ω),
      driverPrefixAt noise n ω)) =ᵐ[μ] lower)
    (readUpper : W × (Row (n+1) × Noise (n+1)) → V) (hReadUpper : Measurable readUpper)
    (hUpper : (fun ω => readUpper (lower ω,ξ (n+1) ω,noise (n+1) ω)) =ᵐ[μ] upper) :
    ∃ read : (Row (n+1) × LowerRows Row (n+1)) × DriverPrefix Noise (n+1) → V,
      Measurable read ∧
      (fun ω => read ((ξ (n+1) ω,lowerRowsAt (fun i _ => ξ i) 0 (n+1) ω),
        driverPrefixAt noise (n+1) ω)) =ᵐ[μ] upper := by
  let inputRead (z : (Row (n+1) × LowerRows Row (n+1)) × DriverPrefix Noise (n+1)) :
      W × (Row (n+1) × Noise (n+1)) :=
    (readLower (z.1.2,z.2.2),z.1.1,z.2.1)
  have hm : Measurable inputRead :=
    (hReadLower.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
      (measurable_fst.fst.prodMk measurable_snd.fst)
  refine ⟨readUpper ∘ inputRead,hReadUpper.comp hm,?_⟩
  filter_upwards [hLower,hUpper] with ω hl hu
  change readUpper (readLower ((ξ n ω,lowerRowsAt (fun i _ => ξ i) 0 n ω),
    driverPrefixAt noise n ω),ξ (n+1) ω,noise (n+1) ω) = upper ω
  rw [hl]
  exact hu

variable [∀ n, StandardBorelSpace (Row n)] [∀ n, Nonempty (Row n)]

/-- The exact Bayes reverse of the adjacent initial link, evaluated at the
initial point of the actual lower path. -/
def adjacentInitialReverse (μ : Measure Ω) [IsFiniteMeasure μ] (ξ : ∀ n, Ω → Row n)
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (n : ℕ) : Kernel (Row n) (Row (n+1)) :=
  condDistrib (Prod.fst : Row (n+1) × Row n → Row (n+1)) (Prod.snd : Row (n+1) × Row n → Row n)
    ((μ.map (ξ (n+1))) ⊗ₘ link n)

instance adjacentInitialReverse_isMarkovKernel
    (μ : Measure Ω) [IsFiniteMeasure μ] (ξ : ∀ n, Ω → Row n)
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)] (n : ℕ) :
    IsMarkovKernel (adjacentInitialReverse μ ξ link n) := by
  unfold adjacentInitialReverse
  infer_instance

/-- Time zero Gibbs sampling and independent driver blocks give exactly
the two conditional laws and fresh driving noise needed to identify an
actual adjacent pair. The lower path can use its entire continuous
history and all original inputs of the lower array. -/
theorem gibbs_adjacent_initial_path_driver
    {W : Type*} [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ∀ n, Ω → Row n) (hξ : ∀ n, Measurable (ξ n))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink link N)
    (noise : ∀ n, Ω → Noise n)
    (hNoise : ∀ i : Fin (N+1), AEMeasurable (noise i.val) μ)
    (hNoiseInd : iIndepFun (fun (i : Fin (N+1)) => noise i.val) μ)
    (hInitInd : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω))
      (fun ω (i : Fin (N+1)) => noise i.val ω) μ)
    (n : ℕ) (hn : n < N) (path : Ω → W)
    (read : (Row n × LowerRows Row n) × DriverPrefix Noise n → W) (hRead : Measurable read)
    (hPath : (fun ω => read ((ξ n ω,lowerRowsAt (fun i _ => ξ i) 0 n ω),
      driverPrefixAt noise n ω)) =ᵐ[μ] path)
    (start : W → Row n) (hStart : Measurable start)
    (hStartEq : start ∘ path =ᵐ[μ] ξ n) :
    HasCondDistrib (start ∘ path) (ξ (n+1)) (link n) μ ∧
    HasCondDistrib (ξ (n+1)) path ((adjacentInitialReverse μ ξ link n).comap start hStart) μ ∧
    IndepFun (noise (n+1)) (fun ω => (ξ (n+1) ω,path ω)) μ := by
  let X (i : ℕ) (_ : ℝ≥0) := ξ i
  let lowerData (ω : Ω) := (ξ n ω,lowerRowsAt X 0 n ω)
  let lowerDrivers := driverPrefixAt noise n
  let upperDrivers := noise (n+1)
  let full (ω : Ω) := (lowerData ω,lowerDrivers ω)
  let top := ξ (n+1)
  let rev := adjacentInitialReverse μ ξ link n
  let lower := lowerRowsLink link n
  have hmLower : Measurable lowerData := (hξ n).prodMk (measurable_lowerRowsAt X (fun i _ => hξ i) 0 n)
  have hLowerDrivers : AEMeasurable lowerDrivers μ :=
    aemeasurable_driverPrefixAt μ noise n (fun i hi =>
      hNoise ⟨i,hi.trans_lt (hn.trans (Nat.lt_succ_self N))⟩)
  have hUpperDrivers : AEMeasurable upperDrivers μ := hNoise ⟨n+1,Nat.succ_lt_succ hn⟩
  have hBoth := indepFun_initial_subarray_driverPrefixAndNext μ X noise N n hn hInitInd
  have hSep := indepFun_driverPrefixAt_next μ noise N n hn hNoise hNoiseInd
  have hInitPair := initial_lowerRows_law μ X (fun i _ => hξ i) link N ν hInit
    (n+1) (Nat.succ_le_of_lt hn)
  let νTop := μ.map top
  have hGibbs : HasLaw (fun ω => (top ω,ξ n ω,lowerRowsAt X 0 n ω))
      (νTop ⊗ₘ (link n ⊗ₖ lower.comap
        (Prod.snd : Row (n+1) × Row n → Row n) measurable_snd)) μ :=
    ⟨((hξ (n+1)).prodMk hmLower).aemeasurable,hInitPair⟩
  have hfwd := initial_adjacent_hasCondDistrib μ X (fun i _ => hξ i) link n hInitPair
  have hfwd' : HasCondDistrib (start ∘ path) top (link n) μ := by
    have he : (fun ω => (top ω,ξ n ω)) =ᵐ[μ] fun ω => (top ω,start (path ω)) :=
      hStartEq.symm.mono fun _ hh => Prod.ext rfl hh
    exact ⟨hfwd.aemeasurable.congr he,(Measure.map_congr he).symm.trans hfwd.map_eq⟩
  have hReverse := hasCondDistrib_initial_top_given_lower_of_gibbs μ top (ξ n)
    (lowerRowsAt X 0 n) νTop (link n) lower hGibbs
  let first (p : (Row n × LowerRows Row n) × DriverPrefix Noise n) := p.1.1
  have hf : Measurable first := measurable_fst.fst
  have hReverse' : HasCondDistrib top full (rev.comap first hf) μ := by
    have h := hasCondDistrib_given_independent_noise μ lowerData top lowerDrivers
      _ hReverse hLowerDrivers (hBoth.comp measurable_id measurable_fst)
    simpa only [← Kernel.comap_comp_right,Function.comp_def,first,rev,adjacentInitialReverse,
      νTop,top] using h
  have hReversePath := hasCondDistrib_initial_label_of_path_factor μ full path top first hf
    read hRead start hStart hPath hStartEq.symm rev hReverse'
  have hFresh0 := indepFun_pair_left_of_indepFun_pair_right μ
    (fun ω => (lowerData ω,top ω)) lowerDrivers upperDrivers
    (hmLower.aemeasurable.prodMk (hξ (n+1)).aemeasurable) hLowerDrivers hUpperDrivers hBoth hSep
  let display (z : ((Row n × LowerRows Row n) × Row (n+1)) × DriverPrefix Noise n) :
      Row (n+1) × W := (z.1.2,read (z.1.1,z.2))
  have hDisplay : Measurable display := measurable_fst.snd.prodMk
    (hRead.comp (measurable_fst.fst.prodMk measurable_snd))
  have he : display ∘ (fun ω => ((lowerData ω,top ω),lowerDrivers ω)) =ᵐ[μ]
      fun ω => (top ω,path ω) := hPath.mono fun _ hh => Prod.ext rfl hh
  have hFresh : IndepFun upperDrivers (fun ω => (top ω,path ω)) μ :=
    ((hFresh0.comp hDisplay measurable_id).congr he EventuallyEq.rfl).symm
  exact ⟨hfwd',hReversePath,hFresh⟩

end InterlacingDiffusions.Multilevel
