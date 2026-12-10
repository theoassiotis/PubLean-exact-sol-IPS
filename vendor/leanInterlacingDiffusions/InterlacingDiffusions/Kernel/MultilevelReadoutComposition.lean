module

public import InterlacingDiffusions.Kernel.MultilevelGibbsInduction
public import Mathlib.Probability.Independence.InfinitePi

/-! Measurable composition of the causal maps for the rows of an array.
Row zero is the one-particle row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

universe u v

/-- Drivers of rows zero through `n`, listed from the highest to the lowest. -/
def DriverPrefix (Noise : ℕ → Type v) : ℕ → Type v
  | 0 => Noise 0
  | n+1 => Noise (n+1) × DriverPrefix Noise n

instance driverPrefixMeasurableSpace (Noise : ℕ → Type v) [∀ n, MeasurableSpace (Noise n)] :
    ∀ n, MeasurableSpace (DriverPrefix Noise n)
  | 0 => inferInstanceAs (MeasurableSpace (Noise 0))
  | n+1 => @Prod.instMeasurableSpace (Noise (n+1)) (DriverPrefix Noise n) _
      (driverPrefixMeasurableSpace Noise n)

variable {Ω : Type*} [MeasurableSpace Ω]
variable {Row : ℕ → Type u} [∀ n, MeasurableSpace (Row n)]
variable {Noise : ℕ → Type v} [∀ n, MeasurableSpace (Noise n)]

/-- Read the original drivers of the rows through `n`. -/
def driverPrefixAt (noise : ∀ n, Ω → Noise n) : ∀ n, Ω → DriverPrefix Noise n
  | 0 => noise 0
  | n+1 => fun ω => (noise (n+1) ω,driverPrefixAt noise n ω)

theorem aemeasurable_driverPrefixAt (μ : Measure Ω) (noise : ∀ n, Ω → Noise n) :
    ∀ n, (∀ i ≤ n, AEMeasurable (noise i) μ) → AEMeasurable (driverPrefixAt noise n) μ
  | 0, hNoise => hNoise 0 le_rfl
  | n+1, hNoise => (hNoise (n+1) le_rfl).prodMk
      (aemeasurable_driverPrefixAt μ noise n (fun i hi => hNoise i (Nat.le_trans hi (Nat.le_succ n))))

/-- The bottom row uses its own initial state and drivers. Each next row
uses those inputs and the history of the row immediately below. -/
structure RowCausalMaps (μ : Measure Ω) (X : ∀ n, ℝ≥0 → Ω → Row n)
    (noise : ∀ n, Ω → Noise n) (t : ℝ≥0) (N : ℕ) where
  bottom : Row 0 × Noise 0 → (Iic t → Row 0)
  bottom_measurable : Measurable bottom
  bottom_eq : (fun ω => bottom (X 0 0 ω,noise 0 ω)) =ᵐ[μ] rowHistory X t 0
  upper : ∀ n < N, (Iic t → Row n) × (Row (n+1) × Noise (n+1)) → (Iic t → Row (n+1))
  upper_measurable : ∀ n hn, Measurable (upper n hn)
  upper_eq : ∀ n hn, (fun ω => upper n hn (rowHistory X t n ω,X (n+1) 0 ω,noise (n+1) ω)) =ᵐ[μ]
    rowHistory X t (n+1)

namespace RowCausalMaps

variable {μ : Measure Ω} {X : ∀ n, ℝ≥0 → Ω → Row n} {noise : ∀ n, Ω → Noise n}
  {t : ℝ≥0} {N : ℕ} (C : RowCausalMaps μ X noise t N)

/-- Recursively recover the top history of a lower array and the current
values of every row below it, from the original initial data and drivers. -/
def lowerReadout : ∀ n, n ≤ N →
    (Row n × LowerRows Row n) × DriverPrefix Noise n → (Iic t → Row n) × LowerRows Row n
  | 0, _, input => (C.bottom (input.1.1,input.2),PUnit.unit)
  | n+1, hn, input =>
    let previous := lowerReadout n (Nat.le_trans (Nat.le_succ n) hn) (input.1.2,input.2.2)
    (C.upper n (Nat.lt_of_succ_le hn) (previous.1,input.1.1,input.2.1),
      previous.1 ⟨t,le_rfl⟩,previous.2)

theorem lowerReadout_measurable : ∀ n (hn : n ≤ N), Measurable (C.lowerReadout n hn)
  | 0, _ => (C.bottom_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_const
  | n+1, hn => by
    let pick (input : (Row (n+1) × LowerRows Row (n+1)) × DriverPrefix Noise (n+1)) :
        (Row n × LowerRows Row n) × DriverPrefix Noise n := (input.1.2,input.2.2)
    have hPick : Measurable pick := measurable_fst.snd.prodMk measurable_snd.snd
    have hPrev := (lowerReadout_measurable n (Nat.le_trans (Nat.le_succ n) hn)).comp hPick
    have hTop := (C.upper_measurable n (Nat.lt_of_succ_le hn)).comp
      (hPrev.fst.prodMk (measurable_fst.fst.prodMk measurable_snd.fst))
    have hAt := (measurable_pi_apply ⟨t,le_rfl⟩).comp hPrev.fst
    exact hTop.prodMk (hAt.prodMk hPrev.snd)

theorem lowerReadout_eq : ∀ n (hn : n ≤ N),
    (fun ω => C.lowerReadout n hn ((X n 0 ω,lowerRowsAt X 0 n ω),driverPrefixAt noise n ω)) =ᵐ[μ]
      fun ω => (rowHistory X t n ω,lowerRowsAt X t n ω)
  | 0, _ => C.bottom_eq.mono fun _ h => Prod.ext h rfl
  | n+1, hn => by
    filter_upwards [lowerReadout_eq n (Nat.le_trans (Nat.le_succ n) hn),
      C.upper_eq n (Nat.lt_of_succ_le hn)] with ω hPrev hTop
    let previous := C.lowerReadout n (Nat.le_trans (Nat.le_succ n) hn)
      ((X n 0 ω,lowerRowsAt X 0 n ω),driverPrefixAt noise n ω)
    change (C.upper n (Nat.lt_of_succ_le hn) (previous.1,X (n+1) 0 ω,noise (n+1) ω),
      previous.1 ⟨t,le_rfl⟩,previous.2) = _
    rw [show previous = (rowHistory X t n ω,lowerRowsAt X t n ω) from hPrev]
    exact Prod.ext hTop rfl

/-- The causal inputs for a Gibbs induction step are obtained from the
bottom and individual upper-row equations. -/
def toRowPrefixReadout (n : ℕ) (hn : n < N) :
    RowPrefixReadout μ X t n (driverPrefixAt noise n) (noise (n+1)) where
  lower := C.lowerReadout n hn.le
  lower_measurable := C.lowerReadout_measurable n hn.le
  lower_eq := C.lowerReadout_eq n hn.le
  upper := C.upper n hn
  upper_measurable := C.upper_measurable n hn
  upper_eq := C.upper_eq n hn

end RowCausalMaps

/-- Pack the finite indexed drivers in the same order as `driverPrefixAt`. -/
def packDriverPrefix : ∀ n, (∀ i : Fin (n+1), Noise i.val) → DriverPrefix Noise n
  | 0, z => z 0
  | n+1, z => (z (Fin.last (n+1)),packDriverPrefix n (fun i => z i.castSucc))

theorem measurable_packDriverPrefix : ∀ n, Measurable (packDriverPrefix (Noise := Noise) n)
  | 0 => measurable_pi_apply 0
  | n+1 => (measurable_pi_apply (Fin.last (n+1))).prodMk
      ((measurable_packDriverPrefix n).comp (Measurable.of_eval fun i => measurable_pi_apply i.castSucc))

omit [MeasurableSpace Ω] [∀ n, MeasurableSpace (Noise n)] in
theorem packDriverPrefix_eq (noise : ∀ n, Ω → Noise n) (ω : Ω) : ∀ n,
    packDriverPrefix n (fun i => noise i.val ω) = driverPrefixAt noise n ω
  | 0 => rfl
  | n+1 => by
      change (noise (n+1) ω,packDriverPrefix n (fun i => noise i.val ω)) =
        (noise (n+1) ω,driverPrefixAt noise n ω)
      rw [packDriverPrefix_eq noise ω n]

/-- Drop the top rows of an initial array while preserving all lower rows. -/
def restrictRowArray (n : ℕ) : ∀ N, n ≤ N → (Row N × LowerRows Row N) → Row n × LowerRows Row n
  | 0, hn => by
      have he : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      exact id
  | N+1, hn =>
    if h : n ≤ N then fun z => restrictRowArray n N h z.2
    else by
      have he : n = N+1 := le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge h))
      subst n
      exact id

theorem measurable_restrictRowArray (n : ℕ) : ∀ N (hn : n ≤ N),
    Measurable (restrictRowArray (Row := Row) n N hn)
  | 0, hn => by
      have he : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      exact measurable_id
  | N+1, hn => by
      by_cases h : n ≤ N
      · rw [restrictRowArray,dite_eq_left h]
        exact (measurable_restrictRowArray n N h).comp measurable_snd
      · have he : n = N+1 := le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge h))
        subst n
        rw [restrictRowArray,dite_eq_right h]
        exact measurable_id

omit [MeasurableSpace Ω] [∀ n, MeasurableSpace (Row n)] in
theorem restrictRowArray_eq (X : ∀ n, ℝ≥0 → Ω → Row n) (t : ℝ≥0) (ω : Ω) (n : ℕ) :
    ∀ N (hn : n ≤ N), restrictRowArray n N hn (X N t ω,lowerRowsAt X t N ω) =
      (X n t ω,lowerRowsAt X t n ω)
  | 0, hn => by
      have he : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      rfl
  | N+1, hn => by
      by_cases h : n ≤ N
      · rw [restrictRowArray,dite_eq_left h]
        exact restrictRowArray_eq X t ω n N h
      · have he : n = N+1 := le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge h))
        subst n
        rw [restrictRowArray,dite_eq_right h]
        rfl

/-- The lower block and the next driver are independent, as measurable
readouts of disjoint parts of the finite independent driver array. -/
theorem indepFun_driverPrefixAt_next
    (μ : Measure Ω) (noise : ∀ n, Ω → Noise n) (N n : ℕ) (hn : n < N)
    (hNoise : ∀ i : Fin (N+1), AEMeasurable (noise i.val) μ)
    (hInd : iIndepFun (fun (i : Fin (N+1)) => noise i.val) μ) :
    IndepFun (driverPrefixAt noise n) (noise (n+1)) μ := by
  classical
  let S := (Finset.univ : Finset (Fin (N+1))).filter (fun i => i.val ≤ n)
  let j : Fin (N+1) := ⟨n+1,Nat.succ_lt_succ hn⟩
  let T : Finset (Fin (N+1)) := {j}
  have hDisjoint : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he : i = j := Finset.mem_singleton.mp hj
    subst i
    exact Nat.not_succ_le_self n (Finset.mem_filter.mp hi).2
  let e (i : Fin (n+1)) : S :=
    ⟨i.castLE (Nat.succ_le_succ hn.le),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Nat.le_of_lt_succ i.isLt⟩⟩
  let readLower (z : ∀ i : S, Noise i.val.val) := packDriverPrefix n (fun i => z (e i))
  have hReadLower : Measurable readLower := (measurable_packDriverPrefix n).comp
    (Measurable.of_eval fun i => measurable_pi_apply (e i))
  let readUpper (z : ∀ i : T, Noise i.val.val) := z ⟨j,Finset.mem_singleton_self j⟩
  have hReadUpper : Measurable readUpper := measurable_pi_apply _
  have h := (iIndepFun.indepFun_finset₀ S T hDisjoint hInd hNoise).comp hReadLower hReadUpper
  have hLo : readLower ∘ (fun ω (i : S) => noise i.val.val ω) = driverPrefixAt noise n :=
    funext fun ω => packDriverPrefix_eq noise ω n
  have hUp : readUpper ∘ (fun ω (i : T) => noise i.val.val ω) = noise (n+1) := rfl
  rwa [hLo,hUp] at h

/-- The lower initial array together with the next row's initial state
is independent of the lower and next driver blocks. -/
theorem indepFun_initial_subarray_driverPrefixAndNext
    (μ : Measure Ω) (X : ∀ n, ℝ≥0 → Ω → Row n) (noise : ∀ n, Ω → Noise n)
    (N n : ℕ) (hn : n < N)
    (hInd : IndepFun (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω))
      (fun ω (i : Fin (N+1)) => noise i.val ω) μ) :
    IndepFun (fun ω => ((X n 0 ω,lowerRowsAt X 0 n ω),X (n+1) 0 ω))
      (fun ω => (driverPrefixAt noise n ω,noise (n+1) ω)) μ := by
  let first (z : Row N × LowerRows Row N) :=
    (restrictRowArray n N hn.le z,(restrictRowArray (n+1) N (Nat.succ_le_of_lt hn) z).1)
  have hFirst : Measurable first := (measurable_restrictRowArray n N hn.le).prodMk
    (measurable_restrictRowArray (n+1) N (Nat.succ_le_of_lt hn)).fst
  let second (z : ∀ i : Fin (N+1), Noise i.val) :=
    (packDriverPrefix n (fun i => z (i.castLE (Nat.succ_le_succ hn.le))),z ⟨n+1,Nat.succ_lt_succ hn⟩)
  have hSecond : Measurable second := ((measurable_packDriverPrefix n).comp
    (Measurable.of_eval fun i => measurable_pi_apply (i.castLE (Nat.succ_le_succ hn.le)))).prodMk
      (measurable_pi_apply (⟨n+1,Nat.succ_lt_succ hn⟩ : Fin (N+1)))
  have h := hInd.comp hFirst hSecond
  have hFirstEq : (first ∘ fun ω => (X N 0 ω,lowerRowsAt X 0 N ω)) =
      fun ω => ((X n 0 ω,lowerRowsAt X 0 n ω),X (n+1) 0 ω) := by
    funext ω
    exact Prod.ext (restrictRowArray_eq X 0 ω n N hn.le)
      (congrArg Prod.fst (restrictRowArray_eq X 0 ω (n+1) N (Nat.succ_le_of_lt hn)))
  have hSecondEq : (second ∘ fun ω (i : Fin (N+1)) => noise i.val ω) =
      fun ω => (driverPrefixAt noise n ω,noise (n+1) ω) :=
    funext fun ω => Prod.ext (packDriverPrefix_eq noise ω n) rfl
  rwa [hFirstEq,hSecondEq] at h

/-- The complete lower posterior follows from the local causal maps, the
initial Gibbs law, the finite driver array, and the adjacent posteriors. -/
theorem lowerRows_hasCondDistrib_of_gibbs_and_rowCausalMaps
    [∀ n, StandardBorelSpace (Row n)] [∀ n, Nonempty (Row n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n r, Measurable (X n r))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (noise : ∀ n, Ω → Noise n) (C : RowCausalMaps μ X noise t N)
    (hNoise : ∀ i : Fin (N+1), AEMeasurable (noise i.val) μ)
    (hNoiseInd : iIndepFun (fun (i : Fin (N+1)) => noise i.val) μ)
    (hInitInd : IndepFun (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω))
      (fun ω (i : Fin (N+1)) => noise i.val ω) μ)
    (hNext : ∀ n < N, HasCondDistrib (X n t) (rowHistory X t (n+1))
      ((link n).comap (fun p : Iic t → Row (n+1) => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    HasCondDistrib (lowerRowsAt X t N) (rowHistory X t N)
      ((lowerRowsLink link N).comap (fun p : Iic t → Row N => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  apply lowerRows_hasCondDistrib_of_gibbs_and_causal_rows μ X hX link t N ν hInit
    (fun n => DriverPrefix Noise n) (fun n => Noise (n+1)) (driverPrefixAt noise) (fun n => noise (n+1))
  · intro n hn
    exact aemeasurable_driverPrefixAt μ noise n (fun i hi => hNoise ⟨i,hi.trans_lt (hn.trans (Nat.lt_succ_self N))⟩)
  · intro n hn
    exact hNoise ⟨n+1,Nat.succ_lt_succ hn⟩
  · intro n hn
    exact indepFun_initial_subarray_driverPrefixAndNext μ X noise N n hn hInitInd
  · intro n hn
    exact indepFun_driverPrefixAt_next μ noise N n hn hNoise hNoiseInd
  · exact C.toRowPrefixReadout
  · exact hNext

/-- Independent coordinate paths grouped into their finite spatial rows
remain mutually independent as row-driver paths. -/
theorem iIndepFun_groupedDriverCoordinates
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
    {V : (i : ι) → J i → Type*} [∀ i j, MeasurableSpace (V i j)]
    (μ : Measure Ω) (driver : ∀ i j, Ω → V i j)
    (hDriver : ∀ i j, AEMeasurable (driver i j) μ)
    (hInd : iIndepFun (fun p : Sigma J => driver p.1 p.2) μ) :
    iIndepFun (fun i ω (j : J i) => driver i j ω) μ := by
  let _ : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let _ : ∀ i j, IsProbabilityMeasure (μ.map (driver i j)) := fun i j =>
    (Measure.isProbabilityMeasure_map_iff (hDriver i j)).2 inferInstance
  have hFlat : AEMeasurable (fun ω (p : Sigma J) => driver p.1 p.2 ω) μ :=
    AEMeasurable.of_eval fun p => hDriver p.1 p.2
  have hRows : AEMeasurable (fun ω i j => driver i j ω) μ :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => hDriver i j
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀ hRows).2
  let e := MeasurableEquiv.piCurry V
  calc
    _ = (μ.map (fun ω (p : Sigma J) => driver p.1 p.2 ω)).map e :=
      (AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hFlat).symm
    _ = (Measure.infinitePi (fun p : Sigma J => μ.map (driver p.1 p.2))).map e :=
      congrArg (Measure.map e) (hInd.map_fun_eq_infinitePi_map₀ hFlat)
    _ = Measure.infinitePi (fun i => Measure.infinitePi fun j => μ.map (driver i j)) :=
      Measure.infinitePi_map_piCurry (fun i j => μ.map (driver i j))
    _ = _ := by
      congrm Measure.infinitePi (fun i => ?_)
      have hi : iIndepFun (driver i) μ := hInd.precomp
        (g := fun j : J i => (⟨i,j⟩ : Sigma J)) (sigma_mk_injective (i := i))
      exact (hi.map_fun_eq_infinitePi_map₀ (AEMeasurable.of_eval fun j => hDriver i j)).symm

/-- The original Brownian drivers of row `n`, indexed by the `n+1`
particles and observed only through the selected time. -/
def rowDriverHistory (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ)
    (ω : Ω) (s : Iic t) (j : Fin (n+1)) : ℝ := B n j s.val ω

/-- Read the finite row-driver histories from the complete array of
independent coordinate paths, keeping their independence from the
original initial data. -/
theorem rowDriverHistories_contract
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Ω) (initial : Ω → Z)
    (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ)
    (hB : ∀ (i : Fin (N+1)) (j : Fin (i.val+1)), AEMeasurable (fun ω s => B i.val j s ω) μ)
    (hInd : iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) ω s => B p.1.val p.2 s ω) μ)
    (hInit : IndepFun initial (fun ω (p : Σ i : Fin (N+1), Fin (i.val+1)) =>
      fun s => B p.1.val p.2 s ω) μ) :
    (∀ i : Fin (N+1), AEMeasurable (rowDriverHistory B t i.val) μ) ∧
      iIndepFun (fun (i : Fin (N+1)) => rowDriverHistory B t i.val) μ ∧
      IndepFun initial (fun ω (i : Fin (N+1)) => rowDriverHistory B t i.val ω) μ := by
  let J (i : Fin (N+1)) := Fin (i.val+1)
  let read (i : Fin (N+1)) (z : J i → ℝ≥0 → ℝ) (s : Iic t) (j : J i) := z j s.val
  have hr (i : Fin (N+1)) : Measurable (read i) := by
    apply Measurable.of_eval
    intro s
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply s.val).comp (measurable_pi_apply j)
  have hRows := iIndepFun_groupedDriverCoordinates (J := J) μ
    (fun i j ω s => B i.val j s ω) hB hInd
  let readAll (z : ∀ _ : Sigma J, ℝ≥0 → ℝ) (i : Fin (N+1)) := read i (fun j => z ⟨i,j⟩)
  have hReadAll : Measurable readAll := Measurable.of_eval fun i => (hr i).comp
    (Measurable.of_eval fun j => measurable_pi_apply (⟨i,j⟩ : Sigma J))
  exact ⟨fun i => (hr i).comp_aemeasurable (AEMeasurable.of_eval (hB i)),
    hRows.comp read hr,hInit.comp measurable_id hReadAll⟩

end InterlacingDiffusions.Multilevel
