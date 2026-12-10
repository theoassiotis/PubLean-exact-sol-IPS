module

public import InterlacingDiffusions.Kernel.MultilevelLinkProduct

/-! Row-by-row physical readout of the exact array law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

variable {Ω : Type*} [MeasurableSpace Ω]
  {Row Physical : ℕ → Type*}
  [∀ n, MeasurableSpace (Row n)] [∀ n, MeasurableSpace (Physical n)]

/-- Read the physical coordinates of each lower row in the original
descending order of the Gibbs product. -/
def mapLowerRows (read : ∀ n, Row n → Physical n) :
    ∀ n, LowerRows Row n → LowerRows Physical n
  | 0 => fun _ => PUnit.unit
  | n+1 => fun q => (read n q.1,mapLowerRows read n q.2)

theorem measurable_mapLowerRows (read : ∀ n, Row n → Physical n) (hRead : ∀ n, Measurable (read n)) :
    ∀ n, Measurable (mapLowerRows read n)
  | 0 => measurable_const
  | n+1 => ((hRead n).comp measurable_fst).prodMk ((measurable_mapLowerRows read hRead n).comp measurable_snd)

/-- Read the physical top and all lower rows of an array with top index n. -/
def mapRowArray (read : ∀ n, Row n → Physical n) (n : ℕ) :
    Row n × LowerRows Row n → Physical n × LowerRows Physical n :=
  Prod.map (read n) (mapLowerRows read n)

theorem measurable_mapRowArray (read : ∀ n, Row n → Physical n) (hRead : ∀ n, Measurable (read n))
    (n : ℕ) : Measurable (mapRowArray read n) :=
  (hRead n).prodMap (measurable_mapLowerRows read hRead n)

omit [MeasurableSpace Ω] [∀ n, MeasurableSpace (Row n)] [∀ n, MeasurableSpace (Physical n)] in
theorem mapLowerRows_lowerRowsAt (read : ∀ n, Row n → Physical n)
    (X : ∀ n, ℝ≥0 → Ω → Row n) (t : ℝ≥0) (ω : Ω) :
    ∀ n, mapLowerRows read n (lowerRowsAt X t n ω) =
      lowerRowsAt (fun i u v => read i (X i u v)) t n ω
  | 0 => rfl
  | n+1 => Prod.ext rfl (mapLowerRows_lowerRowsAt read X t ω n)

omit [∀ n, MeasurableSpace (Physical n)] in
private theorem ae_lowerRowsAt_eq {μ : Measure Ω}
    {X Y : ∀ n, ℝ≥0 → Ω → Physical n} (t : ℝ≥0) (N : ℕ)
    (h : ∀ n < N, X n t =ᵐ[μ] Y n t) :
    lowerRowsAt X t N =ᵐ[μ] lowerRowsAt Y t N := by
  induction N with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have hTail := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n)))
    exact (h n (Nat.lt_succ_self n)).prodMk hTail

/-- The exact law of the physical array at a deterministic time is the
row-by-row pushforward of the chamber array law. A common all-time
interior condition on the physical top row is unnecessary. -/
theorem map_physical_array_eq_of_row_readouts
    (μ : Measure Ω) (N : ℕ) (t : ℝ≥0)
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n u, Measurable (X n u))
    (Y : ∀ n, ℝ≥0 → Ω → Physical n)
    (read : ∀ n, Row n → Physical n) (hRead : ∀ n, Measurable (read n))
    (hPhysical : ∀ n ≤ N, read n ∘ X n t =ᵐ[μ] Y n t)
    {ν : Measure (Row N × LowerRows Row N)}
    (hLaw : μ.map (fun ω => (X N t ω,lowerRowsAt X t N ω)) = ν) :
    μ.map (fun ω => (Y N t ω,lowerRowsAt Y t N ω)) = ν.map (mapRowArray read N) := by
  let X' (n : ℕ) (s : ℝ≥0) := read n ∘ X n s
  have he : (mapRowArray read N ∘ fun ω => (X N t ω,lowerRowsAt X t N ω)) =ᵐ[μ]
      fun ω => (Y N t ω,lowerRowsAt Y t N ω) := by
    filter_upwards [hPhysical N le_rfl,ae_lowerRowsAt_eq (X := X') (Y := Y) t N
      (fun n hn => hPhysical n hn.le)] with ω ht hl
    exact Prod.ext ht ((mapLowerRows_lowerRowsAt read X t ω N).trans hl)
  calc
    _ = μ.map (mapRowArray read N ∘ fun ω => (X N t ω,lowerRowsAt X t N ω)) :=
      (Measure.map_congr he).symm
    _ = (μ.map (fun ω => (X N t ω,lowerRowsAt X t N ω))).map (mapRowArray read N) :=
      (Measure.map_map (measurable_mapRowArray read hRead N)
        ((hX N t).prodMk (measurable_lowerRowsAt X hX t N))).symm
    _ = _ := by rw [hLaw]

end InterlacingDiffusions.Multilevel
