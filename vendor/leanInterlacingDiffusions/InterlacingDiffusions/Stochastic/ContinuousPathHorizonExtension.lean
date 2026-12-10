module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Extend consistent finite marginals on a sequence of standard Borel spaces. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Preorder Function
open scoped ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Consistent finite initial marginals on standard Borel spaces give a
probability law on the whole sequence. Conditioning each next coordinate
on the preceding tuple supplies the kernels for Ionescu–Tulcea. -/
theorem exists_measure_nat_of_consistent_marginals
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    [∀ n, Nonempty (X n)]
    (μ : ∀ n : ℕ, Measure (Π i : Finset.Iic n, X i))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, (μ (n+1)).map (frestrictLe₂ n.le_succ) = μ n) :
    ∃ ν : Measure (Π n, X n), IsProbabilityMeasure ν ∧
      ∀ n, ν.map (frestrictLe n) = μ n := by
  let last (n : ℕ) (x : Π i : Finset.Iic (n+1), X i) : X (n+1) :=
    x ⟨n+1,Finset.mem_Iic.2 le_rfl⟩
  let κ (n : ℕ) : Kernel (Π i : Finset.Iic n, X i) (X (n+1)) :=
    condDistrib (last n) (frestrictLe₂ n.le_succ) (μ (n+1))
  letI (n : ℕ) : IsMarkovKernel (κ n) := by dsimp [κ]; infer_instance
  have hStep (n : ℕ) : Kernel.partialTraj κ n (n+1) ∘ₘ μ n = μ (n+1) := by
    let e : ((Π i : Finset.Iic n, X i) × (Π i : Finset.Ioc n (n+1), X i)) ≃ᵐ
        (Π i : Finset.Iic (n+1), X i) :=
      MeasurableEquiv.IicProdIoc n.le_succ
    let p := MeasurableEquiv.piSingleton (X := X) n
    let r (x : Π i : Finset.Iic (n+1), X i) := (frestrictLe₂ n.le_succ x,last n x)
    have hr : Measurable r := (measurable_frestrictLe₂ _).prodMk (measurable_pi_apply _)
    have hComp : e ∘ (Prod.map id p) ∘ r = id := by
      funext x
      have hx : (Prod.map id p) (r x) = e.symm x := by
        apply Prod.ext
        · rfl
        · change p (last n x) = Finset.restrict₂ Finset.Ioc_subset_Iic_self x
          apply p.symm.injective
          rw [p.symm_apply_apply]
          rfl
      change e (Prod.map id p (r x)) = x
      rw [hx,e.apply_symm_apply]
    have hCD : μ n ⊗ₘ κ n = (μ (n+1)).map r := by
      rw [← hμ n]
      exact compProd_map_condDistrib (measurable_frestrictLe₂ _).aemeasurable
        (measurable_pi_apply _).aemeasurable
    calc
      Kernel.partialTraj κ n (n+1) ∘ₘ μ n =
          (μ n ⊗ₘ (κ n).map p).map e := by
        rw [Kernel.partialTraj_succ_self,Measure.compProd_eq_comp_prod]
        exact (Measure.map_comp (μ n) (Kernel.id ×ₖ (κ n).map p) e.measurable).symm
      _ = ((μ n ⊗ₘ κ n).map (Prod.map id p)).map e := by
        rw [Measure.compProd_map p.measurable]
      _ = μ (n+1) := by
        rw [hCD,Measure.map_map (measurable_id.prodMap p.measurable) hr,
          Measure.map_map e.measurable ((measurable_id.prodMap p.measurable).comp hr),
          hComp,Measure.map_id]
  let ν := Kernel.traj κ 0 ∘ₘ μ 0
  refine ⟨ν,by dsimp [ν]; infer_instance,?_⟩
  intro n
  rw [show ν = Kernel.traj κ 0 ∘ₘ μ 0 from rfl,
    Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe]
  induction n with
  | zero => rw [Kernel.partialTraj_self,Measure.id_comp]
  | succ n ih =>
    rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),← Measure.comp_assoc,ih,hStep]

end InterlacingDiffusions.Stochastic
