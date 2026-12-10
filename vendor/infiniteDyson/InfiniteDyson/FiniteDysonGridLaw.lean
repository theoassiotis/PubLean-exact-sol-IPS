module

public import InfiniteDyson.FiniteDysonGaussianTransition
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Chronological finite-dimensional laws of the finite Dyson process.
The grid density is formed from the actual Gaussian Vandermonde transitions. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InfiniteDyson

theorem HasGaussianDysonTransitions.map_history_pair
    {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {n : ℕ} {Y : Time → Ω → StrictY n} (hY : Adapted F Y)
    (hK : HasGaussianDysonTransitions P F Y) {s t : Time} (hst : s ≤ t)
    {H : Ω → E} (hH : Measurable[F s] H) {f : E → StrictY n} (hf : Measurable f)
    (hs : Y s =ᵐ[P] f ∘ H) :
    P.map (fun ω => (H ω, Y t ω)) =
      P.map H ⊗ₘ (gaussianDyson n (t-s)).comap f hf := by
  let K := gaussianDyson n (t-s)
  let : IsMarkovKernel K := isMarkovKernel_gaussianDyson n (t-s)
  have hHm : Measurable H := hH.mono (F.le s) le_rfl
  have hYm (r : Time) : Measurable (Y r) := (hY r).mono (F.le r) le_rfl
  apply Measure.ext_prod
  intro A C hA hC
  rw [Measure.map_apply (hHm.prodMk (hYm t)) (hA.prod hC), Measure.compProd_apply_prod hA hC]
  have h := congrArg (fun μ : Measure (StrictY n) => μ C) (hK s t hst (H ⁻¹' A) (hH hA))
  change ((P.restrict (H ⁻¹' A)).map (Y t)) C = (K ∘ₘ (P.restrict (H ⁻¹' A)).map (Y s)) C at h
  rw [Measure.map_apply (hYm t) hC, Measure.restrict_apply (hYm t hC)] at h
  rw [show (fun ω => (H ω, Y t ω)) ⁻¹' (A ×ˢ C) = Y t ⁻¹' C ∩ H ⁻¹' A by
    ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff, and_comm]]
  rw [h, Measure.bind_apply hC (Kernel.aemeasurable _),
    lintegral_map (K.measurable_coe hC) (hYm s)]
  simp_rw [Kernel.comap_apply]
  rw [Measure.restrict_map hHm hA]
  let μ := P.restrict (H ⁻¹' A)
  change (∫⁻ a, K (Y s a) C ∂μ) = ∫⁻ a, K (f a) C ∂μ.map H
  have hmf : Measurable (fun a : E => K (f a) C) := (K.measurable_coe hC).comp hf
  rw [lintegral_map hmf hHm]
  apply lintegral_congr_ae
  exact (ae_restrict_of_ae hs).mono fun ω hω => congrArg (fun a => K a C) hω

/-- Chamber density with respect to the ordinary chamber Lebesgue measure. -/
def gaussianDysonChamberDensity {n : ℕ} (t : Time) (x y : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) x.val y.val) *
    (chamberVandermonde n y / chamberVandermonde n x)

theorem measurable_gaussianDysonChamberDensity {n : ℕ} (t : Time) :
    Measurable (uncurry (@gaussianDysonChamberDensity n t)) :=
  ((measurable_gaussian_determinant n t).comp
    (measurable_subtype_coe.prodMap measurable_subtype_coe)).ennreal_ofReal.mul
    (((measurable_chamberVandermonde n).comp measurable_snd).div
      ((measurable_chamberVandermonde n).comp measurable_fst))

theorem measurable_gaussianDysonChamberDensity_comp {E : Type*} [MeasurableSpace E]
    {n : ℕ} (t : Time) {f g : E → StrictY n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun e => gaussianDysonChamberDensity t (f e) (g e)) := by
  change Measurable (uncurry (@gaussianDysonChamberDensity n t) ∘ fun e => (f e, g e))
  exact (measurable_gaussianDysonChamberDensity t).comp (hf.prodMk hg)

theorem gaussianDyson_apply_withDensity {n : ℕ} {t : Time} (ht : t ≠ 0) (x : StrictY n) :
    gaussianDyson n t x = (chamberVolume n).withDensity (gaussianDysonChamberDensity t x) := by
  rw [gaussianDyson_eq_densityKernel n ht]
  exact densityKernel_apply _ (measurable_gaussianDysonChamberDensity t) x

/-- Last observation, with a specified value for the empty grid. -/
def finiteGridLast {E : Type*} (x : E) : (m : ℕ) → (Fin m → E) → E
  | 0, _ => x
  | m+1, y => y (Fin.last m)

theorem measurable_finiteGridLast {E : Type*} [MeasurableSpace E] (x : E) (m : ℕ) :
    Measurable (finiteGridLast x m) := by
  cases m with
  | zero => exact measurable_const
  | succ m => exact measurable_pi_apply (Fin.last m)

/-- Product of the actual positive-time transition densities, with unit
density on the empty grid. -/
def finiteGaussianDysonGridDensity {n : ℕ} (x : StrictY n) :
    (m : ℕ) → (Fin m → Time) → (Fin m → StrictY n) → ℝ≥0∞
  | 0, _, _ => 1
  | m+1, t, y => finiteGaussianDysonGridDensity x m (t ∘ Fin.castSucc) (y ∘ Fin.castSucc) *
      gaussianDysonChamberDensity (t (Fin.last m) - finiteGridLast 0 m (t ∘ Fin.castSucc))
        (finiteGridLast x m (y ∘ Fin.castSucc)) (y (Fin.last m))

theorem measurable_finiteGaussianDysonGridDensity {n : ℕ} (x : StrictY n)
    (m : ℕ) (t : Fin m → Time) : Measurable (finiteGaussianDysonGridDensity x m t) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hp : Measurable (fun y : Fin (m+1) → StrictY n => y ∘ Fin.castSucc) :=
      Measurable.of_eval fun j => measurable_pi_apply j.castSucc
    let v := t (Fin.last m) - finiteGridLast 0 m (t ∘ Fin.castSucc)
    change Measurable (fun y : Fin (m+1) → StrictY n =>
      finiteGaussianDysonGridDensity x m (t ∘ Fin.castSucc) (y ∘ Fin.castSucc) *
        gaussianDysonChamberDensity v (finiteGridLast x m (y ∘ Fin.castSucc)) (y (Fin.last m)))
    have hh₁ : Measurable (fun y : Fin (m+1) → StrictY n =>
        finiteGaussianDysonGridDensity x m (t ∘ Fin.castSucc) (y ∘ Fin.castSucc)) :=
      (ih (t ∘ Fin.castSucc)).comp hp
    have hh₂ : Measurable (fun y : Fin (m+1) → StrictY n =>
        gaussianDysonChamberDensity v (finiteGridLast x m (y ∘ Fin.castSucc)) (y (Fin.last m))) :=
      measurable_gaussianDysonChamberDensity_comp v ((measurable_finiteGridLast x m).comp hp)
        (measurable_pi_apply (Fin.last m))
    exact hh₁.mul hh₂

private def gridSnocEquiv (E : Type*) [MeasurableSpace E] (m : ℕ) :
    (Fin (m+1) → E) ≃ᵐ (Fin m → E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last m)).trans
    MeasurableEquiv.prodComm

private theorem gridSnocEquiv_apply (E : Type*) [MeasurableSpace E] (m : ℕ)
    (y : Fin (m+1) → E) : gridSnocEquiv E m y = (y ∘ Fin.castSucc, y (Fin.last m)) := by
  change (fun i => y ((Fin.last m).succAbove i), y (Fin.last m)) = _
  simp [Fin.succAbove_last, Function.comp_def]

private theorem measurePreserving_gridSnocEquiv {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (m : ℕ) :
    MeasurePreserving (gridSnocEquiv E m) (Measure.pi fun _ => ν)
      ((Measure.pi fun _ => ν).prod ν) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ => ν) (Fin.last m))

private theorem map_withDensity_preserving {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} (e : E ≃ᵐ G) (he : MeasurePreserving e μ ν)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA), withDensity_apply _ hA,
    ← he.map_eq, Measure.restrict_map e.measurable hA, lintegral_map hf e.measurable]
  rfl

/-- The joint law on a chronological grid of strictly positive times.
The initial strict row is deterministic on a single full-measure event. -/
theorem HasGaussianDysonTransitions.map_finiteGaussianDysonGrid
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (m : ℕ) (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ i, 0 < t i) :
    P.map (fun ω i => Y (t i) ω) =
      (Measure.pi (fun _ : Fin m => chamberVolume n)).withDensity
        (finiteGaussianDysonGridDensity x m t) := by
  induction m with
  | zero =>
    let empty : Fin 0 → StrictY n := fun i => i.elim0
    have h : (fun ω i => Y (t i) ω) = fun _ => empty := by
      funext ω i
      exact i.elim0
    rw [h, Measure.map_const, Measure.pi_of_empty _ empty]
    simp [finiteGaussianDysonGridDensity]
  | succ m ih =>
    let u := t ∘ Fin.castSucc
    let s := finiteGridLast 0 m u
    let v := t (Fin.last m)
    let H (ω : Ω) (i : Fin m) := Y (u i) ω
    let prev := finiteGridLast x m
    let vol := chamberVolume n
    let e := gridSnocEquiv (StrictY n) m
    have hlt : s < v := by
      cases m with
      | zero => exact hpos (Fin.last 0)
      | succ m => exact ht (Fin.castSucc_lt_last (Fin.last m))
    have hu : ∀ i, u i ≤ s := by
      intro i
      cases m with
      | zero => exact i.elim0
      | succ m => exact ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have hat : Measurable[F s] H := by
      let : MeasurableSpace Ω := F s
      exact Measurable.of_eval fun i => (hY (u i)).mono (F.mono (hu i)) le_rfl
    have hlast : Y s =ᵐ[P] prev ∘ H := by
      cases m with
      | zero => exact h0
      | succ m => exact EventuallyEq.rfl
    have hH : P.map H = (Measure.pi fun _ : Fin m => vol).withDensity
        (finiteGaussianDysonGridDensity x m u) :=
      ih u (ht.comp Fin.strictMono_castSucc) (fun i => hpos i.castSucc)
    have hm : Measurable (fun ω i => Y (t i) ω) :=
      Measurable.of_eval fun i => (hY (t i)).mono (F.le _) le_rfl
    have hp := hK.map_history_pair hY hlt.le hat (measurable_finiteGridLast x m) hlast
    have hde : (e ∘ fun ω i => Y (t i) ω) = fun ω => (H ω, Y v ω) := by
      funext ω
      exact gridSnocEquiv_apply _ _ _
    have hde' := (Measure.map_map e.measurable hm).trans (congrArg (Measure.map · P) hde)
    let g (past : Fin m → StrictY n) (z : StrictY n) := gaussianDysonChamberDensity (v-s) (prev past) z
    have hg : Measurable (uncurry g) :=
      measurable_gaussianDysonChamberDensity_comp (v-s)
        ((measurable_finiteGridLast x m).comp measurable_fst) measurable_snd
    let C : Kernel (Fin m → StrictY n) (StrictY n) := Kernel.const _ vol
    have hC : (gaussianDyson n (v-s)).comap prev (measurable_finiteGridLast x m) = C.withDensity g := by
      ext1 past
      rw [Kernel.comap_apply, Kernel.withDensity_apply _ hg, gaussianDyson_apply_withDensity (tsub_pos_of_lt hlt).ne']
      rfl
    let : IsMarkovKernel (gaussianDyson n (v-s)) := isMarkovKernel_gaussianDyson n (v-s)
    let : IsSFiniteKernel (C.withDensity g) := by rw [← hC]; infer_instance
    have hd := measurable_finiteGaussianDysonGridDensity x m u
    let d : ((Fin m → StrictY n) × StrictY n) → ℝ≥0∞ :=
      fun p => finiteGaussianDysonGridDensity x m u p.1 * g p.1 p.2
    have hd' : Measurable d := (hd.comp measurable_fst).mul hg
    have hmap := map_withDensity_preserving e (measurePreserving_gridSnocEquiv vol m) hd'
    have hgrid : d ∘ e = finiteGaussianDysonGridDensity x (m+1) t := by
      funext y
      change d (gridSnocEquiv _ _ y) = _
      rw [gridSnocEquiv_apply]
      rfl
    rw [hgrid] at hmap
    apply e.map_measurableEquiv_injective
    rw [hde', hp, hH, hC, Measure.withDensity_compProd_withDensity hd hg, hmap]
    rw [show C = Kernel.const (Fin m → StrictY n) vol from rfl, Measure.compProd_const]

end InfiniteDyson
