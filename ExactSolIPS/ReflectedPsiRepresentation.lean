module

public import ExactSolIPS.LeftPrimitiveFubini

@[expose] public section

open MeasureTheory Polynomial Filter Set
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Equality on the state interval suffices for left integration; no extension
of an interior scalar-kernel identity to the whole real line is required. -/
theorem leftIntegral_congr_on (I : Interval) {f g : ℝ → ℝ}
    (hfg : EqOn f g I.carrier) (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    leftIntegral I m f y = leftIntegral I m g y := by
  by_cases hm : m = 0
  · simpa [leftIntegral, hm] using hfg hy
  · simp only [leftIntegral, ite_eq_right hm]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem I.isOpen_carrier.measurableSet] with z hz
    rw [hfg hz]

theorem leftIntegral_const_mul (I : Interval) (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    leftIntegral I m (fun z => a * f z) y = a * leftIntegral I m f y := by
  by_cases hm : m = 0
  · simp [leftIntegral, hm]
  · simp only [leftIntegral, ite_eq_right hm]
    simp_rw [show ∀ z, leftIntegralKernel m y z * (a * f z) =
      a * (leftIntegralKernel m y z * f z) from fun z => by ring]
    exact integral_const_mul a _

/-- Propagation of one scalar convolution identity through any number of
additional left integrations. The Fubini inputs have already been proved from
polynomial absolute moments in `LeftPrimitiveFubini`. -/
theorem leftIntegral_propagate_identity (I : Interval) (f g : ℝ → ℝ)
    (hf : LeftPrimitiveFubini I f) (hg : LeftPrimitiveFubini I g)
    (b : ℕ) (a : ℝ) (hbase : EqOn (leftIntegral I b f) (fun y => a * g y) I.carrier)
    (m : ℕ) :
    EqOn (leftIntegral I (m + b) f) (fun y => a * leftIntegral I m g y) I.carrier := by
  induction m with
  | zero => simpa [leftIntegral] using hbase
  | succ m ih =>
    intro y hy
    have horder : m + 1 + b = (m + b) + 1 := by omega
    rw [horder, hf.composition (m + b) y hy,
      leftIntegral_congr_on I ih 1 y hy, leftIntegral_const_mul,
      ← hg.composition m y hy]

/-- Start derivatives of the actual level kernel, with the derivative order
kept separate from the one-based level. -/
def levelStartDerivative {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (j m : ℕ) (t x y : ℝ) : ℝ :=
  iteratedDeriv m (fun u : ℝ => levelDensity p j t u y) x

/-- The exact differentiated one-step form of (42). It follows from (42) and
the start-derivative / left-integral exchange (39). No array marginal, Ψ
representation, or correlation-kernel conclusion is included in this input. -/
def ReflectedAdjacentDerivativeConvolution {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ (j m : ℕ), 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    ∀ y ∈ I.carrier,
    leftIntegral I 1 (levelStartDerivative p (j + 1) (m + 1) t x) y =
      -Real.exp (t * C₀.c N j) * levelStartDerivative p j m t x y

/-- Literally the neighboring-level identity (42), with the source's sign and
exponential normalization. This is a remaining diffusion-semigroup theorem. -/
def ReflectedAdjacentKernelIdentity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    ∀ y ∈ I.carrier,
    levelDensity p j t x y = -Real.exp (-(t * C₀.c N j)) *
      leftIntegral I 1 (levelStartDerivative p (j + 1) 1 t x) y

/-- The exact exchange (39) needed to differentiate (42): the first starting
derivative is already inside the one-fold left integral. Only that one-fold
exchange is needed, independently of the eventual number of crossed levels. -/
def ReflectedLeftIntegralDerivativeExchange {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ (j m : ℕ), 1 ≤ j → j ≤ N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    ∀ y ∈ I.carrier,
    leftIntegral I 1 (levelStartDerivative p j (m + 1) t x) y =
      iteratedDeriv m (fun u : ℝ =>
        leftIntegral I 1 (levelStartDerivative p j 1 t u) y) x

/-- Differentiating (42) uses only its local interior validity and the named
exchange. It does not need an equality between arbitrary extensions outside I. -/
theorem reflectedAdjacentDerivativeConvolution_of_identity
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hExchange : ReflectedLeftIntegralDerivativeExchange p) :
    ReflectedAdjacentDerivativeConvolution p := by
  intro j m hj hjN t ht x hx y hy
  rw [hExchange (j + 1) m (by omega) (by omega) t ht x hx y hy]
  have hscalar : -Real.exp (t * C₀.c N j) * -Real.exp (-(t * C₀.c N j)) = 1 := by
    rw [neg_mul_neg, ← Real.exp_add]
    simp
  have he : (fun u : ℝ => leftIntegral I 1 (levelStartDerivative p (j + 1) 1 t u) y)
      =ᶠ[𝓝 x] fun u => -Real.exp (t * C₀.c N j) * levelDensity p j t u y := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    rw [hAdjacent j hj hjN t ht u hu y hy, ← mul_assoc, hscalar, one_mul]
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  rfl

/-- Precisely the tail estimates needed below for the differentiated kernels.
Interior continuity is stated explicitly; polynomial absolute moments are
not consequences of `ScalarTransitions.smooth` alone. -/
def ReflectedStartDerivativeBounds {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ (j m : ℕ), 1 ≤ j → j ≤ N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    PolynomialWeightIntegrable I (levelStartDerivative p j m t x) ∧
      ContinuousOn (levelStartDerivative p j m t x) I.carrier

/-- The genuine cutoff integrand occurring in the one-fold left primitive.
The cutoff is essential: polynomial test-function exchange alone does not
provide this exchange. -/
def leftIntegralWeightedStartDerivative {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (j m : ℕ) (t y x z : ℝ) : ℝ :=
  leftIntegralKernel 1 y z * levelStartDerivative p j m t x z

/-- A sufficient local dominated-differentiation hypothesis for (39), stated
for the actual cutoff integrands. The pointwise derivative and its common
integrable bound are explicit; no derivative-of-integral conclusion occurs
in this structure. -/
structure ReflectedLeftIntegralLocalDomination {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop where
  measurable : ∀ (j m : ℕ), 1 ≤ j → j ≤ N → ∀ t : ℝ, 0 < t →
    ∀ x ∈ I.carrier, ∀ y ∈ I.carrier,
    AEStronglyMeasurable (leftIntegralWeightedStartDerivative p j m t y x)
      (volume.restrict I.carrier)
  dominated_derivative : ∀ (j m : ℕ), 1 ≤ j → j ≤ N → ∀ t : ℝ, 0 < t →
    ∀ x ∈ I.carrier, ∀ y ∈ I.carrier,
    ∃ s : Set ℝ, s ∈ 𝓝 x ∧ s ⊆ I.carrier ∧
      ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict I.carrier) ∧
        (∀ᵐ z ∂volume.restrict I.carrier, ∀ u ∈ s,
          ‖leftIntegralWeightedStartDerivative p j (m + 1) t y u z‖ ≤ bound z) ∧
        (∀ᵐ z ∂volume.restrict I.carrier, ∀ u ∈ s,
          HasDerivAt (fun v : ℝ => leftIntegralWeightedStartDerivative p j m t y v z)
            (leftIntegralWeightedStartDerivative p j (m + 1) t y u z) u)

theorem ReflectedLeftIntegralLocalDomination.integral_step
    {I : Interval} {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hLocal : ReflectedLeftIntegralLocalDomination p)
    (j m : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) (t : ℝ) (ht : 0 < t)
    (x : ℝ) (hx : x ∈ I.carrier) (y : ℝ) (hy : y ∈ I.carrier)
    (hInt : Integrable (leftIntegralWeightedStartDerivative p j m t y x)
      (volume.restrict I.carrier)) :
    HasDerivAt (fun u : ℝ => leftIntegral I 1 (levelStartDerivative p j m t u) y)
      (leftIntegral I 1 (levelStartDerivative p j (m + 1) t x) y) x := by
  obtain ⟨s, hs, _hsub, bound, hBoundInt, hBound, hDiff⟩ :=
    hLocal.dominated_derivative j m hj hjN t ht x hx y hy
  have hMeas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable
      (leftIntegralWeightedStartDerivative p j m t y u) (volume.restrict I.carrier) := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    exact hLocal.measurable j m hj hjN t ht u hu y hy
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hMeas hInt
    (hLocal.measurable j (m + 1) hj hjN t ht x hx y hy) hBound hBoundInt hDiff).2
  simpa only [leftIntegral, Nat.one_ne_zero, ite_false,
    leftIntegralWeightedStartDerivative] using! h

/-- A starting derivative of the adjacent level's scalar CDF gives (42).
The cutoff domination justifies taking that derivative under the integral. -/
theorem reflectedAdjacentKernelIdentity_of_cdf_derivative
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ReflectedLeftIntegralLocalDomination p)
    (hCdf : ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
      ∀ y ∈ I.carrier,
      HasDerivAt (fun u => leftIntegral I 1 (levelDensity p (j + 1) t u) y)
        (-Real.exp (t * C₀.c N j) * levelDensity p j t x y) x) :
    ReflectedAdjacentKernelIdentity p := by
  intro j hj hjN t ht x hx y hy
  have hInt : Integrable (leftIntegralWeightedStartDerivative p (j + 1) 0 t y x)
      (volume.restrict I.carrier) :=
    (hBounds (j + 1) 0 (by omega) (by omega) t ht x hx).1.leftIntegral_integrand 1 y
  have hDerivative := hLocal.integral_step (j + 1) 0 (by omega) (by omega)
    t ht x hx y hy hInt
  have he : leftIntegral I 1 (levelStartDerivative p (j + 1) 1 t x) y =
      -Real.exp (t * C₀.c N j) * levelDensity p j t x y := by
    simpa only [levelStartDerivative, iteratedDeriv_zero] using
      hDerivative.unique (hCdf j hj hjN t ht x hx y hy)
  rw [he, ← mul_assoc, neg_mul_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Mathlib's actual parametric-integral theorem proves the needed exchange
from local cutoff domination. The tail integrability is supplied separately
by the explicit polynomial absolute-moment estimates. -/
theorem reflectedLeftIntegralDerivativeExchange_of_localDomination
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ReflectedLeftIntegralLocalDomination p) :
    ReflectedLeftIntegralDerivativeExchange p := by
  intro j m hj hjN t ht x hx y hy
  have hInt : ∀ (k : ℕ) (u : ℝ), u ∈ I.carrier →
      Integrable (leftIntegralWeightedStartDerivative p j k t y u)
        (volume.restrict I.carrier) := by
    intro k u hu
    exact (hBounds j k hj hjN t ht u hu).1.leftIntegral_integrand 1 y
  have hIter : ∀ (k : ℕ) (u : ℝ), u ∈ I.carrier →
      iteratedDeriv k (fun v : ℝ =>
        leftIntegral I 1 (levelStartDerivative p j 1 t v) y) u =
      leftIntegral I 1 (levelStartDerivative p j (k + 1) t u) y := by
    intro k
    induction k with
    | zero => intro u hu; rfl
    | succ k ih =>
      intro u hu
      have he : (fun v : ℝ => iteratedDeriv k (fun w : ℝ =>
          leftIntegral I 1 (levelStartDerivative p j 1 t w) y) v) =ᶠ[𝓝 u]
          fun v => leftIntegral I 1 (levelStartDerivative p j (k + 1) t v) y := by
        filter_upwards [I.isOpen_carrier.mem_nhds hu] with v hv
        exact ih v hv
      rw [iteratedDeriv_succ, he.deriv_eq]
      exact (hLocal.integral_step j (k + 1) hj hjN t ht u hu y hy
        (hInt (k + 1) u hu)).deriv
  exact (hIter m x hx).symm

/-- The normalization obtained by crossing from level `j` down to level `k`. -/
def reflectedBridgeFactor (C₀ : Coefficients) (N j k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (j - k) * Real.exp (t * ∑ h ∈ Finset.Ico k j, C₀.c N h)

theorem reflectedBridgeFactor_self (C₀ : Coefficients) (N k : ℕ) (t : ℝ) :
    reflectedBridgeFactor C₀ N k k t = 1 := by
  simp [reflectedBridgeFactor]

theorem reflectedBridgeFactor_succ (C₀ : Coefficients) (N j k : ℕ)
    (hkj : k ≤ j) (t : ℝ) :
    reflectedBridgeFactor C₀ N (j + 1) k t =
      -Real.exp (t * C₀.c N j) * reflectedBridgeFactor C₀ N j k t := by
  rw [reflectedBridgeFactor, reflectedBridgeFactor,
    Finset.sum_Ico_succ_top hkj, show j + 1 - k = (j - k) + 1 by omega,
    pow_succ, mul_add, Real.exp_add]
  ring

theorem reflectedBridgeFactor_terminal (C₀ : Coefficients) (N k : ℕ)
    (hkN : k ≤ N) (t : ℝ) :
    reflectedBridgeFactor C₀ N N k t =
      (-1 : ℝ) ^ ((N : ℤ) - k) * Real.exp (reflectedLevelExponent C₀ N k t) := by
  rw [← Nat.cast_sub hkN, zpow_natCast]
  rfl

/-- Repeated neighboring-level convolution, retaining an arbitrary number of
starting-coordinate derivatives. This is the common scalar step underlying
both representations (61) and (62). -/
theorem leftIntegral_levelStartDerivative_shift_eq (I : Interval) (C₀ : Coefficients) (N : ℕ)
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (k : ℕ) (hk : 1 ≤ k)
    (r q : ℕ) (hqN : k + q ≤ N) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    EqOn (leftIntegral I q (levelStartDerivative p (k + q) (r + q) t x))
      (fun y => reflectedBridgeFactor C₀ N (k + q) k t * levelStartDerivative p k r t x y)
      I.carrier := by
  induction q with
  | zero =>
    intro y hy
    simp [leftIntegral, levelStartDerivative, reflectedBridgeFactor]
  | succ q ih =>
    have hj : 1 ≤ k + q := by omega
    have hjN : k + q < N := by omega
    have hstep := leftIntegral_propagate_identity I
      (levelStartDerivative p (k + q + 1) (r + q + 1) t x)
      (levelStartDerivative p (k + q) (r + q) t x)
      (hBounds _ _ (by omega) (by omega) t ht x hx).1.leftPrimitiveFubini
      (hBounds _ _ hj (by omega) t ht x hx).1.leftPrimitiveFubini
      1 (-Real.exp (t * C₀.c N (k + q)))
      (hAdjacent (k + q) (r + q) hj hjN t ht x hx) q
    intro y hy
    have hs := hstep hy
    dsimp only at hs ⊢
    rw [ih (by omega) hy] at hs
    rw [show k + (q + 1) = (k + q) + 1 by omega,
      reflectedBridgeFactor_succ C₀ N (k + q) k (by omega) t]
    simpa only [mul_assoc, Nat.add_assoc] using hs

/-- The diagonal `n=k` case of (62), at any intermediate terminal level. -/
theorem leftIntegral_levelStartDerivative_eq (I : Interval) (C₀ : Coefficients) (N : ℕ)
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (k : ℕ) (hk : 1 ≤ k)
    (q : ℕ) (hqN : k + q ≤ N) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    EqOn (leftIntegral I q (levelStartDerivative p (k + q) q t x))
      (fun y => reflectedBridgeFactor C₀ N (k + q) k t * levelDensity p k t x y)
      I.carrier := by
  simpa only [zero_add, levelStartDerivative, iteratedDeriv_zero] using!
    leftIntegral_levelStartDerivative_shift_eq I C₀ N p hAdjacent hBounds k hk
      0 q hqN t ht x hx

/-- Proposition 4.12, equation (61): the `i≤n` starting-derivative formula
is proved from the same one-step scalar input as the all-column formula (62). -/
theorem reflectedPsi58_eq_startDerivative
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (n k : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (hk : 1 ≤ k) (hkn : k ≤ n)
    (y : ℝ) (hy : y ∈ I.carrier) :
    reflectedPsi58 p x t n k y =
      (-1 : ℝ) ^ ((N : ℤ) - n) * Real.exp (reflectedLevelExponent C₀ N n t) *
        levelStartDerivative p n (n - k) t (particle x k) y := by
  have hxk : particle x k ∈ I.carrier := by
    simpa only [particle, dite_eq_left (And.intro (by omega : 0 < k) (by omega : k ≤ N))]
      using hx ⟨k - 1, by omega⟩
  have h := leftIntegral_levelStartDerivative_shift_eq I C₀ N p hAdjacent hBounds
    n hn (n - k) (N - n) (by omega) t ht (particle x k) hxk hy
  have hsum : n - k + (N - n) = N - k := by omega
  simpa only [Nat.add_sub_of_le hnN, hsum,
    reflectedBridgeFactor_terminal C₀ N n hnN t, reflectedPsi58,
    levelStartDerivative] using! h

/-- Identifies the actual Ψ from (58) with the exact Ψ from (61) already used
by the checked biorthogonality module. -/
theorem reflectedPsi58_eq_reflectedPsi
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (j : Fin N) (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j.val + 1)
    (y : ℝ) (hy : y ∈ I.carrier) :
    reflectedPsi58 p x t (j.val + 1) k y =
      reflectedPsi C₀ N (j.val + 1) (p j) (particle x) t (j.val + 1 - k) y := by
  rw [reflectedPsi58_eq_startDerivative p hAdjacent hBounds x hx t ht
    (j.val + 1) k (by omega) (by omega) hk hkj y hy]
  have hd : levelDensity p (j.val + 1) = (p j).density := by
    unfold levelDensity
    rw [dite_eq_left (And.intro (by omega : 0 < j.val + 1) (by omega : j.val + 1 ≤ N))]
    congr 1
  simp only [reflectedPsi, levelStartDerivative, hd, Nat.sub_sub_self hkj]

/-- Transferring a primitive identity to every signed order uses derivatives
of primitives, and never the generally false inverse operation. -/
theorem leftIntegral_transfer_primitive_identity (I : Interval) (f g : ℝ → ℝ)
    (hf : PolynomialWeightIntegrable I f) (hfc : ContinuousOn f I.carrier)
    (hg : PolynomialWeightIntegrable I g) (b : ℕ) (a : ℝ)
    (hbase : EqOn (leftIntegral I b f) (fun y => a * g y) I.carrier)
    (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    leftIntegral I m f y = a * leftDifferintegral I b m g y := by
  by_cases hbm : b ≤ m
  · have h := leftIntegral_propagate_identity I f g hf.leftPrimitiveFubini
      hg.leftPrimitiveFubini b a hbase (m - b) hy
    simpa only [Nat.sub_add_cancel hbm, leftDifferintegral, ite_eq_left hbm] using h
  · have hmb : m < b := by omega
    have htower := leftPrimitiveDerivativeTower_of_moments I f hf hfc
    have h := iteratedDeriv_leftIntegral f htower (b - m) b y hy
    have he : leftIntegral I b f =ᶠ[𝓝 y] fun z => a * g z := by
      filter_upwards [I.isOpen_carrier.mem_nhds hy] with z hz
      exact hbase hz
    rw [he.iteratedDeriv_eq, iteratedDeriv_const_mul_field] at h
    have hb : b - (b - m) = m := by omega
    simp only [leftDifferintegral, ite_eq_left (by omega : b - m ≤ b), hb] at h
    simpa only [leftDifferintegral, ite_eq_right hbm] using h.symm

/-- Full Proposition 4.12, equation (62), from the adjacent scalar convolution
and the explicit polynomial bounds. All signed-order bookkeeping, repeated
convolution, Fubini and local derivative cancellation are proved here. -/
theorem reflectedPsi62Representation_of_adjacentConvolution
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) : ReflectedPsi62Representation p := by
  intro x hx t ht n k hn hnN hk hkN y hy
  have hxk : particle x k ∈ I.carrier := by
    simpa only [particle, dite_eq_left (And.intro (by omega : 0 < k) hkN)] using
      hx ⟨k - 1, by omega⟩
  have hbase := leftIntegral_levelStartDerivative_eq I C₀ N p hAdjacent hBounds
    k hk (N - k) (by omega) t ht (particle x k) hxk
  simp only [Nat.add_sub_of_le hkN] at hbase
  have hf := hBounds N (N - k) (by omega) le_rfl t ht (particle x k) hxk
  have hg := hBounds k 0 hk hkN t ht (particle x k) hxk
  have h := leftIntegral_transfer_primitive_identity I
    (levelStartDerivative p N (N - k) t (particle x k))
    (levelDensity p k t (particle x k)) hf.1 hf.2
    (by simpa only [levelStartDerivative, iteratedDeriv_zero] using! hg.1)
    (N - k) (reflectedBridgeFactor C₀ N N k t) hbase (N - n) y hy
  have horder : leftDifferintegral I (N - k) (N - n)
      (levelDensity p k t (particle x k)) y =
      leftDifferintegral I n k (levelDensity p k t (particle x k)) y := by
    by_cases hnk : n ≤ k
    · simp only [leftDifferintegral, ite_eq_left hnk,
        ite_eq_left (by omega : N - k ≤ N - n)]
      rw [show N - n - (N - k) = k - n by omega]
    · simp only [leftDifferintegral, ite_eq_right hnk,
        ite_eq_right (by omega : ¬N - k ≤ N - n)]
      rw [show N - k - (N - n) = n - k by omega]
  have hfactor : reflectedBridgeFactor C₀ N N k t =
      (-1 : ℝ) ^ ((N : ℤ) - k) * Real.exp (reflectedLevelExponent C₀ N k t) := by
    rw [← Nat.cast_sub hkN, zpow_natCast]
    rfl
  simpa only [reflectedPsi58, reflectedPsi62, levelStartDerivative, horder, hfactor,
    mul_assoc] using! h

/-- Proposition 4.12 from the literal (42), the precise derivative exchange
(39), and the explicit differentiated-kernel tail estimates. -/
theorem reflectedPsi62Representation_of_adjacentIdentity
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hExchange : ReflectedLeftIntegralDerivativeExchange p)
    (hBounds : ReflectedStartDerivativeBounds p) : ReflectedPsi62Representation p :=
  reflectedPsi62Representation_of_adjacentConvolution p
    (reflectedAdjacentDerivativeConvolution_of_identity p hAdjacent hExchange) hBounds

/-- (62) with its derivative-exchange obligation discharged by dominated
parametric integration. The neighboring-kernel theorem (42) and the indicated
local/tail estimates remain named analytic inputs. -/
theorem reflectedPsi62Representation_of_localDomination
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ReflectedLeftIntegralLocalDomination p) : ReflectedPsi62Representation p :=
  reflectedPsi62Representation_of_adjacentIdentity p hAdjacent
    (reflectedLeftIntegralDerivativeExchange_of_localDomination p hBounds hLocal) hBounds

/-- The implicit signed-array kernel (57) is therefore the explicit
kernel (15)--(17), conditional only on the displayed scalar analytic inputs.
This is kernel identification, not a proof of the signed-array marginal law. -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel_of_adjacentIdentity
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ReflectedLeftIntegralLocalDomination p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v := by
  apply reflectedBiorthogonalKernel_eq_reflectedKernel_of_moments p
    (reflectedPsi62Representation_of_localDomination p hAdjacent hBounds hLocal)
    x hNodes t ht u v hu
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkN : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
  have hxk : particle x k ∈ I.carrier := by
    simp only [particle, dite_eq_left (And.intro hk0 hkN)]
    exact hNodes _
  simpa only [levelStartDerivative, iteratedDeriv_zero] using!
    (hBounds k 0 hk0 hkN t ht (particle x k) hxk).1

end
end ExactSolIPS
