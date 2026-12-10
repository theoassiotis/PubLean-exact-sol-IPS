# Corrections and mathematical scope

Source locations refer to arXiv:2210.12450v2. C01 is a determinant interpretation; C02–C06, C09–C12 concern printed formulas or claims; C07–C08 give alternative proofs; L01–L02 delimit formalised scope. The entries below describe the resulting mathematics.

## C01 — (14), (18), (21), and (56)

The signed Fredholm series of the two-sided cutoff, with the alternating sign, factorial normalizer and counting measure times Lebesgue, replaces a literal unweighted trace-class operator reading. For one Brownian particle the upper-cutoff kernel is independent of the second spatial coordinate on that tail, and the integral functional is unbounded on unweighted \(L^2\). For two adjacent levels a bounded interior compression gives a Volterra summand up to finite rank. Its singular values are of order \(1/j\). The finite signed array provides absolute integrability and termination of the series above its total number of sites. See `HasFredholmValue` and `hasFredholmValue_of_finite_factorial_moments`.

The fixed-time probability conclusions use this absolutely convergent minor-series interpretation. Implementation: [HasFredholmValue](ExactSolIPS/Kernels.lean) and [finite factorial expansion](ExactSolIPS/GapInclusionExclusion.lean).

## C02 — (28), also the final telescoping display on p.37

Use \(R_x(w,z)=(P_x(w)-P_x(z))/(w-z)\), with polynomial continuation at \(w=z\), and divide by \(P_x(z)=\prod_i(z-x_i)\). The kernel keeps the same orientation and time factors. For \(N=2\), \(R_x(w,z)=w+z-x_1-x_2\). The printed \(w-z\) gives a strictly negative equal-time diagonal between Brownian starts 0 and 1, so the change is substantive. `newtonNumerator_eval_telescoping` and `newtonNumerator_eval_div_root_eq_unreduced` supply the proved polynomial and its real-Newton correspondence.

Implementation: [Newton numerator](ExactSolIPS/NewtonNumerator.lean). Theorem 1.9 is proved with this corrected numerator; it is not a proof of the printed numerator.

## C03 — (20) and (68)

The process has generator \(2xD^2+\delta D\), so the positive Bessel index is \(\nu=\delta/2-1\) in \((y/x)^{\nu/2}I_\nu(\sqrt{xy}/t)\). The printed index and power correspond to dimension \(2\delta+2\). Lean identifies the actual kernel with the normalized Poisson–Gamma density series using its Laplace transform, and identifies the killed kernel by transposition with dual dimension \(4-\delta\).

Implementation: `canonicalBessel_kernel_eq_series` and `actualKilledBessel_density_eq_transposedSeries` in [BesselDensityConsumer](vendor/IPSReceiving/BesselDensityConsumer.lean). Theorem 1.6 uses the corrected scalar and killed kernels. The Bessel-function notation itself is not separately formalised.

## C04 — (71)

The right limits vanish for derivative order \(j<N\). At \(\theta=2\) the order-\(N\) limit is \(e^{-z/(2t)}/(2t)^{N+1}\) for the scalar series. The hit-integrated trace is also proved. The proof of (22) uses only the lower jets and retains \(\theta=2\).

Implementation: `besselDensitySeries_critical_jet` and `besselKilledBoundary_of_transposedSeries` in [BesselBoundary](ExactSolIPS/BesselBoundary.lean), with the integrated trace in [BesselIntegratedJets](ExactSolIPS/BesselIntegratedJets.lean). The correction removes an unused highest-order vanishing assertion, preserving the main theorem at the critical parameter.

## C05 — Proof indices and signs in §§4.1–4.2 and §5

In the sentence after (48) use the leftmost coordinate, as in (48). In the final \(\Phi\) expansion in §4.2 use index \(n_2-k\). In the backward monomial determinant use the negative exponential, and in the divided-difference mean-value bound at \(i\) nodes use \((i-1)!\). The bounds are on a compact neighborhood of the nodes. The finite signed array and chronological determinant formulas are unaffected.

Implementation: [ReflectedArrayMarginal](ExactSolIPS/ReflectedArrayMarginal.lean), [ReflectedPsiRepresentation](ExactSolIPS/ReflectedPsiRepresentation.lean), [VandermondeFlow](ExactSolIPS/VandermondeFlow.lean) and `abs_newtonPrefixEvaluation_le_of_iteratedDeriv_bound` in [NewtonMeanValue](ExactSolIPS/NewtonMeanValue.lean). These index and sign choices preserve the main statements with C01–C04.

## C06 — (70), immediate hit

The strict antiderivative step and the weak first-crossing convention can differ at \(y_1=x_1\). The stopped-walk equality is proved almost everywhere for the strict version. The killed-density integral in (23) removes that exceptional point, while the hitting threshold remains weak.

Implementation: `besselWalkExpansion_ae_stoppedWalk` and `besselHitFlow_eq_integral_tiltedStoppedWalkSum` in [BesselBoundary](ExactSolIPS/BesselBoundary.lean). Theorem 1.6 retains the weak hitting event and its integrated kernel.

## C07 — (53)–(60), infinite upper endpoint

With the virtual row equal to 1, its first propagation through the step link would be infinite at \(r=+\infty\). The proof computes the finite-window Gram inverse, cancels its virtual-row basis before the limit, and derives the actual unbounded-interval factorial formula.

Implementation: `tendsto_embeddedFiniteVirtualRow_inverseGram` and `finiteReflectedGramKernel_tendsto` in [ReflectedVirtualRow](ExactSolIPS/ReflectedVirtualRow.lean). The alternative limiting argument supplies the same reflected kernel and minor-series probabilities on unbounded intervals.

## C08 — Proof of Proposition 5.2

The cited comparison theorem assumes a nonnegative interaction function. The plug-in for \(a=1+x^2\) is negative at \((-2,2)\). Lean uses the weak Vandermonde entrance, stopped drift and bracket calculation, Lamperti dissipativity, and a causal Borel selection on the actual Brownian paths. The strong noncolliding statement keeps the full Standing class.

Implementation: `ExactSolIPS.exists_constructedVandermonde_strongSDE` in [RepulsiveStrongDoobConsumer](vendor/IPSReceiving/RepulsiveStrongDoobConsumer.lean). This alternative proof establishes the strong process used in Theorem 1.9 without the invalid comparison substitution.

## C09 — Corollary 6.8, p.44

The ascending dynamics (3) use \(\mu\Lambda E^\uparrow\) and match the largest top particle. The descending dynamics (5) use \(\mu\Lambda E^\downarrow\) and match the smallest. This is consistent with (94)–(98) and §1.5. The printed association of the two edge systems with (3)/(5) and the initial link needs that correction.

Implementation: `ExactSolIPS.Reuse.section6_corollary68_same_array_of_standing` in [Section6ReferenceMixedEdge](vendor/IPSReceiving/Section6ReferenceMixedEdge.lean). This exchanges the printed pairing; the separate Theorems 1.3 and 1.5 retain their respective ascending and descending events.

## C10 — Equation (73) and the terminal determinant

The final displayed terminal matrix in (73) requires a determinant. Equations (78) and (80) identify its scalar value as the backward Newton determinant, containing the discount exp(−λ_N t_M). The ordered-chamber normalizer is one. `IsNoncolliding.exists_finiteObservationArray_confluentNewtonDensity_of_standing` proves the resulting multitime density including tied starts. This restores the scalar interpretation without changing the correlation conclusion.

Implementation: [ConfluentObservationDensityConsumer](vendor/IPSReceiving/ConfluentObservationDensityConsumer.lean).

## C11 — Section 6 conjugacy and rank indices

The conjugacy display in the proof of Proposition 6.1 uses an inconsistent positive discount and rank-N Vandermonde in a rank-n expression. The first coefficient is exp(−t c_(n−1)), with Δ_n(y)/Δ_n(x). The lower fibre has n−1 variables. `Section6DonorDual` and `Section6StandingRows` use the normalized lower-rank fibre and correct discount. The Gibbs and intertwining statements keep their stated probability normalization.

Implementation: `section6ActualDualDoobKernel_eq` in [Section6DonorDual](vendor/IPSReceiving/Section6DonorDual.lean), and `section6StandingAdjacent` and `section6StandingDoobRows_topDensity` in [Section6StandingRows](vendor/IPSReceiving/Section6StandingRows.lean).

## L01 — Gap local time

`IsReflected` gives continuous contact-supported Skorokhod pushes with the factor ±1/2. The equality of twice the regulator with a directional semimartingale local time in (4), (6), and (91) remains outside the proved interface. A Tanaka argument also requires control of the predecessor regulator on simultaneous contacts. The fixed-time position laws and the stated regulator formulation are proved.

Implementation: [IsReflected](ExactSolIPS/Model.lean) and [IntrinsicReflectedLawClosureConsumer](vendor/IPSReceiving/IntrinsicReflectedLawClosureConsumer.lean). This is a limitation of the process identification, rather than a printed-error claim.

## L02 — General determinant and boundary statements

The applied signed-array and chronological Eynard–Mehta formulas are proved for the actual integrable kernels. The standalone source-general Propositions 4.9 and 5.6 need precise convolution and Fubini hypotheses. Lemma 5.5 at zero starting time needs a distributional forward Newton row. The all-state array projection identities (99)–(100) and the singular-top array entrance of Remark 6.3 are additional scope. See CORRESPONDENCE.md for the complete inventory of partial and omitted results.

The applied results are [reflected factorial slices](vendor/IPSReceiving/ReflectedFullFactorialConsumer.lean) and [chronological Newton correlations](vendor/IPSReceiving/NewtonMarkedConsumer.lean). This limitation does not introduce an extra Eynard–Mehta hypothesis into the principal endpoints.

## C12 — Fisher–Snedecor invariant measure in §2

For a(x)=2x(1+x) and b(x)=γ₁x+γ₂, the speed density is proportional to x^(γ₂/2−1)(1+x)^((γ₁−γ₂)/2−1). Thus normalization requires γ₂>0 and γ₁<2, and a finite moment of order 2N−2 requires γ₁<6−4N. The printed positivity condition on both parameters is insufficient. This unformalised invariant-measure example has no effect on the four principal formulas.

There is no Lean assertion of this invariant-measure example; [CORRESPONDENCE.md](CORRESPONDENCE.md) marks its omission. The integrability criteria follow by comparing the speed density with powers at zero and infinity.
