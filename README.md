# Exact solution of interacting particle systems related to random matrices

Lean formalisation of the four principal formulas in arXiv:2210.12450v2, dated 17 June 2023. The results give fixed-time distributions for Pearson diffusions with one-sided reflections, the squared-Bessel stopped-walk specialization, and space-time determinantal correlations for the Vandermonde Doob process from weakly ordered interior initial data.

The main endpoints are `IPSComparator.theorem1_3` (ascending reflection), `IPSComparator.theorem1_5` (descending reflection), `IPSComparator.theorem1_6` (squared Bessel), and `IPSComparator.theorem1_9_corrected` (noncolliding space-time correlations). Their complete statements are in [Challenge](comparators/Challenge.lean), with proofs in [Solution](comparators/Solution.lean). This is not a formalisation of every result and application in the paper.

The Fredholm determinant is represented by its signed minor series. The contour formula uses the Newton numerator described in [CORRECTIONS.md](CORRECTIONS.md). Reflected processes use Skorokhod regulators. Their separate identification with directional semimartingale gap local times remains open.

Use the pinned Lean 4.35.0 toolchain.

```sh
lake build
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The last two commands build the bundled receiving libraries and check the principal theorems. Comparator requires Linux, Bubblewrap and the bundled kernel tools. All required companion source is in `vendor/`; the pinned standard public packages are resolved by Lake.

[Mathematical correspondence](CORRESPONDENCE.md) · [Corrections](CORRECTIONS.md) · [Dependencies](DEPENDENCIES.md) · [Verification commands](VERIFICATION.md) · [Verification results](VERIFICATION_REPORT.md)

The source is distributed under the [Apache License 2.0](LICENSE). Required source notices are retained. [Third-party notices](THIRD_PARTY_NOTICES.md)
