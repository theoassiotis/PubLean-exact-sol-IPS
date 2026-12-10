# Verification

`python3 verification/check.py` performs lightweight inventory, hash, lexical source, import-closure, statement-signature, lexical placeholder and documentation-link checks. It does not invoke Lean.

`bash scripts/verify.sh` builds the main library and the complete solution/statement check and prints transitive axiom dependencies. `bash scripts/verify-comparator.sh` builds both comparator modules and runs the actual Lake Comparator in Bubblewrap with Nanoda and Lean's kernel, using fresh rooted exports in the same supported export-input mode as the historical run. The scripts record commands, exit statuses and logs below .lake/release-verification. They require Python 3.11 or newer, Git and the pinned Lean toolchain and the locked standard public dependencies. Comparator requires Linux namespaces and Bubblewrap, with the small launcher providing the expected private /run mount.

The seven intentional theorem placeholders belong only to comparators/Challenge.lean. Solution has complete proofs. The permitted foundational axioms are propext, Quot.sound and Classical.choice. Explicit mathematical process hypotheses and the open local-time identification are recorded in CORRESPONDENCE.md.

The reproduction scripts have been syntax-checked, but have not been run against this packaged layout.

For exact historical and current check scopes, see [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
