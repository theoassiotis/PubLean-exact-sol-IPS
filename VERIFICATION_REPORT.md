# Verification report

## Historical checks

The principal theorem suite was checked on 6 December 2026 with Lean 4.35.0, compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and the Mathlib revision recorded in DEPENDENCIES.md. The ordinary library completed 3,983 Lake jobs and the receiving proof closure passed 144 modules. Both comparator wrappers elaborated at trust zero. All seven solution declarations reported only propext, Classical.choice and Quot.sound. The actual sandboxed Comparator accepted statement and definition agreement and the axiom list. Nanoda and Lean's kernel both accepted the full solution export.

The source and configuration hashes and the verdict excerpt are preserved under verification/evidence. The Challenge and Solution executable tokens in this distribution equal those of the historical inputs. Module paths and public dependency revisions are preserved, but the receiving layout, companion build entries and some comments have changed. In the Solution import closure, 2,235 of 2,241 nonstandard module token contracts equal the original comparator source; the remaining six are the existing compact-start extensions needed for Section 6. Their deterministic APIs are retained but their proof bodies change. [Source binding](verification/evidence/source-binding.json) records this mismatch. Thus the evidence establishes the historical theorem suite and the stated source comparison, rather than kernel acceptance of the new full snapshot. A fresh clean build and Comparator run of this packaged snapshot have not been performed.

Two preliminary sandbox probes failed: first at UID-map creation, then at the missing /run/user mount. The supported command context and the launcher supplying a private /run mount resolved these failures. No sandbox isolation was removed. These probes preceded the successful theorem run.

The initial Challenge attempt lacked the continuous-map Borel instance import and exited 1. Adding the existing Mathlib instance import resolved it. The historical ledger retains the failure and successful rerun. The other bundled checkers were exercised on a trivial smoke test only. Their success is not attributed to this paper's proof export.

The 3 December historical axiom ledger also records the focused statement, confluent-density and Section 6 checks. It is an axiom receipt, not a Comparator verdict for those additional results.

## Lightweight checks on 9 December 2026

All bundled mathematical source was copied from fixed snapshots. Every edited Lean comment was checked with a scanner handling nested comments and literals, with identical executable token hashes, code columns and token line separation. The complete source inventory (2,336 Lean files, including the two comparator modules and the new Check module), all 7,141 import occurrences against bundled or pinned public source inventories, pinned public dependencies, comparator statement signatures, allowed placeholder locations, documentation links, payload hashes and absence of filesystem links, Git metadata, workflows and machine paths were checked. Both shell scripts and the sandbox launcher passed bash -n, Python files passed syntax parsing, and the historical seven-theorem axiom log passed the allowlist checker. Small lexical fixtures preserved comment markers inside literals and nested comments; negative axiom fixtures rejected unexpected axioms and missing required declarations. No Lean build, Comparator execution or standalone proof replay was run during this preparation.

## Evidence excerpts

The historical comparator verdict, source hashes, challenge diagnostics and axiom logs are byte-identical copies. Their relative comparator/ paths refer to the original input directory, now named comparators/. The historical status ledger changes only the receiving-build phase label; exit values are unchanged. Large raw exports and build logs containing machine-specific paths are not included. Their relevant input and export SHA-256 identifiers are retained. The source inputs named in historical-hashes.txt have the same bytes at their corresponding comparators/ locations. The exports themselves are not part of this distribution. These excerpts do not assert a new kernel verdict for the packaged content.

## Source and archive checks on 10 December 2026

All 2,336 Lean files match the recorded executable-token contracts. Comparison with the preceding source snapshot also preserves every executable token's line and column. The toolchain, public dependency lockfile, Lake settings, comparator inputs and configurations, verification scripts and historical evidence files are unchanged. The complete 2,370-file inventory was checked, including comment and credential-pattern scans, documentation links and exclusions of caches, history and workflows. The review archive agrees byte for byte with the source directory.

These are source and packaging checks. No fresh Lean build, Comparator execution, proof export or standalone kernel replay was performed. The six dependency-source extensions and the limits of historical verification described above still apply.
