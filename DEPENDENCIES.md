# Dependencies

Lean is pinned by lean-toolchain to v4.35.0. Mathlib is pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679. The complete public dependency lockfile is lake-manifest.json.

Required companion modules are bundled as local Lake libraries. Each namespace and import path is preserved. The original package options are retained: autoImplicit is false for this paper and the other companion libraries, and true by default for MatrixBougerol. File-local option settings continue to apply. Source directories under vendor/ contain the full transitive module closure used by this library, including the receiving interfaces in IPSReceiving. The ordinary ExactSolIPS target remains available. Solution and Check include the receiving proof closure. The six compact-start comparison modules used in the Section 6 proof are included with their source changes.

The libraries cover scalar and reflected diffusion laws, Itô integration and stopping, interlacing kernels, finite marked determinant algebra, and Dyson drift estimates. All their required nonstandard source is bundled. Public packages are fetched at the exact revisions in the lockfile. No prebuilt proof artifact is part of the package.

- `IPSReceiving` — 218 modules.
- `detStructures` — 7 modules.
- `infiniteDyson` — 102 modules.
- `laguerrePilot` — 216 modules.
- `leanInterlacingDiffusions` — 1610 modules.
- `matrixBougerol` — 75 modules.
