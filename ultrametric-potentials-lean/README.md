# Simultaneous Lipschitz extension of ultrametric potentials

**Lean 4 formalization · Version 0.32.0 · Guangmo (Amo) Tong**

This repository accompanies *Simultaneous Lipschitz Extension of Ultrametric Potentials in the Euclidean Plane with an Application to Steiner Ratio*. The theorem and page numbers below refer to Draft 22.

The main theorem constructs one continuous probability field for a finite set of at least two distinct planar sites. It interpolates on every eligible segment, including ties among minimum spanning trees. The same field controls all signed cut potentials with Lipschitz constant at most `2 / √3`.

## Where to start

Lean names use the namespace `UltrametricPotentials`. The Lake project is in [UltrametricPotentials](UltrametricPotentials/).

| Result | Lean files | Declarations |
| --- | --- | --- |
| Theorem 1.1, simultaneous extension | [Statement](UltrametricPotentials/Theorem11.lean) · [Proof](UltrametricPotentials/Theorem11Proof.lean) | `Theorem11`, `theorem11`, `theorem11_explicit` |
| Theorem 3.1, disk formulation | [Disk induction](UltrametricPotentials/DiskInduction.lean) | `Moments.Flip.disk_coordinates` |
| Corollary 4.2, planar polygon comparison | [Polygon comparison](UltrametricPotentials/Wolenski.lean) | `Wolenski.corollary_4_2`, `Wolenski.comparison_map` |
| Proposition 6.2 and Corollary 7.2, unit square | [Exact constants and network bound](UltrametricPotentials/SquareExact.lean) | `SquareMixture.exact_square`, `Network.square_bound` |
| Theorem 7.1, planar Steiner ratio | [Section 7](UltrametricPotentials/SectionSeven.lean) · [Short check](UltrametricPotentials/Check7.lean) | `Network.explicit_bound`, `Network.steiner_ratio` |

For the square, `√5 / 2` is the exact constant of the specified field. The network inequality gives a lower bound of `6 / √5`. These statements leave the optimization over other fields separate.

## Build and check

Use [Elan](https://lean-lang.org/install/), Git, Bash and Python 3.9 or later. The recorded build ran on Linux. The project specifies Lean 4.19.0 and Mathlib v4.19.0. The first build needs network access for external dependencies.

From the repository root, run

```bash
cd UltrametricPotentials
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true ../CheckDraft22.lean
lake env python3 ../check_supplements.py
lake env python3 ../check_extension.py
lake env python3 ../check_reports.py
```

For a clean project rebuild, enter `UltrametricPotentials`, fetch the external dependencies with the first two Lake commands above, then run

```bash
JOBS=4 lake env python3 ../clean_build.py
```

The script validates source hashes, excludes cached project objects, compiles each library module in dependency order in a temporary directory, runs all three report checks and removes its temporary objects. Lower `JOBS` if memory is limited. To run only the kernel replay after a normal `lake build`, use `lake env bash verification/replay.sh`.

The [additional square check](CheckSquare22.lean) shows that clipping both coordinates to the unit interval yields the projected field in Proposition 6.2. It is separate from the 367 library modules. After a normal `lake build`, run `lake env lean -DwarningAsError=true ../CheckSquare22.lean` from the project directory.

## Verification record

The [clean rebuild log](rebuild/clean.log) records the compilation of all 367 library modules, with warnings treated as errors. All 37 statement and audit reports and the kernel replay matched the reference outputs. The [separate replay](rebuild/direct-replay.log) agreed. The project reused installed Lean and Mathlib dependencies.

The kernel replay checked 6,364 distinct constants, merged 13 duplicates and excluded 1,042 unsafe or partial entries. The only reported transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. See [the replay program](UltrametricPotentials/verification/ReplayProject.lean), [the extended audit](CheckVerification.lean) and [the verification notes](rebuild/README.md). The correspondence between the formal definitions and the intended mathematics requires mathematical review.

To check file integrity on Linux, run `sha256sum -c SHA256SUMS` at the repository root. The [module manifest](checks/compiled.txt) records the exact source digests used in the build. The root copies of Diameter, Coloring and PolygonComparison preserve the original standalone checks.

## Research provenance

The results were discovered by OpenAI’s Codex in the course of an investigation of Steiner trees. OpenAI’s ChatGPT and Codex were used extensively for mathematical development, literature comparison, drafting, Lean formalization and verification. The manuscript discusses the roles of these tools in Section 1.4.

## Citation

Guangmo (Amo) Tong. *Simultaneous Lipschitz Extension of Ultrametric Potentials in the Euclidean Plane with an Application to Steiner Ratio*. Lean 4 formalization, version 0.32.0. Please include the release URL and full Git commit identifier when citing the software.
