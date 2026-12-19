# Clean rebuild of version 0.32.0

The verification run used the original Draft 22 source distribution. This repository retains the same Lean sources, project configuration, report comparison scripts and reference outputs. It omits the paper and its figures. It adds the separate square projection test and clean rebuild evidence. The file manifest at the repository root covers this distribution.

| File | Contents |
| --- | --- |
| [clean.log](clean.log) | Module order and all 38 matching outputs. The local search path has been abbreviated. |
| [comparisons.tsv](comparisons.tsv) | The 37 statement and audit checks, with query counts and expected report digests. |
| [artifacts.tsv](artifacts.tsv) | Source and object hashes for all 367 modules at build time. Object hashes may vary across environments. |
| [direct-replay.log](direct-replay.log) | Output from a separate invocation of the kernel replay on the fresh objects. |
| [square.log](square.log) | Axiom dependencies for the supplementary equality between the two descriptions of the square field. |
| [evidence.log](evidence.log) | Additional inventory and replay checks. |

The clean run reused installed Lean and Mathlib dependencies. It took 22 minutes and 55 seconds with four workers. Both the packaged and direct kernel replays matched the archived totals. The older [incremental run](../Draft-22-Lean-check.txt) is included for historical comparison. Its PDF and source archive references apply to the original manuscript distribution.

The original Draft 22 manuscript and source package have these SHA-256 digests.

- Draft-22.pdf  a8ca5e5426e9c24025393814dd7a95f6c7b906a0363b2bc80fd9492428bcd906
- Draft-22-source.zip  741bcbf15b35230b97ce76421575636231483d22e9770ef61030988caad5feec
