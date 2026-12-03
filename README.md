# verified-lemmas

A public library of Lean 4 declarations that were machine-checked with **only the standard axioms** (`propext`, `Classical.choice`, `Quot.sound`). It is maintained by Thiago Campos (GitHub: mucoucah; ORCID 0009-0002-7393-953X).

This is **not a Mathlib PR** and not an official source of truth for anyone's problem status. It is a collection of checked Lean files with their sources, authors and licences, so that results are easier to find and reuse.

## What is in it
- 121 Lean files, 4742 declarations (1881 theorem/lemma statements individually axiom-checked). See [INDEX.md](INDEX.md) (per file) and [INDEX.tsv](INDEX.tsv) (per declaration, with statement, Lean name, links, credits, licence, axioms result).
- What was left out, and why: [EXCLUDED.md](EXCLUDED.md).
- A sourced catalog of who solved what on Left to Solve and related tracked problems: [solved-index/](solved-index/). Official Erdős 142 and 170 remain open. openai/math is credited for the 142 lower-variant formalization; our role there is the Lean 4.35 port and packaging only. This catalog is a table of pointers, not a Lean library, and is not covered by the verification policy below.

## Verification policy
A file is published only if all of these hold, on the pinned toolchain below:
1. It builds with `lake build` (no errors).
2. `#print axioms` for every top-level theorem/lemma shows only `propext`, `Classical.choice`, `Quot.sound`.
3. No `sorry`, `admit`, `native_decide`, `decide := true`, user `axiom`, `implemented_by` or `extern`.
4. Its licence allows redistribution (Apache-2.0, MIT, CC-BY) and its upstream credit is intact.
Files with partial proofs (any `sorry`) are never published here as proved.

Pins: Lean `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (`v4.33.1`), [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Some files import `FormalConjectures.*`; that is why it is a dependency.

## Build
```
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/mucoucah/verified-lemmas && cd verified-lemmas
lake exe cache get      # Mathlib binary cache
lake build
```

## Credit policy
Every file starts with a header naming the original author(s), source link(s) and licence, followed by the original, unchanged file content. Where the original credit lists a solver of record or a CREDIT block, it is kept verbatim. Nobody is listed as the solver of someone else's work, and the repository owner is credited only for formalizations made by Thiago Campos himself (marked as such). Links are used only where they come from fetched pages or local metadata; a missing link is marked `MISSING`.

Informal mathematics is credited to its original authors. Where a Lean file here formalizes a result already proved informally in the literature, the header says so and cites that source (for example Pettersen 2002 for the Ku result, and Umesh Shankar, arXiv:2608.30002v2, Corollary 4.2 for the Laudone result).

## Licence
The repository is licensed under **Apache-2.0** ([LICENSE](LICENSE)). Reasons: most content (contest-merged proofs, formal-conjectures dependency, Mathlib) is Apache-2.0; MIT and CC-BY-4.0 material can be redistributed inside an Apache-2.0 collection if its notices are kept (see [LICENSES/](LICENSES/)). Individual files keep the licence recorded in their header and in INDEX.tsv.

## Updates
`sync_repo.sh` re-checks the harvest, adds newly verified and licence-cleared declarations, rebuilds, regenerates the index and commits only if the build passes. Previously published files are never deleted silently.

Last generated: 2026-12-03 00:38 .
