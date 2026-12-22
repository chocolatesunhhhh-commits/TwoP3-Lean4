# Lean 4 formalization for the 2P3-complement-free, odd-hole-free coloring theorem

This project proves the revised manuscript's **Theorem 1.4** and **Theorem 1.3** for arbitrary finite simple graphs. The main theorem uses one explicitly accepted external mathematical input: the chromatic consequence of the Strong Perfect Graph Theorem (SPGT). The manuscript's structural theorem, attachment analysis, tail arguments, cutset construction, and local coloring extensions are proved in the project.

We used ChatGPT (OpenAI) to help generate the Lean 4 code from the mathematical arguments in the manuscript. The two final statements match Theorems 1.3 and 1.4 in the current revision. Some local case analyses use finite certificates checked by Lean. The project does not follow every line of the written proofs.

## Repository version

This repository package was prepared on December 22, 2026. It uses the
journal-independent module prefix `TwoP3Formal` and namespace `TwoP3`.
All 132 Lean source files differ from the supplied upstream package only by
the consistent renaming of those identifiers. The AI-use statement above
is unchanged.

The upstream package includes a successful full-build record. This packaging
run checked the source correspondence, imports, configuration and file manifest;
it did **not** rerun the Lean compiler. See `VERIFICATION.md` for the distinction
between the upstream evidence and this release's checks.

## Main theorems

Import `TwoP3Formal` and check:

```lean
example : TwoP3.Theorem14 := TwoP3.theorem14
example : TwoP3.Theorem13 := TwoP3.theorem13
```

Neither endpoint takes an unproved structural input. The proof entry point is `TwoP3Formal/FinalTheorems.lean`.

For a finite simple graph G with no induced complement of 2P3 and no odd hole, `Theorem13` states

- chi(G) <= omega(G) + 1;
- equality holds exactly when omega(G) >= 3 and G contains an induced complement(C7) joined to K_(omega(G)-3).

`Theorem14` retains the full structural conclusion. If G also contains an induced seven-antihole and has no compliant cutset, `StructuralDecomposition` supplies an actual induced core consisting of the seven bags of a heptagram or an eleven-bag T11-type graph. Every vertex of the core is adjacent to every vertex of its complement. That complement has an actual complete multipartite presentation with omega(G)-3 nonempty parts. The record supplies an isomorphism to the complete join. Zero parts force the factor to be empty.

## Trust boundary

The only added mathematical axiom is in `TwoP3Formal/AcceptedSPGT.lean`:

```lean
axiom accepted_strongPerfectGraph : StrongPerfectGraphInput
```

This is Theorem 1.1 of the manuscript. It states that a finite graph with no odd hole and no odd antihole has equal chromatic and clique numbers. **This project does not formalize the proof of SPGT.**

The expected final kernel dependencies, translated from the upstream audit
to the current names, are:

```text
TwoP3.heptagram_attachment_cutset:
  propext, Classical.choice, Quot.sound
TwoP3.theorem14:
  propext, Classical.choice, Quot.sound
TwoP3.theorem13:
  propext, Classical.choice, TwoP3.accepted_strongPerfectGraph, Quot.sound
```

The axioms `propext`, `Classical.choice` and `Quot.sound` are standard Lean foundations. There are no `sorry` or `admit` placeholders, no additional mathematical axioms, and no `native_decide` or unsafe proof code. Earlier modular interfaces such as `theorem13_of_inputs` are retained as reusable deduction lemmas; the final endpoints supply their structural premises with actual proofs.

## Reproduce the checks

Pinned versions:

- Lean **4.19.0**, specified by `lean-toolchain`.
- mathlib commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**, specified by `lakefile.toml` and `lake-manifest.json`.

Install Lean through [elan](https://github.com/leanprover/elan), Git and Python 3.
The commands `lean`, `lake`, `git`, and a Python 3 launcher must be available
in the terminal. Run the following from the directory containing `lakefile.toml`.
Keep the supplied `lake-manifest.json` to retain the dependency versions.
An initial run needs internet access to obtain the toolchain and dependencies.

### Windows PowerShell

```powershell
py -3 scripts/get_cache.py
if ($LASTEXITCODE -ne 0) { throw "Dependency cache download failed." }
py -3 scripts/check_project.py
if ($LASTEXITCODE -ne 0) { throw "Project verification failed." }
lake env lean TwoP3Formal/Audit.lean
if ($LASTEXITCODE -ne 0) { throw "Theorem dependency audit failed." }
```

If your Python installation provides `python` instead of `py -3`, use `python`
in the first two commands.

### Linux or macOS

```bash
python3 scripts/get_cache.py &&
python3 scripts/check_project.py &&
lake env lean TwoP3Formal/Audit.lean
```

The cache helper downloads the mathlib modules imported by the project and
their dependencies. It uses Python's standard library and works without `awk`.
The checker builds all 132 project modules in dependency order, runs the default
Lake build, checks the closed theorem types, scans proof sources for placeholders
and unauthorized axioms, and processes the 43 theorem dependency checks in
`TwoP3Formal/Audit.lean`. It writes a new `validation.txt`, `build_modules.json`
and per-module files in `build_logs/`. The sequential build limits peak memory
during the finite certificate checks. The Lean kernel checks these certificates.

Those output files are generated locally and are excluded from version control.
They are not included as pre-existing verification results in this package.

No graph-size bound is imposed. `FinGraph` carries an arbitrary natural-number
order. Fixed finite computations concern seven or eleven bag indices and local
witness configurations; theorems lift the certificates to arbitrary bag sizes,
outside components, and path lengths.

## File guide

- `TwoP3Formal/FinalTheorems.lean`: closed attachment theorem, structural theorem, and main theorem.
- `TwoP3Formal/StructuralClassification.lean`: full structural target, with the actual basic core and multipartite factor.
- `TwoP3Formal/NormalizedLocalExtension.lean`: actual component coloring extension agreeing with one fixed core coloring.
- `TwoP3Formal/ComponentExtensionTransport.lean`: rotation/reflection without changing the fixed coloring.
- `TwoP3Formal/ComponentGluing.lean`: actual component gluing and compliant separation.
- `TwoP3Formal/PathObstructionTheorem.lean`: complete corrected path-obstruction theorem from Appendix A.3.
- `TwoP3Formal/AcceptedSPGT.lean`: the sole external mathematical input.
- `TwoP3Formal/Audit.lean`: final theorem and dependency checks; a local run writes `validation.txt`.
- `PROOF_MAP.md`: detailed manuscript-to-code map, including Sections 4–6 and Appendices A.1–A.3.

## Version and verification

The proof development began with the manuscript of December 10, 2026. The result
numbers in `PROOF_MAP.md` are inherited from the supplied package and refer to
that manuscript revision. The manuscript hashes in `RELEASE_MANIFEST.json` are
upstream metadata; the manuscript files themselves are not part of this repository
and were not checked again during packaging.

This release changes the module prefix and namespace consistently. No other
changes were made to the Lean source text. `VERIFICATION.md` summarizes the
upstream build evidence and the scope of this release's checks.
`PACKAGING_CHECKS.txt` records the checks actually run during packaging.
`RELEASE_MANIFEST.json` contains the new file hashes, excluding itself.

`GITHUB_UPLOAD_ZH.md` gives Windows upload instructions, including browser batches
that preserve the source directory. Uploading the repository does not run Lean
automatically; use the reproduction commands above to produce a fresh build report.
