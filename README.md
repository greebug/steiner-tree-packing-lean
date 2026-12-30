# Packing Steiner trees under terminal cut conditions

[Report (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Lean checks](Witness.lean) · [Statement map](STATEMENT_MAP.md)

**Version 1.0.0 · AI-generated research report.** The packing bounds have been checked in Lean. Independent human review and priority confirmation remain open. The full Kriesell conjecture is **not solved**.

In a finite undirected multigraph with a nonempty set of terminals, suppose every cut with terminals on both sides contains at least the indicated number of edges. The following bounds suffice to pack edge-disjoint trees spanning all terminals.

| Number of trees | Sufficient cut size | Lean declaration |
|---|---|---|
| 2 | 6 | `Kriesell.claimA` |
| k ≥ 3 | least odd integer ≥ 124k/25 | `Kriesell.claimC` |
| k ≥ 3, intermediate result | least odd integer ≥ 5k, or any larger odd integer | `Kriesell.claimB`, `Kriesell.allOdd` |

The conjectured sufficient size is 2k. For two trees this leaves a gap between four and six. No optimality claim is made.

## Who did the work

Jesse VanNewkirk commissioned the research, set goals and chose which projects to continue. Gemini Neon and its agents developed the mathematics, wrote the Lean proofs and drafted the manuscript. ChatGPT Astra helped plan runs, reviewed results and edited the report and package. No human authorship of the mathematics, code or text is claimed.

Please cite the project title, version and permanent release link, retaining this division of credit. Please report earlier results, statement discrepancies and errors through repository issues with a reference or a reproducible example.

## What to check

Start with [the definitions](Kriesell/Pilot.lean) through line 255. Edges have identities, loops and parallel edges are allowed, and the hypothesis concerns only cuts separating terminals. Trees may share vertices. With one terminal, repeated edgeless trees are allowed. Compare these definitions with Theorems 1.2 and 1.3. The [map](STATEMENT_MAP.md) distinguishes different proof routes and prose-only statements.

## Reproducing the Lean 4 Verification (Single-Threaded, Offline)

Requirements: Lean `v4.37.0` (matching `lean-toolchain`; installed via `elan`). Once the toolchain is installed the build works offline without external packages.

Run from the root of this package directory:

### PowerShell (Windows)
```powershell
$env:LEAN_NUM_THREADS = "1"
lake build
lake env lean -j1 Witness.lean
```

*(If your Lean 4.37.0 `lake` binary is not on `PATH`, invoke it directly from your `elan` toolchain bin directory, e.g., `$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lake.exe`.)*

### POSIX Shell (Linux / macOS)
```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 Witness.lean
```

### Expected Output & Standard Axiom List

- `lake build` compiles all 23 library modules (`Kriesell.Pilot` through `KriesellBC`) with exit code 0 and no warnings.
- `lake env lean -j1 Witness.lean` exits with code `0` and reports strictly Lean's three standard axioms:
  ```text
  'Kriesell.claimA' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kriesell.claimB' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kriesell.claimC' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kriesell.allOdd' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  There are zero custom `axiom` declarations, zero `sorry`/`admit`, zero `native_decide`/`ofReduceBool`/`ofReduceNat`, and zero `unsafe`/`implemented_by`/`extern` declarations across all 24 Lean files.

---

## Build the paper

Keep `lift.tex` and `ports.tex` beside `paper.tex` for Figures 1 and 2. From the paper directory, run `tectonic --untrusted paper.tex`. Add `--only-cached` for an offline build once Tectonic has the required resources. The supplied PDF was built with Tectonic. A rebuild may differ at the byte level.

## Integrity

`SHA256SUMS` covers every other packaged file. In an unchanged extraction, run `sha256sum -c SHA256SUMS` on Linux. Checksums identify a version. They do not establish priority, authorship or correctness.

## Credit and reuse

Please cite *Packing Steiner trees under terminal cut conditions*, Steiner tree packing project, v1.0.0, with a link to the tagged release and the roles above.

- The Lean sources, toolchain and Lake configuration, manifest and Git settings use [Apache 2.0](LICENSE). Preserve applicable notices, include the license and mark changed files when redistributing modifications. See [NOTICE](NOTICE).
- The report, figures, LaTeX, README, statement map and citation metadata use [CC BY 4.0](LICENSE-CC-BY-4.0). Give credit to the project, link to the source and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes.

These grants cover only rights available to the project. Third-party material remains subject to its own terms. No exclusive rights in the mathematical results are claimed.
