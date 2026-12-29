# Verification report

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

The release passed `./verify_all.sh` with freshly built project modules. Every command exited 0, with zero warnings and zero errors. On the release machine, a Mac, the Comparator step ran without its Linux sandbox and printed the notice quoted below.

## Reproduction

Run `./verify_all.sh` from the repository root. To check the distributed files first, run `shasum -a 256 -c SHA256SUMS`. Each run writes its logs to a new directory under `tmp/` and leaves the released [receipts](receipts/) unchanged. The Lean checks and the document checks run side by side with one worker thread each.

The recorded run used Apple silicon, [Lean 4.37.0](receipts/lean.log), [Lake](receipts/lake.log), Mathlib v4.37.0 at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, Python 3.12 and [Tectonic](receipts/tectonic-version.log).

## Lean

| Command | Result | Log |
| --- | --- | --- |
| `lake build --wfail` | 16 freshly built project modules, no warnings | [Build](receipts/build.log) |
| `lake env lean Audit.lean` | Six main theorems, each using only the three standard axioms | [Axioms](receipts/axioms.log) |
| `lake env leanchecker -v Pair` | All 16 modules replayed through the kernel against their imports | [Replay](receipts/replay.log) |
| `lake build --wfail PalomarChallenge PalomarSolution` | Statement file and solution built | [Interfaces](receipts/interfaces.log) |
| `lake comparator` | Six statements match and the kernel accepts the solution | [Comparator](receipts/comparator.log) |

The axiom audit prints the following.

```text
'PairExtension.pairExtensionLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairExtension.pairExtensionHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairExtension.Partite.decompositionLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairExtension.Partite.decompositionHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairExtension.Partite.noDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairExtension.Partite.optimalOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[PalomarChallenge](lean/PalomarChallenge.lean) imports only Mathlib. It restates the definitions and has six deliberate statement holes, which no proof file uses. [PalomarSolution](lean/PalomarSolution.lean) supplies the six proofs. The [metadata](lean/formalization.yaml) passed [validation](receipts/metadata.log) against the [v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json).

Comparator uses bubblewrap, which exists only on Linux. The recorded run used `COMPARATOR_NO_SANDBOX=1`, which passes `--inadvisably-no-sandbox`. It printed this notice and verdict.

```text
WARNING: Sandbox disabled, this run is not trustworthy.
Lean default kernel accepts the solution
Your solution is okay!
```

Without that variable the script skips Comparator on a machine that lacks bubblewrap, and says so. No registry verification or peer review is claimed.

## Arithmetic

The [exact verifier](scripts/verify_polynomials.py) makes [37 checks](receipts/polynomials.log) in rational arithmetic.

- **Polynomial identities.** These are the cleared inequalities, the four positive certificates, the harmonic step and the graph scaling.
- **Exact decomposition.** With $B=4r-5+2H_r$, $D=2B+2$ and $E=D-\frac12$, the identity $(E-1)^2=B(2E-1)+\frac14$ gives the strict slack for every $r$. The script also confirms the slack directly for $3\le r\le400$.
- **Latin squares.** The counting inequality is checked with its integer floors for $4\le r\le40$ and 500 consecutive values of $n$ from the stated starting point $2DE$. The simple load bounds are checked for $4\le r\le400$. The paper proves both in general.
- **Table 1.** Every printed entry is compared with the exact fraction and with the LaTeX source.

## Manuscript

[Tectonic](receipts/tectonic.log) produced 11 US Letter pages with no warnings, no overfull or underfull boxes, no missing characters and no undefined references ([final TeX pass](receipts/paper.log)). All 28 font subsets are embedded ([fonts](receipts/fonts.log), [metadata](receipts/pdfinfo.log)). Every page was rendered and inspected. The PDF has 164537 bytes and SHA-256 `eac70b06282edc38fcbf1b0f7a59603f42d8563a01db3069b5d05dcaee8142bd`.

## Scope

Lean verifies both pair-extension theorems, both fractional decomposition bounds, the obstruction at $1/(r-1)$ and the order $1/r$.

The paper alone proves the slightly stronger condition (2), the comparison of the two denominators, the order of the density cap and everything in Sections 6–8. The exact decompositions, Latin squares and designs also use [Barber et al., Corollary 1.6](https://arxiv.org/abs/1603.01043), for fixed $r\ge4$ and sufficiently large $n$ with no explicit bound.
