# Pair-Marginal Extension and Fractional Clique Decompositions of Partite Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Suppose you build teams by choosing one person from each of several departments, and everyone on a team must already be able to work together. Can you schedule teams so that every workable pair spends exactly the same total time together? If every pair is workable, yes. This project shows how many pairs can be ruled out before the answer changes.

**The schedule survives far more missing pairs than was known.** With 10 departments, each person can be missing about 1 in 77 of the people in every other department. The best earlier general guarantee was 1 in 3,000, and it applied only to very large departments. Ours holds at every size. The advantage grows with the number of departments, and no result can improve on how our bound scales.

The same mathematics governs Latin squares, the grids behind balanced experiments, tournament schedules and error-correcting codes. We show that a set of partly filled, mutually compatible Latin squares can always be completed when the grid is large and no row, column or symbol is used too often. The engine is a general fact about probability. It says when separate rules for each pair of choices can be combined into one consistent random choice.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean proof](lean/Pair.lean) · [Formal statements only](lean/PalomarChallenge.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25760609) · [Hexagon](https://hexagonmath.org/abs/2612.11359)

## Key results

Let a graph have $r$ parts of $n$ vertices each. We assume that every vertex has the same number of neighbors in each other part, which is necessary. A *transversal clique* picks one vertex from each part, all joined to each other. A *fractional decomposition* gives these cliques nonnegative weights so that the weights over every edge add up to exactly 1.

Write $H_r=\tfrac13+\tfrac14+\cdots+\tfrac1{r-1}$ (so $H_3=0$) and $\widetilde D_r=8r-8+4H_r$. This $\widetilde D_r$ is always below $9r-8$ and is close to $8r$ for large $r$.

| Question | Answer | Valid for |
| --- | --- | --- |
| How large a fraction of each other part can a vertex miss, with a fractional decomposition still guaranteed? | $1/(9r-8)$, and even $1/\widetilde D_r$ | every $r\ge3$ and every $n$ |
| Can the order $1/r$ be improved? | No. Some graphs with missing fraction $1/(r-1)$ have no transversal clique | every $r\ge3$ |
| When do prescribed pair probabilities come from one joint law? | When each is at most $1+\frac{1}{4r-5+2H_r}$ times its value under independence | every $r\ge3$ |
| When can the edges be split *exactly* into cliques? | At the same missing fraction $1/\widetilde D_r$ | fixed $r\ge4$, large $n$ |
| When can $r-2$ partly filled, mutually orthogonal Latin squares be completed? | When each row, column and symbol is used at most $n/(10r)$ times | fixed $r\ge4$, large $n$ |
| What if every used cell is already filled in all $r-2$ squares? | Up to $n/\widetilde D_r$ uses are allowed | fixed $r\ge4$, large $n$ |

In the Latin square rows, a cell counts once however many of the squares fill it. The exact load that our proof allows for partly filled cells is $\frac{n}{\widetilde D_r}\bigl(1-\frac{r-1}{\widetilde D_r}\bigr)$, which approaches $\frac{7n}{64r}$ as $r$ grows.

The previous general bound, by [Longbrake, Simkin, Yepremyan and Zheng](https://arxiv.org/abs/2611.08432) in 2026, allowed a missing fraction of $1/(30r^2)$ for large $n$.

| Parts $r$ | Previous missing fraction | This work | Improvement |
| ---: | ---: | ---: | ---: |
| 4 | 1/480 | 1/25.33 | 18.9× |
| 10 | 1/3,000 | 1/77.32 | 38.8× |
| 20 | 1/12,000 | 1/160.19 | 74.9× |
| 100 | 1/300,000 | 1/806.71 | 371.9× |

Those authors note that their constant 30 can be lowered to 18, which would multiply the last column by 3/5. For three parts, stronger bounds are already known.

The paper also covers graphs without parts, decompositions into smaller patterns, transversal designs, orthogonal arrays, Sherali–Adams relaxations and copulas.

## The idea

A random team can be described one pair at a time. The difficulty is making all the pairs come from a single random choice. We solve this for three departments with a small system of linear equations. We then fix the person from the first department and repeat with the rest. Each step moves the pair probabilities only slightly further from independence, so the process can run through all $r$ departments before the margin is used up.

## Verification and reproducibility

Install [elan](https://github.com/leanprover/elan), Python 3.12 and [Tectonic](https://tectonic-typesetting.github.io), then run:

```sh
(cd lean && lake exe cache get)   # first time only: downloads compiled Mathlib
./verify_all.sh
```

The script does the following.

- It builds the proof in Lean 4.37.0 with warnings treated as errors, and lists the axioms used. These are only Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`.
- It replays the compiled proof through the Lean kernel with `leanchecker`.
- It runs `lake comparator`, which confirms that the proved theorems match a separate file containing only definitions and statements.
- It checks the paper's identities, inequalities and comparison table in exact fractions, with no rounding.
- It rebuilds the PDF and fails on any typesetting warning.

Comparator needs the Linux tool `bubblewrap`. On a Mac, `COMPARATOR_NO_SANDBOX=1 ./verify_all.sh` includes that step without a sandbox. New logs go to `tmp/`. The logs of the released run are in [`receipts/`](receipts/), and the [verification report](REPORT.md) explains them.

## Repository structure

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | The manuscript, in LaTeX and PDF |
| [`lean/Pair/`](lean/Pair/) | The formal proof, in Lean 4.37.0 with Mathlib v4.37.0 |
| [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) | Definitions and theorem statements, with the proofs left out |
| [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean) | The same six statements, each proved from the library |
| [`scripts/`](scripts/) | Exact-arithmetic checks and the log checker |
| [`receipts/`](receipts/) | Logs from the released run |

## About

**What is formally verified.** Lean checks the pair-probability theorem, the fractional decomposition at both $1/(9r-8)$ and $1/\widetilde D_r$, the example at $1/(r-1)$, and the conclusion that $1/r$ is the right order.

**What is proved only in the paper.** The exact decompositions, Latin squares and designs combine our bound with a published theorem of [Barber, Kühn, Lo, Osthus and Taylor](https://arxiv.org/abs/1603.01043) (Corollary 1.6). "Large $n$" there has no explicit value. The remaining applications are also proved in the paper and not in Lean. The best constant in front of $1/r$ is still unknown. The work has not been peer reviewed.

**AI assistance.** James Kurz used AI assistance to develop and review the argument, write the Lean proof and prepare the manuscript.

**Licenses.** The repository is under the [MIT license](LICENSE). The manuscript is under [CC BY 4.0](paper/LICENSE.md).
