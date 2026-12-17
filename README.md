# Powerful products of consecutive integers

**Xiru An · 15 December 2026 · Research preprint**

[Read the paper](Erdos-137.pdf) · [LaTeX source](Erdos-137.tex) · [Erdős Problem 137](https://www.erdosproblems.com/137)

[Read the mathematical companion to the Lean proof](Lean/Erdos-137-Lean.pdf) · [Source](Lean/Erdos-137-Lean.tex) · [Index of formal results](Lean/Correspondence.md)

The companion of 17 December 2026 proves the same theorem following the Lean development. It describes the certificate checks and explains the different proof at lengths 13 through 17. The green reference numbers in the PDF link to the relevant declarations in the pinned proof.

Theorem 1 gives a negative answer to the existence question. For every positive integer a and every k ≥ 3, some prime divides a(a+1)⋯(a+k−1) exactly once. The length restriction matters since 8 × 9 is powerful.

## Proof and dependencies

- Sections 2–3 classify the integers N ≥ 2 for which every prime dividing N³−N exactly once belongs to {2, 3}. The list is 2, 3, 49. Six consecutive positions suffice for the covering step through length 12. A residue calculation and weighted search treat lengths 13–17.
- Section 4 assigns each prime to one term of maximum valuation and applies one rational mark to the whole block. This treats every length from 18 on. No search over starting points is needed for lengths at least 128.
- Section 5 gives reproduction details and the contribution statement.

The argument uses theorems from two OpenAI preprints of 14 December 2026, pinned below. Their underlying theory has not been independently verified here.

1. [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026), Theorems 2.1 and 10.2 and Lemmas 2.4 and 10.3.
2. [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026), especially Section 15. The Gaussian search adapts the enumeration method of Section 16.

See also [Steven Kearney's work with inputs from Left to Solve](https://github.com/steven-khimba/palomar137/tree/60110e1ac1320ac240488b3ea7ffed41cd544f03) on long blocks and finiteness. The existence question requires excluding the remaining finite set as well.

## Reproduce the finite computations

Use a POSIX shell, Python 3.9 or later with the standard library, and GCC or Clang with C++17, 128-bit integers and the count-trailing-zeros builtin. The script uses mktemp, cmp, tail and an executable temporary directory. It runs up to three CPU-intensive searches concurrently. No network access or external data is needed.

```sh
./verify.sh
```

A successful run ends with `All checks passed.` To select a compiler or temporary directory, set CXX or TMPDIR. To rebuild the PDF, run `tectonic Erdos-137.tex`. PDF metadata can vary between builds.

| Entry in proof/ | Check | Expected files |
| --- | --- | --- |
| constants.py, mixed.py | Rational bounds for the mixed orders and height table | Assertions in the scripts |
| small.cpp, odd.cpp | Centres divisible by 2 or 3 and nonsquare centres coprime to 6 | results/s62.log, results/o135.log |
| gauss.cpp, verify.py, combine.py | Gaussian search, surviving square centres and short covers | results/g84.txt |
| long.py, audit.py | Residue rules, independent marking and loop counts | certificates/rules17.txt |
| block.cpp, checkblocks.py | Enumerate all groups and eliminate 38,535 residual records | results/b80.log |
| interval.py, middle.cpp | Check every height endpoint for lengths 18–511 and all remaining starts | results/interval.txt, results/middle.log |

The script recomputes and compares the outputs. It does not check the proofs in the cited preprints or the mathematical reductions in the paper.

## Contributions and review

Xiru An initiated and directed this project and supplied preliminary work on centres with prime exponents at least three. OpenAI Codex, including parallel agents, developed the mathematical arguments, implemented and ran the searches, cross-checked the results and drafted the paper under that direction.

The [Lean formalization](Lean/README.md) gives the [negative answer and the prime witness](Lean/src/UpFinalSolution.lean#L14-L26) for every length at least three and every positive starting point. See the [reproduction instructions](Lean/README.md) and [formalization credits](Lean/README.md#formalization-and-attribution). The [original preprint and its computational evidence](https://github.com/dawncx0825/jsp-000141-erdos-137/tree/fa8a96390240e6954f7cbcb3d6704800e3310b6e) were submitted for mathematical review in [awards PR #5836](https://github.com/TheJustinSunPrize/awards/pull/5836).

The checks reported here are internal. No independent human review, priority determination or award eligibility is claimed.
