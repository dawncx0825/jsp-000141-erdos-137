# Erdős problem 137 in Lean

[The main theorem](src/UpFinalSolution.lean) proves that no product of three or more consecutive positive integers is powerful. [Audit.lean](Audit.lean) checks the equivalent formulation using only divisibility, powers, primes and the interval product.

See the [verification record](AUDIT.md) for the checks run on this version.

## Mathematical companion

Xiru An, [*A prime of multiplicity one in every product of three or more consecutive positive integers*](Erdos-137-Lean.pdf), 17 December 2026. [LaTeX source](Erdos-137-Lean.tex) · [Correspondence table](Correspondence.md)

Theorem 1 is the witness statement. Sections 2 and 3 treat lengths up to twelve and all larger lengths. Sections 4 and 5 prove the height estimate used in Section 2 and construct the simultaneous trials. Section 6 concludes the argument and relates the formulations. Appendix A links the formal results to the [proof commit](https://github.com/dawncx0825/jsp-000141-erdos-137/commit/440bfff66c97b0fa8dfd8b6299a359ba4e201a54). Each reference in the text and index points to a source line at that commit. The prose relies on the linked formal lemmas and the detailed certificate data. The first preprint uses a different calculation at lengths 13 through 17.

Xiru An directed the work. OpenAI Codex and parallel agents prepared this exposition and performed internal comparisons with the Lean sources. The contribution statement in Section 6 and the credits below apply. To typeset a copy, run `tectonic Erdos-137-Lean.tex` in a separate directory containing the manuscript source.

## Reproduction

Use a fresh checkout with elan, Bash, Git and Python 3.10 or newer on a 64-bit Linux system. The project pins Lean 4.34.1 and mathlib. Internet access is needed to fetch the toolchain, mathlib and its dependencies. All other Lean source dependencies are included.

From the repository root run

```sh
cd Lean
bash verify.sh
```

The command checks the file hashes, fetches the mathlib cache, compiles the import closure of `UpFinalSolution` with Lean, checks the build records and runs the explicit statement and axiom audit. [replay.py](replay.py) drives the Lean compiler one module at a time. It checks dependencies and reuses matching local outputs on subsequent runs. Use `bash verify.sh --fresh` to recompile the project modules. The default is two concurrent compiler jobs. Set `JOBS=1` for a memory-constrained machine. The finite certificates are large and a first build can take hours. The compiler writes its outputs to `obj/` and one log per module to `logs/`.

The project also includes a Lake configuration for `lake build UpFinalSolution`. The script above checks the source manifest and the printed axiom lists in addition to building the proof. Each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. This is a check of transitive axiom dependencies. It does not determine attribution or priority.

## Reading the proof

- [Basic definitions](src/Erdos137/Basic.lean) and [statement equivalences](src/UpFinalCloseStatement.lean) fix the arithmetic question.
- [Finite certificates](src/Erdos137/FiniteDone.lean) and [the arithmetic reduction](src/Application.lean) connect the explicit computations to the height estimates.
- [Parameter and row selection](src/UpFinalPlanJoint.lean), [the construction for each grid](src/UpFinalSheetPartMake.lean) and [the final assembly](src/UpFinalPlanSheet.lean) supply the analytic input.
- [The reduction](src/UpFinalCloseQuant.lean) and [the final answers](src/UpFinalSolution.lean) discharge the remaining hypotheses.

## Formalization and attribution

[Xiru An](https://github.com/dawncx0825) initiated and directed this project, supplied preliminary work on centres with prime exponents at least three and directed the Lean formalization. The [mathematical contribution statement](https://github.com/dawncx0825/jsp-000141-erdos-137/blob/fa8a96390240e6954f7cbcb3d6704800e3310b6e/README.md#contributions-and-review) belongs to the preprint of 15 December 2026. The subsequent formalization is submitted separately. Under Xiru An’s direction, OpenAI Codex, including parallel agents, developed the Lean arguments, certificates and verification tools. Agents in Antigravity contributed to the final construction and its checks. The project used both systems to write and debug proof code. No independent human review, priority determination or award decision is claimed.

[Theorem 1](../Erdos-137.pdf) has three Lean formulations in [`src/UpFinalSolution.lean`](src/UpFinalSolution.lean#L14-L33). The main theorem `Erdos137.erdos_137` rules out a powerful product on `(n,n+k]` for every natural `n` and every `k ≥ 3`. The witness theorem `Erdos137.erdos_137_prime` exhibits a prime of multiplicity one for every positive start `a = n+1`. The theorem `Erdos137.erdos_137_formal_conjectures` negates the local transcription of the reference question. [The equivalences](src/UpFinalCloseStatement.lean#L20-L93) include the endpoint `n = 0`.

The formal proof establishes the result of the paper. Its reductions need not follow the paper line by line. In particular, the Lean proof supplies the [grid construction](src/UpFinalPlanSheet.lean) using [`make_sheets`](src/UpFinalSheetPartMake.lean) and then applies the [reduction to the grid condition](src/UpFinalCloseQuant.lean#L469-L472). The finite checks for the paper are separately reproducible with [the top-level script](../verify.sh).

### Sources and reuse

- The first question in [Erdős Problem 137](https://www.erdosproblems.com/137) fixes the range `k ≥ 3`. The [Formal Conjectures Authors’ statement](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/137.lean#L31-L38) and [definitions of `Nat.Full` and `Nat.Powerful`](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjecturesForMathlib/Data/Nat/Full.lean) are the sources for the local statement comparison. The proof imports no open conjecture.
- The paper uses OpenAI’s [*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026), Theorems 2.1 and 10.2 and Lemmas 2.4 and 10.3, and [*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026), especially §15 and the enumeration in §16. [Steven Kearney and the credited contributors](https://github.com/steven-khimba/palomar137/tree/60110e1ac1320ac240488b3ea7ffed41cd544f03) studied long blocks and finiteness of the possible exceptional pairs.
- The entry theorem imports 3,564 project and bundled Lean modules counting the entry file itself. Of these, 921 files in [`src/OAI`](src/OAI) come from [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI) under the [Apache License 2.0](LICENSE-OAI). These include the Beal spectral work. Additional adaptations identify their sources in the file headers, for example [`GeomShared.lean`](src/GeomShared.lean#L5-L8), [`NeutralPeriods.lean`](src/NeutralPeriods.lean#L1-L5) and [`UpTapRecover.lean`](src/UpTapRecover.lean#L2-L3).
- The 80 files in [`src/JSP300`](src/JSP300) are reused from [Xiru An’s earlier JSP-000300 formalization](https://github.com/dawncx0825/JSP-000300-Lean/tree/d1344db5b7ea267daa381975388b9969ba17aa5e/JSP300). See its [attribution statement](https://github.com/dawncx0825/JSP-000300-Lean/blob/d1344db5b7ea267daa381975388b9969ba17aa5e/ATTRIBUTION.md). A further 38 modules reuse work from that project’s relative directory. The earlier work retains its original credits.
- [Lean 4.34.1](lean-toolchain), [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and the [Lake dependency manifest](lake-manifest.json) specify the remaining build environment. The [source hashes](SHA256SUMS) identify the bundled files.
