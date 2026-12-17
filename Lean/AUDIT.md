# Verification record for Erdős problem 137

On 17 December 2026 we checked the proof with Lean 4.34.1 on x86-64 Linux. The incremental build compiled changed modules and reused previously compiled dependencies. The dependency graph of [the entry file](src/UpFinalSolution.lean) contains 3,564 bundled modules, including the entry file, with 6,616 local import edges. The build records cover all 3,564 modules. The 3,100 axiom reports in this graph used only the three standard axioms listed below.

We also replayed the declarations in all 113 `UpFinal*` modules with Lean's kernel against their imports. This count covers the final construction. It does not establish a separate replay of every dependency.

For a second check we used Lake with local copies of the nine dependencies at the revisions in [the manifest](lake-manifest.json). The build plan matched the one above. [Audit.lean](Audit.lean) imported the compiled result, proved the statement with the prime divisibility condition written out, and checked the axioms. This check reused the compiled proof. The [reproduction instructions](README.md#reproduction) describe how to rebuild from source.

## Output of Audit.lean

```text
def Erdos137.Powerful : ℕ → Prop :=
fun v => ∀ p ∈ v.primeFactors, p ^ 2 ∣ v
Erdos137.erdos_137 : ¬∃ k, 3 ≤ k ∧ ∃ n, Erdos137.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)
Erdos137.erdos_137_prime (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) :
  ∃ p, Nat.Prime p ∧ p ∣ ∏ i ∈ Finset.range k, (a + i) ∧ ¬p ^ 2 ∣ ∏ i ∈ Finset.range k, (a + i)
erdos137_explicit :
  ¬∃ k, 3 ≤ k ∧ ∃ n, ∀ (p : ℕ), Nat.Prime p → p ∣ ∏ x ∈ Finset.Ioc n (n + k), x → p ^ 2 ∣ ∏ x ∈ Finset.Ioc n (n + k), x
'Erdos137.erdos_137' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos137.erdos_137_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos137.erdos_137_formal_conjectures' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos137_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
```
