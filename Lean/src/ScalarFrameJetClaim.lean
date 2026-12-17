import ScalarFrameJetTest

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [NumberField E] [DecidableEq I]
  [DecidableEq J] [Fintype I] [Fintype J] {n : ℕ}
  (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)

theorem bound_matrix {B : ℝ} (hb : 1 ≤ B)
    (hL : ∀ i (v : E →ₐ[ℚ] ℂ) j, ‖v (L i j:E)‖ ≤ B) :
    ∀ i (v : E →ₐ[ℚ] ℂ) j, ‖v ((pureMatrix L i j : 𝓞 E):E)‖ ≤ B := by
  intro i v j
  have hz := (zero_le_one.trans hb)
  cases i <;> cases j <;>
    simp [pureMatrix, Matrix.one_apply, apply_ite, hz, hL]
  all_goals split <;> assumption

abbrev FeeIndex (I : Type) (n : ℕ) (J : Type) [Fintype I] [Fintype J] :=
  Fin (Fintype.card (I ⊕ Coordinates n J))

def item (q : I → ℕ) (N : ℕ) (i : FeeIndex I n J) :=
  pivotSum (fun j => pureMatrix L (arrange (pureKey I n o) j))
    (selectors E (outerOrder (Coordinates n J) q)) N i

def Due (q : I → ℕ) (N p d : ℕ) (b : FeeIndex I n J → ℕ) :=
  let R := fun j => pureMatrix L (arrange (pureKey I n o) j)
  let S := selectors E (outerOrder (Coordinates n J) q)
  ∀ i, b i ≤ N ∧ item L o q N i = b i ∧
    (0 < b i → ∃ x ∈ span (𝓞 E) (S (b i) ∪ initial R i.val),
      ∃ z : I ⊕ Coordinates n J → 𝓞 E, R i = x + (p:𝓞 E)^d • z)

theorem due_exists [IsGalois ℚ E] (q : I → ℕ) (N : ℕ)
    {B : ℝ} (hb : 1 ≤ B) (hL : ∀ i (v : E →ₐ[ℚ] ℂ) j, ‖v (L i j:E)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (h : (2*B)^(3^(Fintype.card (I ⊕ Coordinates n J))*finrank ℚ E) < p) (d : ℕ) :
    ∃ b, Due L o q N p d b := by
  choose b hb₁ hb₂ hb₃ using fun i => jet_unit (pureMatrix L) (pure_unit L)
    (arrange (pureKey I n o)) (outerOrder (Coordinates n J) q) N i hb
    (bound_matrix L hb hL) hp h d
  exact ⟨b,fun i => ⟨hb₁ i,hb₂ i,hb₃ i⟩⟩

theorem due_sum (q : I → ℕ) (N p d : ℕ) (b : FeeIndex I n J → ℕ)
    (h : Due L o q N p d b) (c : Option J) :
    let key := pureKey I n o
    (∑ i, if key (arrange key i) = o c+1 then (b i:ℝ) else 0) =
      ∑ k ∈ Finset.range N, pureAt n (coeRows L) q (k+1) o c := by
  intro key
  exact Eq.trans (sum_congr rfl fun i _ => congrArg
    (fun y : ℝ => if key (arrange key i) = o c+1 then y else 0)
    (h i).2.1.symm) (block_jets L o q N c)

end
end Erdos137.Scalar.Frame.Polar
