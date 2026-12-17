import ScalarBasisBound
import ScalarSlow
import ScalarSplitMetric

/- Sum all main components. A unit input uses a single component,
so this summation causes no loss in the individual row estimate. -/
namespace Erdos137.Scalar.Frame
open Erdos137.Relative NumberField Matrix Finset Module
open scoped Classical MatrixOrder ComplexOrder
noncomputable section

variable {E I M J : Type} [Field E] [Fintype I] [Fintype M] [Fintype J]
    [DecidableEq J] {A : I → Type} [∀ i, Fintype (A i)]

theorem blocks_cost (v : InfinitePlace E) (B : Matrix M M ℂ) (x : M ⊕ J → E) :
    cost v (blocks J B) x = cost v B (x ∘ Sum.inl) + fieldSq v (x ∘ Sum.inr) := by
  rw [cost,blocks,vecMul_fromBlocks,vecMul_zero,vecMul_zero,vecMul_one,zero_add,add_zero,
    sq,Fintype.sum_sum_type]
  rfl

variable (F : ∀ i, (A i → E) →ₗ[E] ((M → E) × (A i → E)))

def pick (i : I) : ((Σ j,A j) → E) →ₗ[E] (A i → E) :=
  LinearMap.pi fun j => LinearMap.proj ⟨i,j⟩

def mergeAll : ((Σ i, A i) → E) →ₗ[E] (M ⊕ (Σ i, A i) → E) where
  toFun x := Sum.elim (∑ i, (F i (pick i x)).1) (fun a => (F a.1 (pick a.1 x)).2 a.2)
  map_add' x y := by
    funext z
    cases z <;> simp [sum_add_distrib]
  map_smul' c x := by
    funext z
    cases z <;> simp [← Finset.smul_sum]

variable [∀ i, DecidableEq (A i)]

def atom (i : I) (a : A i) : (Σ l,A l) → E := Pi.single ⟨i,a⟩ 1

def basisRow (a : Σ i, A i) := mergeAll F (atom (E:=E) a.1 a.2)

omit [Fintype I] [Fintype M] [∀ i, Fintype (A i)] in
theorem own_atom (i : I) (a : A i) :
    pick i (atom (E:=E) i a) = Pi.single a 1 := by
  funext j
  change atom (E:=E) i a ⟨i,j⟩ = _
  by_cases h : j = a
  · subst j; simp [atom]
  · have h' : (Sigma.mk i j : Σ l,A l) ≠ ⟨i,a⟩ := by simpa using h
    simp [atom,Pi.single_eq_of_ne h',Pi.single_eq_of_ne h]

omit [Fintype I] [Fintype M] [∀ i, Fintype (A i)] in
theorem other_atom {i l : I} (a : A i) (h : l ≠ i) :
    pick l (atom (E:=E) i a) = 0 := by
  funext j
  have h' : (Sigma.mk l j : Σ l,A l) ≠ ⟨i,a⟩ := fun e => h (congrArg Sigma.fst e)
  change atom (E:=E) i a ⟨l,j⟩ = _
  exact Pi.single_eq_of_ne h' _

omit [Fintype M] [∀ i, Fintype (A i)] in
theorem main_atom (i : I) (a : A i) :
    basisRow F ⟨i,a⟩ ∘ Sum.inl = (F i (Pi.single a 1)).1 := by
  change (∑ l, (F l (pick l (atom i a))).1) = _
  rw [Fintype.sum_eq_single i (fun l hl => by simp [other_atom a hl]),own_atom]

omit [Fintype M] in
theorem residue_atom (v : InfinitePlace E) (i : I) (a : A i) :
    fieldSq v (basisRow F ⟨i,a⟩ ∘ Sum.inr) = fieldSq v (F i (Pi.single a 1)).2 := by
  change (∑ l : Σ l, A l, ‖v.embedding ((F l.1 (pick l.1 (atom i a))).2 l.2)‖^2) = _
  rw [Fintype.sum_sigma,Fintype.sum_eq_single i (fun l hl => by simp [other_atom a hl])]
  simp only [own_atom,fieldSq]

theorem atom_cost (v : InfinitePlace E) (B : Matrix M M ℂ) (i : I) (a : A i) :
    cost v (blocks (Σ j, A j) B) (basisRow F ⟨i,a⟩) =
      cost v B (F i (Pi.single a 1)).1 + fieldSq v (F i (Pi.single a 1)).2 := by
  rw [blocks_cost,main_atom,residue_atom]

omit [Fintype M] [Fintype I] in
theorem fieldSq_atom (v : InfinitePlace E) (i : I) (a : A i) :
    fieldSq v (Pi.single a (1:E)) = 1 := by
  rw [fieldSq,Fintype.sum_eq_single a (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

end
end Erdos137.Scalar.Frame
