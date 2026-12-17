import UpChebPlaces
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : J → ↥m.s → ℕ) (ρ s : ℝ)
local notation "C" => chunk ρ s m φ

def chosen := univ.biUnion C

local instance : Nonempty ↥m.s := ⟨⟨1,m.start⟩⟩

def assignment (v : FinPlace E) :=
  Classical.epsilon (fun i => v ∈ C i)

variable (hin : Function.Injective φ) (hρ : 1 ≤ ρ) (hs : 0 < s)

include hin hρ hs in
theorem assigns {v : FinPlace E} {i : J × ↥m.s} (hv : v ∈ C i) :
    assignment m φ ρ s v = i := by
  have he : v ∈ C (assignment m φ ρ s v) := Classical.epsilon_spec (show ∃ j, v ∈ C j from ⟨i,hv⟩)
  by_contra hn
  exact disjoint_left.mp (chunk_disjoint ρ s m φ hin hρ hs (Set.mem_univ _)
    (Set.mem_univ _) hn) he hv

def indexOf (v : FinPlace E) : J := (assignment m φ ρ s v).1
def poleOrder (v : FinPlace E) : ℕ :=
  A (indexOf m φ ρ s v) (assignment m φ ρ s v).2

include hin hρ hs in
theorem part_eval (j : J) :
    polePortion (chosen m φ ρ s) (poleOrder m φ A ρ s) (indexOf m φ ρ s) j =
      ∑ x, (A j x:ℝ)*weighted (C (j,x)) (fun v => log v.resPrime.val) := by
  unfold polePortion weighted chosen
  rw [sum_filter,sum_biUnion (by simpa using chunk_disjoint ρ s m φ hin hρ hs),
    Fintype.sum_prod_type,sum_eq_single j]
  · refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have he := assigns m φ ρ s hin hρ hs hv
    simp only [indexOf,he, ite_true,poleLog,poleOrder]
    ring
  · intro k _ h
    exact sum_eq_zero fun x _ => sum_eq_zero fun v hv =>
      ite_eq_right (by simpa only [indexOf,assigns m φ ρ s hin hρ hs hv] using h)
  · simp

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.part_eval
