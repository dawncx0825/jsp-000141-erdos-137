import GeomNodeIteration
namespace Erdos137.Relative.Hermite
open Finset Filter
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]

structure ClosedFamily (A : (X → ℂ) → Prop) : Prop where
  const : ∀ z : ℂ, A (fun _ => z)
  add : ∀ {f g}, A f → A g → A (fun x => f x + g x)
  mul : ∀ {f g}, A f → A g → A (fun x => f x * g x)
  cont : ∀ {f}, A f → Continuous f
  approx : ∀ {f}, (∀ ε : ℝ, 0 < ε → ∃ g, A g ∧ ∀ x, ‖g x - f x‖ < ε) → A f

variable {A : (X → ℂ) → Prop} (h : ClosedFamily A)
namespace ClosedFamily
include h

theorem sub {f g} (hf : A f) (hg : A g) : A (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add hf (h.mul (h.const (-1)) hg)

theorem sum {f : I → X → ℂ} (hf : ∀ i, A (f i)) : A (fun x => ∑ i, f i x) := by
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using h.const 0
  | @insert a s ha ih => simpa only [sum_insert ha] using h.add (hf a) ih

theorem apply_mat {Z : X → Mat I} {y : X → Vec I}
    (hz : ∀ i j, A (fun x => Z x i j)) (hy : ∀ i, A (fun x => y x i)) (i : I) :
    A (fun x => run (Z x) (y x) i) :=
  h.sum (f:=fun j x => Z x i j * y x j) (fun j => h.mul (hz i j) (hy j))

theorem iterate_mem (N : Node I) {Z : X → Mat I} {y : X → Vec I}
    (hz : ∀ i j, A (fun x => Z x i j)) (hy : ∀ i, A (fun x => y x i))
    (n : ℕ) (i : I) : A (fun x => N.iterate (Z x) (y x) n i) := by
  induction n generalizing i with
  | zero => simp only [Node.iterate,Pi.zero_apply]; exact h.const 0
  | succ n ih =>
    simp only [Node.iterate,Pi.sub_apply]
    exact h.sub (hy i) (h.apply_mat hz (h.apply_mat (Z:=fun _ => N.C)
      (y:=fun x => N.iterate (Z x) (y x) n) (fun _ _ => h.const _) ih) i)

theorem solve [CompactSpace X] (N : Node I) {Z : X → Mat I} {y : X → Vec I}
    (hz : ∀ i j, A (fun x => Z x i j)) (hy : ∀ i, A (fun x => y x i))
    (hs : ∀ x, Strict (Z x)) (i : I) :
    A (fun x => N.solveJ (hs x) (y x) i) := by
  have cy : Continuous y := continuous_pi fun i => h.cont (hy i)
  obtain ⟨M,hM⟩ := (isCompact_range (continuous_size.comp cy)).bddAbove
  refine h.approx fun ε hε => ?_
  obtain ⟨n,hn⟩ := (N.uniform_inverse M hε).exists
  refine ⟨_,h.iterate_mem N hz hy n i,fun x => ?_⟩
  have hl (z : Vec I) : ‖z i‖ ≤ size z := by
    have ht := single_le_sum (s:=univ) (f:=fun j => ‖z j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [← dot_bar,← show energy z = dot z (bar z) from rfl,← size_sq] at ht
    exact le_of_sq_le_sq ht (size_nonneg _)
  exact (hl _).trans_lt (hn (Z x) (hs x) (y x) (hM ⟨x,rfl⟩))

end ClosedFamily
end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.ClosedFamily.solve
