import GeomSweepOrigin

noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite MvPolynomial
open scoped Classical ComplexConjugate
variable {K F X D I : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ} {c : I ↪ D}



namespace Tape
variable (R : Tape c n)

theorem sockets (q : ℕ) :
    R.src q = ∑ j : Socket c n q, R.src q j.val.1 • Pi.single j.val.1 (1:ℂ) := by
  funext p
  by_cases hp : p.val.2.val = 0
  · rw [R.zero q p hp,Finset.sum_apply]
    symm
    refine sum_eq_zero fun j _ => ?_
    have h : p ≠ j.val.1 := by intro ht; rw [ht,j.property] at hp; omega
    simp [h]
  have hj : p.val.2.val-1 < n+1 := by omega
  let a : Socket c n q := ⟨(p,⟨_,hj⟩),show p.val.2.val = (p.val.2.val-1)+1 by omega⟩
  rw [Finset.sum_apply,sum_eq_single a]
  · simp [a]
  · intro b _ hb
    have h : p ≠ b.val.1 := by
      intro ht
      apply hb
      refine Subtype.ext (Prod.ext ht.symm (Fin.ext ?_))
      change b.val.2.val = p.val.2.val - 1
      rw [ht,b.property]
      omega
    simp [h]
  simp

variable {α : Type} (L : Op (Live c n q))
theorem primary :
    Node.constants (α := α) (L (R.src q)) =
      Node.gather (Node.constants (R.digits q)) (Device.primary L) := by
  rw [R.sockets q,map_sum]
  funext i
  simp [Node.constants,Node.gather,Fintype.sum_prod_type,Device.primary,digits,socket,
    Finset.sum_apply,smul_eq_mul]

theorem secondary :
    Node.constants (α := α) (bar (L (R.src q))) =
      Node.gather (Node.constants (R.digits q)) (Device.secondary L) := by
  rw [R.sockets q,map_sum]
  funext i
  simp [Node.constants,Node.gather,Fintype.sum_prod_type,Device.secondary,digits,socket,
    Finset.sum_apply,smul_eq_mul,bar]

def total (q : ℕ) :=
  (∑ j, ‖R.digits q j‖) + ∑ k, ‖R.next q k‖

theorem estimate {J H : Type} [Fintype J] [Fintype H] {ε : ℝ} {a A : J → ℂ} {b B : H → ℂ}
    (ha : ∀ j, ‖a j - A j‖ < ε) (hb : ∀ i, ‖b i - B i‖ < ε)
    (x : J → ℂ) (y : H → ℂ) :
    ‖((∑ j, a j * x j) + ∑ i, b i * y i) - ((∑ j, A j * x j) + ∑ i, B i * y i)‖ ≤
      ε * ((∑ j, ‖x j‖) + ∑ i, ‖y i‖) := by
  rw [add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib,mul_add,mul_sum,mul_sum]
  refine (norm_add_le ..).trans (add_le_add ((norm_sum_le ..).trans ?_) ((norm_sum_le ..).trans ?_))
  · exact sum_le_sum fun j _ => by
      rw [← sub_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (ha j).le (norm_nonneg _)
  exact sum_le_sum fun i _ => by
    rw [← sub_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (hb i).le (norm_nonneg _)

end Tape
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.primary
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.secondary
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.estimate
