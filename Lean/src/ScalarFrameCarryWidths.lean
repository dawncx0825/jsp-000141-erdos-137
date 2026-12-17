import ScalarFrameCarryEnd
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}
namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)

def width (n H p d : ℕ) (j : Fin n) : ℕ := H * (if j.val < d then p else 1)
def layers (n : ℕ) (a : I → ℕ) (S : Finset I) (d : ℕ) (i : I) : ℕ :=
  n * a i + if i ∈ S then d else 0

variable {H p d : ℕ} {a : I → ℕ} {S : Finset I}
theorem widths (hd : d ≤ n)
    (ha : ∏ i, (c.v i).asIdeal ^ a i = Ideal.span {(H:𝓞 K)})
    (hS : ∏ i ∈ S, (c.v i).asIdeal = Ideal.span {(p:𝓞 K)}) :
    c.Moduli (layers n a S d) (width n H p d) := by
  refine c.moduli_count a (fun i => if i ∈ S then d else 0) _
    (fun i => by split <;> omega) ?_
  intro j
  simp only [Local.count,pow_add,Finset.prod_mul_distrib,ha,width]
  by_cases hj : j.val < d
  · rw [if_pos hj,Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton,← hS]
    congr 1
    rw [show S = univ.filter (fun i => i ∈ S) by simp] -- simplify if membership
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi,hj]
  · have h (i : I) : ¬ j.val < (if i ∈ S then d else 0) := by split <;> omega
    simp only [h,hj,ite_false,pow_zero,Finset.prod_const_one,mul_one]

end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
