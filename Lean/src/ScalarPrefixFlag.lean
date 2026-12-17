import ScalarGS

/- Two consecutive prefixes give the individual logarithmic
Gram-Schmidt length. A finite set of weighted marked rows supplies
the entire degree-zero flag functional. -/
namespace Erdos137.Scalar.Frame
open Erdos137.Relative Finset Matrix NumberField Real
open scoped Classical
noncomputable section

variable {M V T : Type} [Fintype M] [DecidableEq M] [Fintype T]

def bundle (p : T → V) (c : T → ℝ) (d : T → ℕ) (R : ∀ i, Matrix (Fin (d i)) M ℂ) :
    PrefixSum V M where
  count := Fintype.card T
  point i := p ((Fintype.equivFin T).symm i)
  coeff i := c ((Fintype.equivFin T).symm i)
  len i := d ((Fintype.equivFin T).symm i)
  row i := R ((Fintype.equivFin T).symm i)

variable (p : T → V) (c : T → ℝ) (d : T → ℕ) (R : ∀ i, Matrix (Fin (d i)) M ℂ)

omit [Fintype M] [DecidableEq M] in
theorem bundle_degree : (bundle p c d R).degree = ∑ i, c i * d i :=
  Equiv.sum_comp (Fintype.equivFin T).symm (fun i => c i * (d i:ℝ))

theorem bundle_eval (Q : V → Matrix M M ℂ) :
    (bundle p c d R).eval Q = ∑ i, c i * prefixLog (R i) (Q (p i)) :=
  Equiv.sum_comp (Fintype.equivFin T).symm (fun i => c i * prefixLog (R i) (Q (p i)))

theorem bundle_good (Q : V → Matrix M M ℂ)
    (h : ∀ i, (R i*(Q (p i))⁻¹*(R i)ᴴ).det ≠ 0) :
    (bundle p c d R).Good Q := fun i => h _

variable {n : ℕ}
def depth (i : Fin (n+1)) (b : Bool) := if b then (n-i.val)+1 else n-i.val

theorem depth_le (i : Fin (n+1)) (b : Bool) : depth i b ≤ n+1 := by
  unfold depth; split <;> omega

theorem step (i : Fin (n+1)) (L : ℝ) :
    gsPrefix (depth_le i true) L - gsPrefix (depth_le i false) L = gs n L i.val := by
  have h {k : ℕ} (hk : k ≤ n+1) : gsPrefix hk L =
      ∑ j ∈ range k, gs n L (n-j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [h,h]
  simp only [depth,ite_true,Bool.false_eq_true,ite_false,sum_range_succ]
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]
  ring

variable (n) (J : Type) [Fintype J] [DecidableEq J]
  {E : Type} [Field E] [NumberField E]
  (v : T → InfinitePlace E) (W : T → ℝ) (P : T → Matrix (Fin 2) (Fin 2) ℂ)

def flags : PrefixSum (InfinitePlace E) (Coordinates n J) :=
  bundle (T:=T × Fin (n+1) × Bool) (fun x => v x.1)
    (fun x => (if x.2.2 then W x.1 else -W x.1) * centered n x.2.1.val)
    (fun x => depth x.2.1 x.2.2)
    (fun x => mark J (depth_le x.2.1 x.2.2) (P x.1))

omit [NumberField E] [Fintype J] [DecidableEq J] in
theorem flags_degree : (flags n J v W P).degree = 0 := by
  rw [flags,bundle_degree,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  rw [Fintype.sum_prod_type]
  have he (i : Fin (n+1)) : (∑ b : Bool, (if b then W j else -W j) * centered n i.val *
      depth i b) = W j * centered n i.val := by
    rw [Fintype.sum_bool]
    simp only [depth,ite_true,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [he]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (centered n),centered_sum,mul_zero]

end
end Erdos137.Scalar.Frame
