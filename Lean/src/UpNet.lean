import UpTally
import UpCorner

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Relative Erdos137.Scalar.Core Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {X : ℕ} {a b c d : ℝ}

def netBlock (a b c d : ℝ) (K : ℝ → ℝ → ℝ) (V W P Q : I → JumpTest) :=
  (∑ i, block a b c d K (V i) (W i)) - ∑ i, block a b c d K (P i) (Q i)

def netProd (V W P Q : I → JumpTest) (x u : ℝ) := product V W x u - product P Q x u

theorem net_zero (hab : a ≤ b) (hcd : c ≤ d)
    (V W P Q : I → JumpTest)
    (he : ∀ x u, a ≤ x → x < b → c ≤ u → u < d → netProd V W P Q x u = 0)
    (K : ℝ → ℝ → ℝ) : netBlock a b c d K V W P Q = 0 :=
  sub_eq_zero.mpr (block_congr hab hcd V W P Q (fun x u h1 h2 h3 h4 =>
    sub_eq_zero.mp (he x u h1 h2 h3 h4)) K)

def pickCell (s i : Cell X) : ℝ := if s = i then 1 else 0

theorem net_core (hx : 1 ≤ (X:ℝ)) (V W P Q : I → JumpTest)
    (B : Cell X → Cell X → ℝ)
    (he : ∀ x u : ℝ, ∀ (h1 : 1 ≤ x) (h2 : x < X) (h3 : 1 ≤ u) (h4 : u < X),
       netProd V W P Q x u = B (currentCell h1 h2) (currentCell h3 h4))
    (K : ℝ → ℝ → ℝ) :
    netBlock 1 X 1 X K V W P Q = ∑ s, ∑ z, B s z * rect K s z := by
  let v (s : Cell X) := fixed (pickCell s)
  let w (s : Cell X) := fixed (B s)
  have h (x u : ℝ) (h1 : 1 ≤ x) (h2 : x < X) (h3 : 1 ≤ u) (h4 : u < X) :
      product V W x u = product (Sum.elim P v) (Sum.elim Q w) x u := by
    refine (eq_add_of_sub_eq (he x u h1 h2 h3 h4)).trans ?_
    simp only [product,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,v,w,
      fixed_inside _ h1 h2 _ (inside_current h1 h2),fixed_inside _ h3 h4 _ (inside_current h3 h4)]
    simp [pickCell,add_comm]
  rw [netBlock,block_congr hx hx V W _ _ h,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,add_sub_cancel_left]
  refine sum_congr rfl fun s _ => ?_
  rw [show block 1 X 1 X K (v s) (w s) = _ from core_block K (pickCell s) (B s),
    sum_eq_single s]
  · simp [pickCell]
  · exact fun i _ hi => by simp [pickCell,Ne.symm hi]
  simp

end
end Erdos137.Up
#print axioms Erdos137.Up.net_core
