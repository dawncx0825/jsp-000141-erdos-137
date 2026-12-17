import ShiftFinance
import ScalarFamilyCost

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Sink Finset Filter
noncomputable section
variable {X M Z : ℕ} {J L I : Type} {R : Rule X M L} {Y : ℝ}

def reset (A : Lines J R Y Z) (t : ℝ) : Lines J R t Z where
  T i := (A.T i).extend (R.extend t) (R.monotone t) (R.zero t)
  D i := (A.D i).extend (R.extend t) (R.monotone t) (R.zero t)
  source _ := rfl
  sink _ := rfl
  ht := A.ht
  hd := A.hd

variable [Fintype J]
abbrev Account (J : Type) [Fintype J] (X : ℕ) := Book err (Bool × Cell X) (J × Cell X)

def net (P : Account J X) (A : Lines J R Y Z) (m w k l : ℕ) (t : ℝ) :=
  P.actual ((reset A t).T l) ((reset A t).D l) m w k t

theorem net_balance (P : Account J X) (A : Lines J R Y Z) (m w k l : ℕ) :
    Balanced (fun t => net P A m w k l t - P.coreBill (A.T l) (A.D l) w k) := by
  have he : net P A m w k l = P.actual (A.T l) (A.D l) m w k := by
    funext t
    rw [net,P.actual_bill,P.actual_bill]
    rfl
  rw [he]
  exact actual_balance P _ _ _ _ _

variable [Fintype I] {G K : Type} [Field K] (F : Family G K I X) (rules : I → Rule X M L)
  (P : ∀ i, Account (F.J i) X) (A : ∀ i, Lines (F.J i) (rules i) Y Z)

def spanLines (r n j : ℕ) := (1+r*(2*j))*(n+1)

def lineTotal (r n m w k : ℕ) (t : ℝ) :=
  ∑ i, ∑ l ∈ range (spanLines r n (Fintype.card (F.J i))), net (P i) (A i) m w k l t

def coreTotal (r n w k : ℕ) :=
  ∑ i, ∑ l ∈ range (spanLines r n (Fintype.card (F.J i))),
    (P i).coreBill ((A i).T l) ((A i).D l) w k

theorem schedule (r n m w k : ℕ) :
    Balanced (fun t => lineTotal F rules P A r n m w k t - coreTotal F rules P A r n w k) := by
  unfold lineTotal coreTotal
  simp only [← sum_sub_distrib]
  exact Balanced.sum univ _ (fun i _ => Balanced.sum _ _ (fun l _ =>
    net_balance (P i) (A i) m w k l))

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.net_balance
#print axioms Erdos137.Shift.Band.schedule
