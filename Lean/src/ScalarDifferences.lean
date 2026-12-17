import GeomPairs
import GeomBands

/- Telescoping the archimedean form on reciprocal intervals by
taking endpoint differences. Zero-width cells are retained. -/
namespace Erdos137.Scalar.Core
open Erdos137.Relative Erdos137.Mixed Real Finset
noncomputable section
variable {X : ℕ}

def lower (j : ℕ) (b : Bool) := if b then cellCut j else 1/((j:ℝ)+1)
def upper (j : ℕ) (b : Bool) := if b then 1/(j:ℝ) else cellCut j

def lo (s : Cell X) := lower s.1.val s.2
def hi (s : Cell X) := upper s.1.val s.2

def weighted (f g : ℝ → ℝ) :=
  (f (3/10)-f (3/25))*g 1 + (f 1-f (3/10))*g 2

def mark (f : ℝ → ℝ) := weighted f id

def diff (Q : ℝ → ℝ → ℝ) (a b c d : ℝ) :=
  (Q b d-Q b c)-(Q a d-Q a c)

def rect (Q : ℝ → ℝ → ℝ) (i j : Cell X) := diff Q (lo i) (hi i) (lo j) (hi j)

theorem telescope (hx : 9 ≤ X) (f g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ i : Cell X, (f (hi i) - f (lo i))*g (cellA i)) = weighted f g := by
  unfold hi lo cellA
  rw [sum_cells (fun j b => (f (upper j b) - f (lower j b))*g (cellOrder j b))]
  rw [← sum_subset (Ico_subset_Ico_right hx)]
  · rw [show Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
    norm_num [weighted,lower,upper,cellOrder,cellCut,hg]
    ring
  · intro j _ hj
    have h : 9 ≤ j := by simp only [mem_Ico] at *; omega
    simp [cellOrder,show ¬j<3 by omega,show ¬j<8 by omega,show j≠3 by omega,show j≠8 by omega,hg]

theorem twice (hx : 9 ≤ X) (Q : ℝ → ℝ → ℝ) :
    (∑ i : Cell X, ∑ j : Cell X, rect Q i j * (cellA i*cellA j)) =
      mark (fun x => mark (Q x)) := by
  have he (i : Cell X) :
      ∑ j : Cell X, rect Q i j * (cellA i*cellA j) =
        (mark (Q (hi i)) - mark (Q (lo i)))*cellA i := by
    unfold mark
    rw [← telescope hx _ id rfl,← telescope hx (Q (lo i)) id rfl,← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold rect diff
    simp only [id]
    ring
  simp_rw [he]
  exact telescope hx (fun x => mark (Q x)) id rfl

theorem mark_expand (Q : ℝ → ℝ → ℝ) :
    mark (fun x => mark (Q x)) =
      diff Q (3/25) (3/10) (3/25) (3/10) +
      2*diff Q (3/25) (3/10) (3/10) 1 +
      2*diff Q (3/10) 1 (3/25) (3/10) +
      4*diff Q (3/10) 1 (3/10) 1 := by
  simp [mark,weighted,diff]
  ring

def near (x y : ℝ) := logTerm |x-y|
def opp (x y : ℝ) := logTerm (x+y)
def base (x : ℝ) := logTerm x - x*(eulerMascheroniConstant + log (2*π))

theorem near_self {a b : ℝ} (ha : a ≤ b) :
    diff near a b a b = -2*logTerm (b-a) := by
  unfold diff near
  rw [sub_self,sub_self,abs_zero,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr ha),
    show logTerm 0 = 0 by simp [logTerm]]
  ring

theorem near_symm (a b c d : ℝ) : diff near a b c d = diff near c d a b := by
  unfold diff near
  rw [abs_sub_comm b d,abs_sub_comm b c,abs_sub_comm a d,abs_sub_comm a c]
  ring

theorem near_gap {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    diff near a b c d = -bandGap a b c d := by
  rw [gap_eq hab hbc hcd]
  unfold diff near
  rw [abs_of_nonpos (sub_nonpos.mpr hbc),abs_of_nonpos (sub_nonpos.mpr (hbc.trans hcd)),
    abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc)),abs_of_nonpos (sub_nonpos.mpr (hab.trans (hbc.trans hcd)))]
  simp only [neg_sub]
  ring

theorem opp_eq {a b c d : ℝ} (hab : a ≤ b) (hac : 0 ≤ a+c) (hcd : c ≤ d) :
    diff opp a b c d = bandReflection a b c d := by
  rw [reflection_eq hab hac hcd]
  unfold diff opp
  ring

end
end Erdos137.Scalar.Core
