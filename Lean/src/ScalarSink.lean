import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- §9.5. The sink in one cluster, with an arbitrary monotone extension
to exterior slots. A capped arithmetic progression replaces rounded
linear interpolation. This gives the same mesh bound and allows each
slot to finish early. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section

def line (a b w i : ℕ) := max b (a-i*w)

theorem line_start (a b w : ℕ) (h : b ≤ a) : line a b w 0 = a := by
  simp [line,h]

theorem line_end (a b w K : ℕ) (h : a ≤ K*w) : line a b w K = b := by
  simp [line,Nat.sub_eq_zero_of_le h]

theorem line_step (a b w i : ℕ) (h : b ≤ a) :
    b ≤ line a b w (i+1) ∧ line a b w (i+1) ≤ line a b w i ∧
    line a b w i ≤ a ∧ line a b w i - line a b w (i+1) ≤ w := by
  unfold line
  rw [Nat.succ_mul]
  omega

/-- Only active labels can change in this phase. Low labels stay at b. -/
def moving (a b : ℕ) (high : Bool) (w i : ℕ) := if high then line a b w i else b

def residue (a b : ℕ) (high : Bool) (w i : ℕ) :=
  moving a b high w i - moving a b high w (i+1)

theorem compare (a b : ℕ) (high : Bool) (w i : ℕ) (h : b ≤ a) :
    let x := moving a b high w i
    let y := line a b w (i+1)
    min x y = moving a b high w (i+1) ∧
    max x y = y + residue a b high w i ∧
    x-y = residue a b high w i ∧ residue a b high w i ≤ w := by
  have hf := line_step a b w i h
  cases high
  · simp [moving,residue,min_eq_left hf.1,max_eq_right hf.1,Nat.sub_eq_zero_of_le hf.1]
  · simp only [moving,residue,ite_true,min_eq_right hf.2.1,max_eq_left hf.2.1]
    exact ⟨True.intro,(Nat.add_sub_of_le hf.2.1).symm,True.intro,hf.2.2.2⟩

theorem total (a b : ℕ) (high : Bool) (w K : ℕ) (h : b ≤ a) :
    (∑ i ∈ range K, residue a b high w i) + moving a b high w K =
      if high then a else b := by
  induction K with
  | zero => simp [moving,line_start _ _ _ h]
  | succ i ih =>
    have hd := (line_step a b w i h).2.1
    rw [sum_range_succ]
    have he : moving a b high w (i+1) ≤ moving a b high w i := by
      cases high <;> simp [moving,hd]
    rw [add_assoc,show residue a b high w i + moving a b high w (i+1) =
      moving a b high w i from Nat.sub_add_cancel he,ih]

theorem total_bound (a b : ℕ) (high : Bool) (w K : ℕ) (h : b ≤ a) :
    (∑ i ∈ range K, residue a b high w i) ≤ a-b := by
  have ht := total a b high w K h
  have hm : b ≤ moving a b high w K := by
    unfold moving line
    split <;> omega
  split at ht <;> omega

theorem same_sign (a b c d : ℕ) (high high' : Bool) (w i : ℕ)
    (h : b ≤ a) (h' : d ≤ c) (hc : b < a → d < c → high = high') :
    let x := moving a b high w i
    let y := line a b w (i+1)
    let z := moving c d high' w i
    let t := line c d w (i+1)
    (x ≤ y ∧ z ≤ t) ∨ (y ≤ x ∧ t ≤ z) := by
  have hs := line_step a b w i h
  have hs' := line_step c d w i h'
  by_cases he : b < a ∧ d < c
  · have hh := hc he.1 he.2
    subst high'
    cases high
    · exact .inl ⟨hs.1,hs'.1⟩
    · exact .inr ⟨hs.2.1,hs'.2.1⟩
  · have hv : b = a ∨ d = c := by omega
    rcases hv with rfl|rfl
    · have hm : moving b b high w i = line b b w (i+1) := by simp [moving,line]
      rcases le_total (moving c d high' w i) (line c d w (i+1)) with hl|hl
      · exact .inl ⟨hm.le,hl⟩
      · exact .inr ⟨hm.ge,hl⟩
    · have hm : moving d d high' w i = line d d w (i+1) := by simp [moving,line]
      rcases le_total (moving a b high w i) (line a b w (i+1)) with hl|hl
      · exact .inl ⟨hl,hm.le⟩
      · exact .inr ⟨hl,hm.ge⟩

/- Core labels classed by the same interval on the same side.
The continuing exterior stays equal to D(base). -/
variable {S J X : Type}

structure Phase (S J X : Type) where
  tag : S → J
  high : S → Bool
  a : J → ℕ
  b : J → ℕ
  base : J → ℕ
  D : (J → ℕ) → X → ℕ
  mono : Monotone D
  le : b ≤ a
  stop : base ≤ b

namespace Phase
variable (P : Phase S J X)

def packet (w i : ℕ) (j : J) := line (P.a j) (P.b j) w (i+1)
def current (w i : ℕ) : S ⊕ X → ℕ :=
  Sum.elim (fun s => moving (P.a (P.tag s)) (P.b (P.tag s)) (P.high s) w i) (P.D P.base)
def fresh (w i : ℕ) : S ⊕ X → ℕ := Sum.elim (P.packet w i ∘ P.tag) (P.D (P.packet w i))
def excess (w i : ℕ) (s : S) :=
  residue (P.a (P.tag s)) (P.b (P.tag s)) (P.high s) w i

theorem outside (w i : ℕ) (x : X) : P.current w i (.inr x) ≤ P.fresh w i (.inr x) :=
  P.mono (show P.base ≤ P.packet w i from fun j =>
    (P.stop j).trans (line_step _ _ _ _ (P.le j)).1) x

theorem exchange (w i : ℕ) (z : S ⊕ X) :
    min (P.current w i z) (P.fresh w i z) = P.current w (i+1) z ∧
    max (P.current w i z) (P.fresh w i z) = P.fresh w i z + Sum.elim (P.excess w i) 0 z := by
  cases z with
  | inl s =>
    have h := compare _ _ (P.high s) w i (P.le (P.tag s))
    exact ⟨h.1,h.2.1⟩
  | inr x =>
    have h := P.outside w i x
    rw [min_eq_left h,max_eq_right h]
    exact ⟨rfl,rfl⟩

theorem finish (w K : ℕ) (h : ∀ j, P.a j ≤ K*w) :
    P.current w K = Sum.elim (P.b ∘ P.tag) (P.D P.base) := by
  funext z
  cases z with
  | inl s => simp [current,moving,line_end _ _ _ _ (h _)]
  | inr x => rfl

end Phase
end
end Erdos137.Scalar.Sink
