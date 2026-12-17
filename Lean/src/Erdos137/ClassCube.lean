import Erdos137.ClassPlan
import Erdos137.ClassWitness
import Erdos137.ClassRange

namespace Erdos137.Cube

/-- The conclusion for a single prime in a split row. -/
def Done (A R mask p : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ R → mask.testBit (x%6) = true →
    p^3 ∣ A*x^2+1 → RowResult (A*x^2)

/-- Progression indices are half-open. Both roots may use the same upper
endpoint R/p^3+1, since the checker skips values beyond R. -/
def Piece (A R mask p r lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi →
    let x := r+p^3*i
    x ≤ R → mask.testBit (x%6) = true → RowResult (A*x^2)

def step (A R mask p r i z : ℕ) : ℕ :=
  let x := r+p^3*i
  if x ≤ R then
    if mask.testBit (x%6) then coreStep (A*x^2) z else z
  else z

def run (A R mask p r lo hi z : ℕ) : ℕ :=
  if R < r then z else walk (step A R mask p r) lo (hi-lo) z

theorem stepZero (A R mask p r i : ℕ) : step A R mask p r i 0 = 0 := by
  simp only [step, coreStepZero, ite_self]

theorem runZero (A R mask p r lo hi : ℕ) : run A R mask p r lo hi 0 = 0 := by
  unfold run
  split
  · rfl
  · by_contra h
    exact (walkSound _ (stepZero A R mask p r) lo (hi-lo) 0 h).1 rfl

theorem piece {A R mask p r lo hi z : ℕ} (h : run A R mask p r lo hi z ≠ 0) :
    Piece A R mask p r lo hi := by
  intro i hl hu x hx hm
  have hr : r ≤ R := (Nat.le_add_right _ _).trans hx
  rw [run, ite_eq_right (Nat.not_lt.mpr hr)] at h
  obtain ⟨w,hw⟩ := (walkSound _ (stepZero A R mask p r) lo (hi-lo) z h).2 i hl (by omega)
  change r+p^3*i ≤ R at hx
  change mask.testBit ((r+p^3*i)%6) = true at hm
  simp only [step,hx,hm,ite_true] at hw
  exact coreStepSound _ _ hw

theorem join {A R mask p r lo mid hi : ℕ}
    (left : Piece A R mask p r lo mid) (right : Piece A R mask p r mid hi) :
    Piece A R mask p r lo hi := by
  intro i hl hu
  by_cases h : i < mid
  · exact left i hl h
  · exact right i (by omega) hu

/-- Number of progression indices to cover, including the possible last
index at x=R. -/
def stop (R p : ℕ) := R/p^3+1

private theorem covered {A R mask p r : ℕ} (h : Piece A R mask p r 0 (stop R p))
    (x : ℕ) (hu : x ≤ R) (hm : mask.testBit (x%6) = true) (he : x%(p^3) = r) :
    RowResult (A*x^2) := by
  have ht : x/(p^3) < stop R p := Nat.lt_succ_of_le (Nat.div_le_div_right hu)
  have hh := h (x/(p^3)) (Nat.zero_le _) ht
  have eq := Nat.mod_add_div x (p^3)
  rw [he] at eq
  dsimp only at hh
  rw [eq] at hh
  exact hh hu hm

def rootOK (A p r : ℕ) : Bool :=
  decide (0 < r ∧ r < p^3) && (A*r^2+1)%(p^3) == 0

theorem finish {A R mask p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : rootOK A p r = true)
    (pos : Piece A R mask p r 0 (stop R p))
    (neg : Piece A R mask p (p^3-r) 0 (stop R p)) : Done A R mask p := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  intro x _ hu hm hd
  rcases classResidues A x r p hp h5 hd (Nat.dvd_of_mod_eq_zero hr.2) hr.1.2 with he|he
  · exact covered pos x hu hm he
  · exact covered neg x hu hm he

/-- A zero root encodes an exclusion. Otherwise consume the positive-root
stream first, then the negative-root stream, both in increasing index order. -/
def check (A R mask p r z : ℕ) : ℕ :=
  if r = 0 then
    if classRangeCheck A 1 R p (fun _ => false) 0 then z else 0
  else if rootOK A p r then
    let t := stop R p
    run A R mask p (p^3-r) 0 t (run A R mask p r 0 t z)
  else 0

theorem checkZero (A R mask p r : ℕ) : check A R mask p r 0 = 0 := by
  unfold check
  split_ifs <;> simp only [runZero]

theorem sound {A R mask p r z : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (h : check A R mask p r z ≠ 0) : Done A R mask p := by
  unfold check at h
  split at h
  · split at h
    · rename_i ht
      intro x hl hu _ hd
      have hh := classRangeSound A 1 R p (fun _ => false) 0 ht hp h5 x hl hu hd
      contradiction
    · contradiction
  · split at h
    · rename_i hr
      have hpos : run A R mask p r 0 (stop R p) z ≠ 0 := by
        intro hz
        dsimp only at h
        rw [hz,runZero] at h
        contradiction
      exact finish hp h5 hr (piece hpos) (piece h)
    · contradiction

end Erdos137.Cube
