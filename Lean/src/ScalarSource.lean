import ScalarSink

/- Sources on one cluster. The two surplus lines go to sinks with stop
profiles H and L, respectively. The nonzero indicator in the second
source is never applied on a cell with H=L. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {S J X : Type}

structure Flow (S J X : Type) extends Phase S J X where

namespace Flow
variable (P : Flow S J X)

def lower : Phase S J X where
  tag := P.tag
  high _ := true
  a := P.b
  b := P.base
  base := P.base
  D := P.D
  mono := P.mono
  le := P.stop
  stop := le_rfl

def inlet := Sum.elim
  (fun s => if P.high s then P.a (P.tag s) else P.b (P.tag s)) (P.D P.base)
def outlet := Sum.elim (P.base ∘ P.tag) (P.D P.base)

theorem start (w : ℕ) : P.current w 0 = P.inlet := by
  funext z
  cases z with
  | inl s => simp [Phase.current,moving,line_start _ _ _ (P.le _),inlet]
  | inr x => rfl

theorem middle (w K : ℕ) (h : ∀ j, P.a j ≤ K*w) :
    P.current w K = P.lower.current w 0 := by
  rw [P.finish _ _ h]
  funext z
  cases z with
  | inl s => simp [Phase.current,moving,lower,line_start _ _ _ (P.stop _)]
  | inr x => rfl

theorem stop_at (w K : ℕ) (h : ∀ j, P.a j ≤ K*w) :
    P.lower.current w K = P.outlet :=
  P.lower.finish w K (fun j => (P.le j).trans (h j))

theorem total_drop (w K : ℕ) (s : S) :
    (∑ i ∈ range K, P.excess w i s) + (∑ i ∈ range K, P.lower.excess w i s) ≤
      P.a (P.tag s) - P.base (P.tag s) := by
  have h := Nat.add_le_add (total_bound _ _ (P.high s) w K (P.le (P.tag s)))
    (total_bound _ _ true w K (P.stop (P.tag s)))
  exact h.trans (le_of_eq (Nat.sub_add_sub_cancel (P.le (P.tag s)) (P.stop (P.tag s))))
end Flow

structure Request (S J X : Type) where
  tag : S → J
  high : S → Bool
  H : J → ℕ
  L : J → ℕ
  Z : ℕ
  D : (J → ℕ) → X → ℕ
  mono : Monotone D
  zero : D 0 = 0
  le : L ≤ H
  cap : ∀ j, H j ≤ Z

namespace Request
variable (R : Request S J X)

def sink : Flow S J X where
  tag := R.tag
  high := R.high
  a := R.H
  b := R.L
  base := 0
  D := R.D
  mono := R.mono
  le := R.le
  stop := fun _ => Nat.zero_le _

def first : Flow S J X where
  tag := R.tag
  high _ := true
  a _ := R.Z
  b _ := R.Z
  base := R.H
  D := R.D
  mono := R.mono
  le := le_rfl
  stop := R.cap

def second : Flow S J X where
  tag := R.tag
  high := R.high
  a j := if R.L j < R.H j then R.L j + R.Z else R.H j
  b := R.H
  base := R.L
  D := R.D
  mono := R.mono
  le j := by dsimp only; split; exact (R.cap j).trans (Nat.le_add_left ..); exact le_rfl
  stop := R.le

def mark (s : S) : ℕ :=
  if R.high s ∧ R.L (R.tag s) < R.H (R.tag s) then R.Z else 0

def coreZ : S ⊕ X → ℕ := Sum.elim (fun _ => R.Z) 0
def highPacket : S ⊕ X → ℕ := Sum.elim (R.H ∘ R.tag) (R.D R.H)
def carry : S ⊕ X → ℕ := Sum.elim (R.H ∘ R.tag) 0
def lowPacket : S ⊕ X → ℕ := Sum.elim
  (fun s => R.L (R.tag s) + R.mark s) (R.D R.L)

theorem first_step (x : S ⊕ X) :
    min (R.coreZ x) (R.highPacket x) = R.carry x ∧
    max (R.coreZ x) (R.highPacket x) = R.first.inlet x := by
  cases x with
  | inl s => exact ⟨min_eq_right (R.cap (R.tag s)),max_eq_left (R.cap (R.tag s))⟩
  | inr x => exact ⟨Nat.zero_min _,Nat.zero_max _⟩

private theorem second_calc (a b z : ℕ) (l : Bool) (h : b ≤ a) (hz : a ≤ z) :
    let q := b + if l ∧ b < a then z else 0
    min a q = (if l then a else b) ∧
    max a q = (if l then if b < a then b+z else a else a) := by
  cases l <;> by_cases he : b < a <;> simp [he] <;> omega

theorem second_step (x : S ⊕ X) :
    min (R.carry x) (R.lowPacket x) = R.sink.inlet x ∧
    max (R.carry x) (R.lowPacket x) = R.second.inlet x := by
  cases x with
  | inl s =>
    have h := R.le (R.tag s)
    have hc := R.cap (R.tag s)
    exact second_calc _ _ _ (R.high s) h hc
  | inr x =>
    simp [carry,lowPacket,Flow.inlet,sink,second,R.zero]

theorem terminal : R.sink.outlet = 0 ∧ R.first.outlet = R.highPacket ∧
    R.second.outlet = Sum.elim (R.L ∘ R.tag) (R.D R.L) := by
  refine ⟨?_,rfl,rfl⟩
  funext z
  cases z <;> simp [Flow.outlet,sink,R.zero]

theorem cap_second (j : J) : R.second.a j ≤ 2*R.Z := by
  have hl := R.le j
  have hh := R.cap j
  simp only [second]
  split <;> omega

end Request
end
end Erdos137.Scalar.Sink
