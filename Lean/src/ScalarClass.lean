import ScalarAsymptotic
import ScalarSchedule

/- Scalar requests for the auxiliary coordinates of §9.6. A cell
records a frequency interval and its side. Membership in the class
may vary within a cell. Coherence is only imposed on interacting
slots when both cells are active for that class. -/
namespace Erdos137.Scalar.Sink
open Module Submodule
noncomputable section
variable {S C J X : Type}

structure Chart (S C J X : Type) where
  cell : S → C
  tag : S → J
  active : J → C → Bool
  hit : ∀ s, active (tag s) (cell s) = true
  touch : S → S → Prop
  coherent : ∀ j s z, touch s z → active j (cell s) → active j (cell z) →
    (tag s = j ↔ tag z = j)
  D : (C → ℕ) → X → ℕ
  mono : Monotone D
  zero : D 0 = 0

/-- A separate class per automorphism, with the two sides in opposite
positions. All slots of one automorphism may use the same flag. -/
def byAut {I : Type} [DecidableEq J] (side : J → Bool)
    (D : (Bool × I → ℕ) → X → ℕ) (hm : Monotone D) (hz : D 0 = 0) :
    Chart (J × I) (Bool × I) J X where
  cell s := (side s.1,s.2)
  tag := Prod.fst
  active j c := decide (side j = c.1)
  hit _ := by simp
  touch s z := s.1 = z.1 ∨ side s.1 ≠ side z.1
  coherent j s z h hs hz := by
    simp only [decide_eq_true_eq] at hs hz
    rcases h with h|h
    · rw [h]
    · exact (h (hs.symm.trans hz)).elim
  D := D
  mono := hm
  zero := hz

namespace Chart
variable [DecidableEq J] (P : Chart S C J X)

/-- up=true uses high labels on the class and the low floor elsewhere.
up=false uses low labels on the class and the high ceiling elsewhere. -/
def make (up : Bool) (j : J) (F Q : C → ℕ) (Z : ℕ)
    (hl : ∀ c, if up then F c ≤ Q c else Q c ≤ F c)
    (hf : ∀ c, F c ≤ Z) (hq : ∀ c, Q c ≤ Z) : Request S C X where
  tag := P.cell
  high s := if up then decide (P.tag s = j) else !decide (P.tag s = j)
  H c := if up && P.active j c then Q c else F c
  L c := if !up && P.active j c then Q c else F c
  Z := Z
  D := P.D
  mono := P.mono
  zero := P.zero
  le c := by
    have h := hl c
    cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and] at h ⊢ <;>
      split <;> first | exact h | exact le_rfl
  cap c := by split <;> first | exact hf c | exact hq c

theorem make_order (up : Bool) (j : J) (F Q : C → ℕ) (Z : ℕ) (hl hf hq)
    (s : S) : (P.make up j F Q Z hl hf hq).sink.inlet (.inl s) =
      if P.tag s = j then Q (P.cell s) else F (P.cell s) := by
  cases up <;> by_cases h : P.tag s = j
  · subst j; simp [Flow.inlet,Request.sink,make,P.hit]
  · simp [Flow.inlet,Request.sink,make,h]
  · subst j; simp [Flow.inlet,Request.sink,make,P.hit]
  · simp [Flow.inlet,Request.sink,make,h]

theorem make_match (up : Bool) (j : J) (F Q : C → ℕ) (Z : ℕ) (hl hf hq)
    (s z : S) (h : P.touch s z) :
    (P.make up j F Q Z hl hf hq).sink.Match s z := by
  let R := P.make up j F Q Z hl hf hq
  have he (x : S) : R.L (P.cell x) < R.H (P.cell x) → P.active j (P.cell x) := by
    cases h : P.active j (P.cell x) <;> simp [R,make,h]
  intro hs hz
  have hh := P.coherent j s z h (he s hs) (he z hz)
  simp only [Request.sink,make,hh]

end Chart
end
end Erdos137.Scalar.Sink
