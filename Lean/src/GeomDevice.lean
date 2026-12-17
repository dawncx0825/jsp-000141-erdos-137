import GeomFeedback

/- A single algebraic recursion on all sheets of the grid. The
   coefficients do not depend on the zoom or on the assignment.
   The two correction inputs are the letter and its conjugate. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Finset Cascade MvPolynomial
open scoped Classical
variable {K X D I F : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}

abbrev Socket (c : I ↪ D) (n q : ℕ) :=
  {t : Live c n q × Fin (n+1) // t.1.val.2.val = t.2.val+1}
abbrev Ink (c : I ↪ D) (n : ℕ) (F : Type) [Field F] := MvPolynomial (Option (Axes c n)) F

structure Device (K : Type) [Field K] (c : I ↪ D) (n : ℕ) where
  conj : K →+* K
  wire : ∀ q, Live c n q → Live c n q → Ink c n K
  side : ∀ q, Live c n q → Socket c n q × Bool → Ink c n K

namespace Device
variable {c : I ↪ D} (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
  (e : K →+* F) {l : ℝ} (x : (P.grid g n).Assign l)

def letterAt (p : Selected c n) (j : Fin (n+1)) : F :=
  e (((P.grid g n).win p.val).x (x.1 ((P.grid g n).page p.val j))) +
    Seed.value F (x.2 ⟨p.val,j.castSucc,(P.grid g n).core p.val⟩)

def base (p : Live c n q) : F :=
  Fin.cases 0 (letterAt P g e x p.val.1) p.val.2

def twist (r : Bool) := if r then B.conj else RingHom.id K

def localValue (t : Socket c n q × Bool) : F :=
  let p := t.1.val.1
  let j := t.1.val.2
  e (B.twist t.2 (((P.grid g n).win p.val.1.val).x (x.1 ((P.grid g n).page p.val.1.val j)))) +
    signSeed F t.2 (x.2 (tapAt c P g p j))

def lastValue (p : Selected c n) : F :=
  Seed.value F (x.2 ⟨p.val,Fin.last _,(P.grid g n).core p.val⟩)

def emit (p : Live c n q) : Ink c n F :=
  C (base P g e x p) +
    ∑ t, MvPolynomial.map e (B.side q p t) * C (B.localValue P g e x t)

/-- The induction parameter counts the remaining simultaneous
    layers. The tail is already final even for a shorter column. -/
def walk : ℕ → Selected c n → ℕ → Ink c n F
  | 0, p, _ => C (lastValue P g x p)
  | r+1, p, j =>
    if hj : j < n+2 then
      let q := beginAt c p + j
      let t : Live c n q := ⟨(p,⟨j,hj⟩),rfl⟩
      B.emit P g e x t + ∑ k, MvPolynomial.map e (B.wire q t k) *
        walk r k.val.1 (k.val.2.val+1)
    else C (lastValue P g x p)

def node (p : Selected c n) (j : ℕ) : Ink c n F :=
  B.walk P g e x (last D n + 2 - (beginAt c p + j)) p j

@[simp] theorem node_tail (p : Selected c n) :
    B.node P g e x p (n+2) = C (lastValue P g x p) := by
  unfold node
  cases last D n + 2 - (beginAt c p + (n+2)) <;> simp [walk]

set_option maxHeartbeats 650000 in
theorem advance (p : Live c n q) :
    B.node P g e x p.val.1 p.val.2.val = B.emit P g e x p +
      ∑ k, MvPolynomial.map e (B.wire q p k) * B.node P g e x k.val.1 (k.val.2.val+1) := by
  rcases p with ⟨⟨p,j⟩,hp⟩
  change beginAt c p + j.val = q at hp
  subst q
  have h := final_time c p
  have he : last D n + 2 - (beginAt c p + j.val) =
      (last D n + 2 - (beginAt c p + j.val + 1)) + 1 := by omega
  simp only [node]
  rw [he,walk,dite_eq_left j.isLt]
  let t : Live c n (beginAt c p+j.val) := ⟨(p,j),rfl⟩
  apply congrArg (B.emit P g e x t + ·)
  refine sum_congr rfl fun k _ => ?_
  apply congrArg (MvPolynomial.map e (B.wire _ t k) * ·)
  rw [← Nat.add_assoc (beginAt c k.val.1),k.property]

end Device
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Device.advance
