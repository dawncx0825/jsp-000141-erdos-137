import GeomSweepFeed
import GeomSweepLimit
import UpStrictLimit

noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite MvPolynomial
open scoped Classical ComplexConjugate
variable {K F X D I : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ} {c : I ↪ D}

structure Tape (c : I ↪ D) (n : ℕ) where
  src : ∀ q, Vec (Live c n q)
  zero : ∀ q (i : Live c n q), i.val.2.val = 0 → src q i = 0
  slot : Selected c n → ℕ → ℂ
  extra : ℕ → Selected c n → ℂ

namespace Tape
variable (R : Tape c n)

def socket (x : Vec (Live c n q)) (t : Socket c n q × Bool) :=
  if t.2 then conj (x t.1.val.1) else x t.1.val.1

def digits (q : ℕ) := socket (R.src q)

def next (q : ℕ) : Vec (Live c n q) := fun k => R.slot k.val.1 (k.val.2.val+1)

def output (i : Selected c n) := R.slot i 0 + ∑ q ∈ range (beginAt c i), R.extra q i

variable (B : Device K c n) (Y : Echo K c n) (σ : K →+* ℂ) (z : Option (Axes c n) → ℂ)

structure Follows : Prop where
  step : ∀ q (p : Live c n q), R.slot p.val.1 p.val.2.val =
    R.src q p + (∑ j, eval₂Hom σ z (B.side q p j) * R.digits q j) +
      ∑ k, eval₂Hom σ z (B.wire q p k) * R.next q k
  echo : ∀ q i, R.extra q i = (∑ j, eval₂Hom σ z (Y.add q i j) * R.digits q j) +
    ∑ k, eval₂Hom σ z (Y.send q i k) * R.next q k

variable (P : Mux K A Unit D 1) (g : Factor) (e : K →+* F)
    (τ : F →+* ℂ) {b : ℝ} (x : (P.grid g n).Assign b)

def raw : Tape c n where
  src _ := Device.raw P g e τ x
  zero _ := Device.base_zero P g e τ x
  slot := B.observed P g e τ x z
  extra q i := eval₂Hom τ z (Y.changeAt B P g e x q i)

theorem raw_follows (he : τ.comp e = σ) (hf : ∀ a, σ (B.conj a) = conj (σ a)) :
    (raw B Y z P g e τ x).Follows B Y σ z := by
  have h (q) : (raw B Y z P g e τ x).digits q = Device.digit P g σ τ x := by
    funext t
    simp only [digits,raw,socket,Device.raw,Device.digit,Device.base_at P g e σ τ x he t.1]
  constructor
  · intro q p
    rw [h]
    exact B.move P g e σ τ x z he hf p
  intro q i
  rw [h]
  simp only [raw,Echo.changeAt,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_map_hom,he,
    B.conjugate P g e σ τ x he hf,Device.observed,next]

theorem raw_output (i : Selected c n) :
    (raw B Y z P g e τ x).output i = eval₂Hom τ z (Y.final B P g e x i) := by
  simp only [output,raw,Echo.final,Device.observed,map_add,map_sum]

end Tape
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.raw_follows
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.raw_output
