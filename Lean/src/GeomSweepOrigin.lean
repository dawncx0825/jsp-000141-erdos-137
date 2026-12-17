import GeomSweepTape

noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite MvPolynomial
open scoped Classical ComplexConjugate
variable {K F X D I : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ} {c : I ↪ D}


namespace Device

variable (B : Device K c n) (μ : ∀ q, Live c n q → K)

def originEmit (p : Live c n q) : Ink c n K :=
  C (μ q p) + ∑ t, B.side q p t * C (B.twist t.2 (μ q t.1.val.1))

def originWalk : ℕ → Selected c n → ℕ → Ink c n K
  | 0, _, _ => 0
  | r+1, p, j =>
    if hj : j < n+2 then
      let q := beginAt c p + j
      let t : Live c n q := ⟨(p,⟨j,hj⟩),rfl⟩
      B.originEmit μ t + ∑ k, B.wire q t k * originWalk r k.val.1 (k.val.2.val+1)
    else 0

def originNode (p : Selected c n) (j : ℕ) : Ink c n K :=
  B.originWalk μ (last D n + 2 - (beginAt c p + j)) p j

@[simp] theorem origin_tail (p : Selected c n) : B.originNode μ p (n+2) = 0 := by
  unfold originNode
  cases last D n + 2 - (beginAt c p + (n+2)) <;> simp [originWalk]

theorem origin_move (p : Live c n q) :
    B.originNode μ p.val.1 p.val.2.val = B.originEmit μ p +
      ∑ k, B.wire q p k * B.originNode μ k.val.1 (k.val.2.val+1) := by
  rcases p with ⟨⟨p,j⟩,hp⟩
  change beginAt c p + j.val = q at hp
  subst q
  have h := final_time c p
  have he : last D n + 2 - (beginAt c p + j.val) =
      (last D n + 2 - (beginAt c p + j.val + 1)) + 1 := by omega
  simp only [originNode]
  rw [he,originWalk,dite_eq_left j.isLt]
  let t : Live c n (beginAt c p+j.val) := ⟨(p,j),rfl⟩
  apply congrArg (B.originEmit μ t + ·)
  refine sum_congr rfl fun k _ => ?_
  apply congrArg (B.wire _ t k * ·)
  rw [← Nat.add_assoc (beginAt c k.val.1),k.property]

end Device
variable (B : Device K c n) (Y : Echo K c n)
    (σ : K →+* ℂ) (z : Option (Axes c n) → ℂ)
    (μ : ∀ q, Live c n q → K)
    (hμ : ∀ q (i : Live c n q), i.val.2.val = 0 → μ q i = 0)

def Echo.originAt (q : ℕ) (i : Selected c n) : Ink c n K :=
  (∑ t, Y.add q i t * C (B.twist t.2 (μ q t.1.val.1))) +
    ∑ k, Y.send q i k * B.originNode μ k.val.1 (k.val.2.val+1)

def Echo.originFinal (i : Selected c n) :=
  B.originNode μ i 0 + ∑ q ∈ range (beginAt c i), Y.originAt B μ q i

namespace Tape
def center : Tape c n where
  src q i := σ (μ q i)
  zero q i hi := by rw [hμ q i hi,map_zero]
  slot i j := eval₂Hom σ z (B.originNode μ i j)
  extra q i := eval₂Hom σ z (Y.originAt B μ q i)

theorem center_follows (hf : ∀ a, σ (B.conj a) = conj (σ a)) :
    (center B Y σ z μ hμ).Follows B Y σ z := by
  have h (q) (t : Socket c n q × Bool) :
      σ (B.twist t.2 (μ q t.1.val.1)) = (center B Y σ z μ hμ).digits q t := by
    rcases t with ⟨p,_|_⟩ <;> simp [Device.twist,digits,socket,center,hf]
  constructor
  · intro q p
    change eval₂Hom σ z (B.originNode μ p.val.1 p.val.2.val) = _
    rw [B.origin_move μ p]
    simp only [Device.originEmit,map_add,map_sum,map_mul,eval₂Hom_C,h]
    rfl
  intro q i
  change eval₂Hom σ z (Y.originAt B μ q i) = _
  simp only [Echo.originAt,map_add,map_sum,map_mul,eval₂Hom_C,h]
  rfl

theorem center_output (i : Selected c n) :
    (center B Y σ z μ hμ).output i = eval₂Hom σ z (Y.originFinal B μ i) := by
  simp only [output,center,Echo.originFinal,map_add,map_sum]

end Tape
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.center_follows
#print axioms Erdos137.Relative.Multiplex.Clock.Tape.center_output
