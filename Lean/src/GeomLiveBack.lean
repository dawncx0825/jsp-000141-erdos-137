import GeomTransmitter

/- Propagate the ambient integral lifts themselves before reducing.
   The active sets can vary in size at every time. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Async
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile Filter Finset Hermite MvPolynomial
open scoped Classical

variable {E I α : Type} [Field E] [NumberField E] [Fintype I] [Fintype α]
    {w : α → ℝ} {M κ : ℝ} {v : FinPlace E} {L : ScaledModel v κ}
    {X : L.ι → Type} {A : ∀ b, Env (X b)} {n m : ℕ}
    {start : I → ℕ} {ν : ∀ q : ℕ, Moving start n q → ℝ}
    {coord : ∀ q : ℕ, Moving start n q → α}

structure Recursion (A : ∀ b, Env (X b)) (c : Sector)
    (T : Chart L (shiftWeight w M))
    (hw : ∀ q, Layer.Order.Weights (ν q) w (coord q) M) (m : ℕ) where
  x : I → ℕ → Lift L X
  y : I → ℕ → Lift L X
  P : ∀ q, Moving start n q → Moving start n q → MvPolynomial (Option α) E
  valid : ∀ q, q < m → Layer.Transfer v (hw q) (P q)
  addend : ∀ i j, j < n → ∀ᶠ b in L.U, (A b).Typed c (y i j b) ∧
    ∀ r, y i j b r ∈ (L.lab b.1).S b.2
  last : ∀ i, ∀ᶠ b in L.U, (A b).Typed c (x i n b) ∧ ∀ r, x i n b r ∈ (L.lab b.1).S b.2
  update : ∀ q, q < m → ∀ᶠ b in L.U, ∀ (p : Moving start n q) t,
    x p.val.1 p.val.2.val b t = y p.val.1 p.val.2.val b t +
      ∑ k, eval₂Hom L.emb (T.x b.1) (P q p k) * x k.val.1 (k.val.2.val+1) b t

namespace Recursion
variable {c : Sector} {T : Chart L (shiftWeight w M)}
    {hw : ∀ q, Layer.Order.Weights (ν q) w (coord q) M}
    (R : Recursion A c T hw m) (hm : 0 < M) (hl : ∀ i, start i + n ≤ m)

include R hm hl in
set_option maxHeartbeats 700000 in
theorem valid_at (i : I) (j : ℕ) (hj : j ≤ n) :
    ∀ᶠ b in L.U, (A b).Typed c (R.x i j b) ∧
      ∀ r, R.x i j b r ∈ (L.lab b.1).S b.2 := by
  suffices h : ∀ d : ℕ, ∀ i j, j ≤ n → m ≤ start i+j+d →
      ∀ᶠ b in L.U, (A b).Typed c (R.x i j b) ∧
        ∀ r, R.x i j b r ∈ (L.lab b.1).S b.2 from h m i j hj (by omega)
  intro d
  induction d with
  | zero =>
    intro a e he hd
    obtain rfl : e = n := by have := hl a; omega
    exact R.last a
  | succ d ih =>
    intro a e he hd
    rcases Nat.lt_or_eq_of_le he with he|rfl
    · let q := start a + e
      have hq : q < m := by have := hl a; unfold q; omega
      let p : Moving start n q := ⟨(a,⟨e,he⟩),rfl⟩
      have hall := eventually_all.mpr fun k : Moving start n q =>
        ih k.val.1 (k.val.2.val+1) k.val.2.isLt (by
          have h : start k.val.1 + k.val.2.val = start a + e := k.property
          omega)
      filter_upwards [hall,R.addend a e he,(R.valid q hq).integral T hm,R.update q hq]
        with b hx hy hp hu
      change (A b).Typed c (R.x p.val.1 p.val.2.val b) ∧
        ∀ r, R.x p.val.1 p.val.2.val b r ∈ (L.lab b.1).S b.2
      constructor
      · intro r s hrs
        rw [hu p r,hu p s]
        exact congrArg₂ (· + ·) (hy.1 hrs)
          (sum_congr rfl fun k _ => congrArg (_ * ·) ((hx k).1 hrs))
      intro r
      rw [hu p r]
      exact add_mem (hy.2 r) (sum_mem fun k _ => mul_mem (hp p k) ((hx k).2 r))
    exact R.last a

end Recursion
end Erdos137.Relative.Cascade.Async
#print axioms Erdos137.Relative.Cascade.Async.Recursion.valid_at
