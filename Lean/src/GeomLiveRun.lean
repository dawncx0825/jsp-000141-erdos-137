import GeomLiveBack

/- At a moving edge the entire input, including terms that depend on
   local letters, may be used while the transmitted polynomial stays
   fixed. The latter is uniform in all zoom indices. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Async.Recursion
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile Filter Finset Hermite MvPolynomial
open scoped Classical
variable {E I α : Type} [Field E] [NumberField E] [Fintype I] [Fintype α]
    {w : α → ℝ} {M κ : ℝ} {v : FinPlace E} {L : ScaledModel v κ}
    {X : L.ι → Type} {A : ∀ b, Env (X b)} {n m : ℕ}
    {start : I → ℕ} {ν : ∀ q : ℕ, Moving start n q → ℝ}
    {coord : ∀ q : ℕ, Moving start n q → α}
    {c : Sector} {T : Chart L (shiftWeight w M)}
    {hw : ∀ q, Layer.Order.Weights (ν q) w (coord q) M}
    (R : Recursion A c T hw m)

def reduction (i : I) (j : ℕ) : signal L X := fun b r => L.red b (R.x i j b r)
def addSignal (i : I) (j : ℕ) : signal L X := fun b r => L.red b (R.y i j b r)

variable [∀ b, Finite (X b)] [∀ b, Nonempty (X b)]
  {a B u : ℝ} {z : I → Column (n+1) a u B} {V : Read L.series A}

def step (hm : 0 < M) (hl : ∀ i, start i + n ≤ m)
    (paid : ∀ i j, j < n → (L.view (.full c) .id a ((z i).G j)).read (R.addSignal i j) ≤ V)
    (q : ℕ) (hq : q < m)
    (o : Phase (fun s : Moving start n q => z s.val.1) (fun s => s.val.2))
    (hd : ∀ s : Moving start n q, D (z s.val.1) (s.val.2.val+1) = w (coord q s))
    (he : o.φ = Node.potential (ν q) M) (hr : o.R = M) :
    Step start V (.full c) z R.reduction q := by
  refine (R.valid q hq).edge T o hd he hr hm
    (fun p => R.x p.val.1 (p.val.2.val+1)) (fun p => R.y p.val.1 p.val.2.val)
    (fun p => R.x p.val.1 p.val.2.val) ?_ ?_ ?_ ?_ (R.update q hq)
  · exact eventually_all.mpr fun p =>
      (R.valid_at hm hl _ _ p.val.2.isLt).mono fun _ h => h.2
  · exact eventually_all.mpr fun p =>
      (R.addend _ _ p.val.2.isLt).mono fun _ h => h.2
  · intro p
    filter_upwards [R.addend p.val.1 _ p.val.2.isLt] with b hy
    exact fun _ _ h => congrArg (L.red b) (hy.1 h)
  exact Finset.sup_le fun p _ => paid _ _ p.val.2.isLt

end Erdos137.Relative.Cascade.Async.Recursion
#print axioms Erdos137.Relative.Cascade.Async.Recursion.step
