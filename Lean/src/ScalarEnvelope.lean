import ScalarSponsored
import ScalarAssembly
import ScalarArch

/- Real quadratic application. The envelope and the trace are constant
on a side cell. Each automorphism either uses the whole envelope or
stays flat for all frequencies. No restriction to a single connected
component of the conjugation graph is then necessary within a cluster. -/
namespace Erdos137.Scalar.Sink
open Module Submodule Setting
noncomputable section
variable {K S C J X : Type} [Field K]

structure Envelope (P : Chart S C J X) (B : Setting K S J) where
  b : C → ℕ
  t : C → ℕ
  use : J → Bool
  tag : ∀ s, B.tag s = P.tag s
  ha : ∀ s, B.a s = if use (B.tag s) then b (P.cell s) else 0
  ht : ∀ s, B.t s = t (P.cell s)
  cap : ∀ c, b c ≤ 2*t c

namespace Envelope
variable {P : Chart S C J X} {B : Setting K S J} (H : Envelope P B)

def full : Setting K S J := { B with
  a := fun s => H.b (P.cell s)
  cap := fun s => (H.ht s).symm ▸ H.cap (P.cell s) }

def align : Align P H.full where
  a := H.b
  t := H.t
  tag := H.tag
  ha _ := rfl
  ht := H.ht
  cap := H.cap

theorem le (s : S) : B.a s ≤ H.b (P.cell s) := by
  rw [H.ha]
  split <;> simp

theorem floor (N h k : ℕ) : H.full.floorLevel N h ≤ B.levels N h k := by
  intro x
  apply le_trans _ (B.floor_le N h k x)
  unfold floorLevel
  have he : 2*N*B.t x.1-H.b (P.cell x.1)*h ≤ 2*N*B.t x.1-B.a x.1*h :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right h (H.le x.1)) _
  unfold full
  split
  · rename_i hx
    rw [ite_eq_left (hx.trans he)]
  · exact bot_le

theorem ceil (N h k : ℕ) : B.levels N h k ≤ H.full.ceilLevel N k := by
  intro x
  apply le_trans (B.le_ceil N h k x)
  unfold ceilLevel
  have he := Nat.add_le_add_left (Nat.mul_le_mul_right k (H.le x.1)) (2*N*B.t x.1)
  unfold full
  split
  · rename_i hx
    rw [ite_eq_left (hx.trans he)]
  · exact bot_le

include H in
theorem flat (s : S) (hs : H.use (B.tag s) = false) (N h k : ℕ) (i : Fin (2*N+1)) :
    clipped N (B.t s) (B.a s) h k i = 2*N*B.t s := by
  simp [clipped,H.ha,hs]

include H in
theorem flat_mass (s : S) (hs : H.use (B.tag s) = false) (n : ℕ) (L : ℝ) :
    B.a s = 0 ∧
    (∑ i ∈ Finset.range (n+1), order n (B.t s) (B.a s) i) = (n+1:ℝ)*(n*B.t s) ∧
    (∑ i ∈ Finset.range (n+1), (order n (B.t s) (B.a s) i)^2) =
      (n+1:ℝ)*(n*B.t s)^2 ∧
    (∑ i ∈ Finset.range (n+1), order n (B.t s) (B.a s) i*gs n L i) =
      n*gram n*B.t s := by
  have ha : B.a s = 0 := by simp [H.ha,hs]
  refine ⟨ha,?_,?_,?_⟩
  · simp [ha,order]
  · simp [order_sq,ha]
  · rw [gs_weighted,ha,gram]
    push_cast
    ring

/-- The actual increment uses both slopes a and exterior envelopes b.
On a selected pair it is the usual equal-envelope increment and on
an unselected pair both moving slopes vanish. -/
def increment (a b c d : ℝ) (h w x : ℕ) :=
  let p := min (x:ℝ) h
  let q := min (x:ℝ) (h+w)
  (a*q-a*p)*((d*h-c*p)+(d*(h+w)-c*q)) +
    (c*q-c*p)*((b*h-a*p)+(b*(h+w)-a*q))

theorem paired (s z : S) (hs : H.use (B.tag s) = H.use (B.tag z)) (h w x : ℕ) :
    increment (B.a s) (H.b (P.cell s)) (B.a z) (H.b (P.cell z)) h w x =
      clipIncrement (B.a s) (B.a z) h w x := by
  rw [H.ha,H.ha,hs]
  cases H.use (B.tag z) <;> simp [increment,clipIncrement]

end Envelope
end
end Erdos137.Scalar.Sink
