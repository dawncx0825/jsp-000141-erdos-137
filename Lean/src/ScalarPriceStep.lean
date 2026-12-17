import ScalarEnvelope

/- Auxiliary copies are indexed by the tag being changed. The same
exterior is used before and after the change. -/
namespace Erdos137.Scalar.Sink.Envelope
open Finset
noncomputable section
variable {J : Type} [DecidableEq J] [Fintype J]

def jump (j s z : J) (p q r t f g : ℝ) : ℝ :=
  (if s = j then q else f)*(if z = j then t else g) -
  (if s = j then p else f)*(if z = j then r else g)

theorem jumps (s z : J) (p q r t f g : ℝ) :
    (∑ j, jump j s z p q r t f g) =
      if s = z then q*t-p*r else (q*g-p*g)+(f*t-f*r) := by
  by_cases h : s = z
  · subst z
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · simp [jump]
    · intro j _ hj
      simp [jump,Ne.symm hj]
  · have he (j : J) : jump j s z p q r t f g =
        (if s = j then q*g-p*g else 0)+(if z = j then f*t-f*r else 0) := by
      by_cases hs : s = j
      · subst j; simp [jump,Ne.symm h]
      · by_cases hz : z = j
        · subst j; simp [jump,h]
        · simp [jump,hs,hz]
    simp_rw [he,sum_add_distrib]
    simp [h]

/-- At positive displacement x only the upward exchange changes the
coefficient. At displacement −x only the downward exchange changes it.
At x=0 both differences are zero. -/
def charges (j s z : J) (t a b u c d : ℝ) (h w x : ℕ) : ℝ :=
  let p := min (x:ℝ) h
  let q := min (x:ℝ) (h+w)
  jump j s z (t+a*p) (t+a*q) (u+c*p) (u+c*q) (t-b*h) (u-d*h) +
  jump j s z (t-a*p) (t-a*q) (u-c*p) (u-c*q) (t+b*(h+w)) (u+d*(h+w))

theorem sum_charges (s z : J) (t a b u c d : ℝ) (h w x : ℕ)
    (hs : a = b ∧ c = d ∨ a = 0 ∧ c = 0) :
    ∑ j, charges j s z t a b u c d h w x =
      auxDelta (decide (s=z)) t a u c h w x := by
  unfold charges auxDelta
  dsimp only
  rw [sum_add_distrib,jumps,jumps]
  by_cases he : s = z
  · simp [he]
  · simp only [he,ite_false,decide_false,Bool.false_eq_true]
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

variable {K S C X : Type} [Field K] {P : Chart S C J X} {B : Setting K S J}
  (H : Envelope P B)

def cost (s z : S) (r w : ℕ) : ℝ :=
  let n : ℝ := 2*(r:ℝ)*w
  ∑ l ∈ range r, ∑ x ∈ range (r*w+1), ∑ j,
    charges j (B.tag s) (B.tag z) (n*B.t s) (B.a s) (H.b (P.cell s))
      (n*B.t z) (B.a z) (H.b (P.cell z)) (l*w) w x

theorem cost_eq (s z : S) (hs : H.use (B.tag s) = H.use (B.tag z)) (r w : ℕ) :
    let n : ℝ := 2*(r:ℝ)*w
    H.cost s z r w = auxNet (decide (B.tag s = B.tag z)) (n*B.t s) (B.a s)
      (n*B.t z) (B.a z) r w := by
  unfold cost auxNet
  intro n
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_charges _ _ _ _ _ _ _ _ _ _ _ ?_
  rw [H.ha,H.ha,hs]
  cases H.use (B.tag z) <;> simp

theorem inactive_cost (s z : S) (hs : H.use (B.tag s) = false) (hz : H.use (B.tag z) = false)
    (r w : ℕ) : H.cost s z r w = 0 := by
  rw [H.cost_eq s z (hs.trans hz.symm) r w,H.ha,H.ha,hs,hz]
  simp [auxNet,auxDelta]
end
end Erdos137.Scalar.Sink.Envelope
