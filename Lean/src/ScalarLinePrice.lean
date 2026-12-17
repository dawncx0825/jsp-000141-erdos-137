import ScalarPriceStep

/- Compute the difference of dot products on the actual integer
orders of the incoming and outgoing auxiliary copies. -/
namespace Erdos137.Scalar.Sink.Envelope
open Finset
noncomputable section
variable {J K S C X : Type} [Field K] [DecidableEq J]
  {P : Chart S C J X} {B : Setting K S J} (H : Envelope P B)

def line (N : ℕ) (up : Bool) (j : J) (h k : ℕ) (s : S) (i : Fin (2*N+1)) : ℕ :=
  if B.tag s = j then clipped N (B.t s) (B.a s) h k i else
    if up then 2*N*B.t s-H.b (P.cell s)*h else 2*N*B.t s+H.b (P.cell s)*k

def expense (N : ℕ) (j : J) (h k : ℕ) (s z : S) (i : Fin (2*N+1)) : ℝ :=
  let d := fun up l m => (H.line N up j l m s i:ℝ)*H.line N up j l m z i
  (d true h k - d true h h)+(d false k k - d false h k)

theorem line_cast (N : ℕ) (up : Bool) (j : J) (h k : ℕ) (s : S) (i : Fin (2*N+1))
    (hh : h ≤ N) :
    (H.line N up j h k s i:ℝ) =
    if B.tag s = j then 2*N*B.t s+B.a s*min ((i.val-N : ℕ):ℝ) k -
        B.a s*min ((N-i.val : ℕ):ℝ) h
    else if up then 2*N*B.t s-H.b (P.cell s)*h else 2*N*B.t s+H.b (P.cell s)*k := by
  have he : H.b (P.cell s)*h ≤ 2*N*B.t s := by
    rw [H.ht]
    exact (Nat.mul_le_mul (H.cap _) hh).trans (show 2*H.t (P.cell s)*N = 2*N*H.t (P.cell s)
      by ring).le
  have hb : B.a s*min (N-i.val) h ≤ 2*N*B.t s :=
    (Nat.mul_le_mul (H.le s) (min_le_right ..)).trans he
  unfold line
  split
  · rw [clipped,Nat.cast_sub (hb.trans (Nat.le_add_right ..))]
    push_cast; rfl
  · cases up <;> simp [Nat.cast_sub he]

theorem pos (N : ℕ) (j : J) (h w x : ℕ) (s z : S) (hk : h+w ≤ N) (hx : x ≤ N) :
    let p := min (x:ℝ) h
    let q := min (x:ℝ) (h+w)
    let t := (2:ℝ)*N*B.t s
    let u := (2:ℝ)*N*B.t z
    H.expense N j h (h+w) s z ⟨N+x,by omega⟩ =
      jump j (B.tag s) (B.tag z) (t+B.a s*p) (t+B.a s*q) (u+B.a z*p)
        (u+B.a z*q) (t-H.b (P.cell s)*h) (u-H.b (P.cell z)*h) := by
  have hh : h ≤ N := by omega
  simp only [expense,H.line_cast _ _ _ _ _ _ _ hh,H.line_cast _ _ _ _ _ _ _ hk,
    Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (Nat.le_add_right N x),
    Nat.cast_zero,min_eq_left (Nat.cast_nonneg (α:=ℝ) h),
    min_eq_left (by positivity : (0:ℝ) ≤ h+w),mul_zero,sub_zero,sub_self,add_zero,
    Bool.false_eq_true,ite_true,ite_false,Nat.cast_add,jump]

theorem neg (N : ℕ) (j : J) (h w x : ℕ) (s z : S) (hk : h+w ≤ N) (hx : x ≤ N) :
    let p := min (x:ℝ) h
    let q := min (x:ℝ) (h+w)
    let t := (2:ℝ)*N*B.t s
    let u := (2:ℝ)*N*B.t z
    H.expense N j h (h+w) s z ⟨N-x,by omega⟩ =
      jump j (B.tag s) (B.tag z) (t-B.a s*p) (t-B.a s*q) (u-B.a z*p)
        (u-B.a z*q) (t+H.b (P.cell s)*(h+w)) (u+H.b (P.cell z)*(h+w)) := by
  have hh : h ≤ N := by omega
  simp only [expense,H.line_cast _ _ _ _ _ _ _ hh,H.line_cast _ _ _ _ _ _ _ hk,
    zero_add,Nat.sub_sub_self hx,Nat.sub_eq_zero_of_le (Nat.sub_le N x),
    Nat.cast_zero,min_eq_left (Nat.cast_nonneg (α:=ℝ) h),
    min_eq_left (by positivity : (0:ℝ) ≤ h+w),mul_zero,sub_self,add_zero,
    Bool.false_eq_true,ite_true,ite_false,Nat.cast_add,jump]

theorem split_sum (N : ℕ) (f : Fin (2*N+1) → ℝ) (g : ℕ → ℝ)
    (hz : f ⟨N,by omega⟩ = 0)
    (h : ∀ x (hx : x ≤ N), f ⟨N+x,by omega⟩ + f ⟨N-x,by omega⟩ = g x) :
    ∑ i, f i = ∑ x ∈ range (N+1), g x := by
  let F := fun i : ℕ => if hi : i < 2*N+1 then f ⟨i,hi⟩ else 0
  have he : (∑ i, f i) = ∑ i ∈ range (2*N+1), F i := by
    rw [← Fin.sum_univ_eq_sum_range F]
    exact sum_congr rfl fun i _ => by simp only [F,dite_eq_left i.isLt]
  have hr : ∑ i ∈ range (N+1), F (N-i) = ∑ i ∈ range N, F i := by
    have h₀ : F N = 0 := by simp [F,hz]
    have h₁ : (∑ i ∈ range (N+1), F (N-i)) = ∑ i ∈ range (N+1), F i := by
      simpa using sum_range_reflect F (N+1)
    rw [h₁,sum_range_succ,h₀,add_zero]
  rw [he,show 2*N+1=N+(N+1) by omega,sum_range_add,← hr,add_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hx' := Nat.le_of_lt_succ (mem_range.mp hx)
  simpa only [F,dite_eq_left (show N+x < 2*N+1 by omega),dite_eq_left (show N-x < 2*N+1 by omega)]
    using h x hx'

theorem expense_sum (N : ℕ) (j : J) (h w : ℕ) (s z : S) (hk : h+w ≤ N) :
    ∑ i, H.expense N j h (h+w) s z i =
      ∑ x ∈ range (N+1), charges j (B.tag s) (B.tag z)
        (2*N*B.t s) (B.a s) (H.b (P.cell s)) (2*N*B.t z) (B.a z) (H.b (P.cell z)) h w x := by
  apply split_sum
  · simp [expense,line,clipped]
  · intro x hx
    rw [H.pos N j h w x s z hk hx,H.neg N j h w x s z hk hx]
    rfl

end
end Erdos137.Scalar.Sink.Envelope
