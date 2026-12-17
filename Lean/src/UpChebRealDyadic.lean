import UpChebRealPairs

namespace Erdos137.PrimeSplit
open NumberField Finset Real
open scoped Classical
noncomputable section

def charge (l : List Nat.Primes) : ℝ := (l.map fun p => log p.val).sum

theorem charge_append (l r : List Nat.Primes) :
    charge (l ++ r) = charge l + charge r := by simp [charge]

theorem charge_const (n : ℕ) (p : Nat.Primes) :
    charge (List.replicate n p) = n * log p.val := by simp [charge]

private theorem replace {S : Finset Nat.Primes} {p q : Nat.Primes} (hp : p ∈ S) (hq : q ∈ S)
    {m : ℕ} {X v y : ℝ} (hX : 0 < X)
    (h : X ≤ m * (log q.val - log p.val)) (h' : log q.val - log p.val ≤ v)
    (hy : 0 ≤ y) (hy' : y < X) :
    ∃ l : List Nat.Primes, l.length = m ∧ (∀ a ∈ l, a ∈ S) ∧
      0 ≤ m * log p.val + y - charge l ∧ m * log p.val + y - charge l < v := by
  let d := log q.val - log p.val
  have hd : 0 < d := pos_of_mul_pos_right (hX.trans_le h) (by positivity)
  let i := ⌊y/d⌋₊
  have hi : i ≤ m := (Nat.floor_lt (div_nonneg hy hd.le) |>.mpr
    ((div_lt_iff₀ hd).mpr (hy'.trans_le h))).le
  have hlo : (i:ℝ)*d ≤ y := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hy hd.le))
  have hhi : y < ((i:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (y/d))
  refine ⟨List.replicate (m-i) p ++ List.replicate i q,by simp [hi],?_,?_⟩
  · intro a ha
    simp only [List.mem_append,List.mem_replicate] at ha
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  · rw [charge_append,charge_const,charge_const,Nat.cast_sub hi]
    unfold d at hlo hhi
    constructor <;> linarith

theorem dyadic_price {S : Finset Nat.Primes} {u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2)
    (n m : ℕ) (hn : 2 * 2^n ≤ S.card) (hm : 8 * exp u ≤ (m:ℝ) * S.card) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ n * (m:ℝ) * (u+1) ∧ ∀ x : ℝ, 0 ≤ x → x < 1 →
      ∃ l : List Nat.Primes, l.length = n*m ∧ (∀ a ∈ l, a ∈ S) ∧
        0 ≤ b+x-charge l ∧ b+x-charge l < 1 / 2^n := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,by simp,fun x hx hx' => ⟨[],by simp,by simp,?_⟩⟩
    simpa [charge] using And.intro hx hx'
  | succ n ih =>
    obtain ⟨b,hb,hb',h⟩ := ih (by rw [pow_succ] at hn; omega)
    obtain ⟨p,hp,q,hq,hl,hh⟩ := prime_pair S (2^(n+1)) (by positivity) hS hn
    push_cast at hh hl
    have hp' := log_range (hS p hp).1 (hS p hp).2
    have hlow : 1 / (2:ℝ)^n ≤ m * (log q.val - log p.val) := by
      have he := hm.trans (mul_le_mul_of_nonneg_left hl (by positivity))
      rw [div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ (show 0 < 8 * exp u by positivity)
      rw [pow_succ] at he
      linarith
    have hhigh : log q.val - log p.val ≤ 1 / (2:ℝ)^(n+1) := by
      rw [le_div_iff₀ (by positivity),mul_comm]; exact hh.le
    refine ⟨b + m * log p.val,add_nonneg hb
      (mul_nonneg (by positivity) (hu.trans hp'.1.le)),?_,?_⟩
    · push_cast
      linarith [mul_le_mul_of_nonneg_left hp'.2.le (show 0 ≤ (m:ℝ) by positivity)]
    intro x hx hx'
    obtain ⟨l,hl',ha,he,he'⟩ := h x hx hx'
    obtain ⟨r,hr',hd,he₁,he₂⟩ :=
      replace hp hq (by positivity) hlow hhigh he he'
    refine ⟨l ++ r,by simp [hl',hr',Nat.succ_mul],?_,?_⟩
    · intro a hmem
      exact (List.mem_append.mp hmem).elim (ha a) (hd a)
    · rw [charge_append]
      constructor <;> linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.dyadic_price
