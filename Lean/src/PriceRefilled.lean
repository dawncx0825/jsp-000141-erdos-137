import PriceDeckCharge
import PriceRefill
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {α β : Type} [Fintype α] [Fintype β]
  (s : β → Jets.Slot p K) (R : β → Matrix α α P.R)
  (d : β → α → ℕ)
  (c : β → α → ℝ)

def principalFee := ∑ l, ∑ i, (d l i:ℝ)*c l i

variable [DecidableEq α] [DecidableEq β]
theorem refill_all (hs : Function.Injective s) (hr : ∀ l, P.ev (s l) (R l).det ≠ 0)
    (N : ℕ) (m : ℕ → β → ℕ) (k : ℕ → β)
    (hm : ∀ j < N, ∀ l, m (j+1) l = m j l + if l=k j then 1 else 0)
    (hd : ∀ l, (∑ i, d l i) = Fintype.card α * m 0 l)
    (hc : ∀ l, ∑ i, c l i = P.w (s l) (R l).det) :
    DeckCharge s R d (fun l i => d l i + (m N l - m 0 l))
      (principalFee (fun l i => d l i + (m N l - m 0 l)) c - principalFee d c +
        Fintype.card α * ∑ j ∈ range N, P.w (s (k j)) (accrued P s (m j) (k j))) := by
  let x j l i := d l i + (m j l - m 0 l)
  have h₀ : x 0 = d := by ext;simp [x]
  have h₁ (j) (hj : j ≤ N) (l) : m 0 l ≤ m j l := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [hm _ hj l];exact (ih (by omega)).trans (Nat.le_add_right ..)
  have h₂ (j) (hj : j < N) (l) (i) : x (j+1) l i = x j l i + if l=k j then 1 else 0 := by
    unfold x
    rw [hm j hj]
    have := h₁ j hj.le l
    omega
  have h₃ (j) (hj : j < N) (l) : (∑ i, x j l i) = Fintype.card α * m j l := by
    simp only [x,sum_add_distrib,hd,sum_const,card_univ,smul_eq_mul,← Nat.mul_add,
      Nat.add_sub_of_le (h₁ j hj.le l)]
  have h₄ (j) (hj : j < N) : principalFee (x (j+1)) c - principalFee (x j) c =
      P.w (s (k j)) (R (k j)).det := by
    simp only [principalFee,h₂ j hj,Nat.cast_add,add_mul,sum_add_distrib,add_sub_cancel_left]
    rw [sum_eq_single (k j)]
    · simpa using hc (k j)
    · intro l _ hl; simp [hl]
    simp
  have h₅ := deck_path (s:=s) (R:=R) N x (fun j => principalFee (x (j+1)) c -
    principalFee (x j) c + Fintype.card α * P.w (s (k j)) (accrued P s (m j) (k j)))
    (fun j hj => by
      rw [h₄ j hj]
      exact charge_full hs hr _ (h₃ j hj) (k j) (h₂ j hj))
  rw [sum_add_distrib,sum_range_sub (fun j => principalFee (x j) c),← mul_sum,h₀] at h₅
  exact h₅
end
end Erdos137.Price
#print axioms Erdos137.Price.refill_all
