import Mathlib.Analysis.SpecialFunctions.Log.Basic
import UpChebRealRotation
import Mathlib.Data.Finset.Basic

namespace Erdos137.PrimeSplit
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} {S : Finset I} {p : I → Nat.Primes}
  {R ε B : ℝ}

def CanPlace (S : Finset I) (p : I → Nat.Primes) (ε B : ℝ) : Prop :=
  ∀ x : I → ℝ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ B ∧ ∀ i ∈ S, Hits (log (p i).val) ε (t-x i)

theorem CanPlace.next (h : CanPlace S p ε B) (x : I → ℝ) (a : ℝ) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ a+B ∧ ∀ i ∈ S, Hits (log (p i).val) ε (t-x i) := by
  obtain ⟨t,ht,ht',hh⟩ := h fun i => x i - a
  refine ⟨a+t,by linarith,by linarith,?_⟩
  intro i hi
  rw [show a+t-x i = t-(x i-a) by ring]
  exact hh i hi

theorem Hits.add_multiple {x y ε' : ℝ} (hx : Hits R ε x) (hy : Hits R ε y)
    (n : ℕ) (he : (1+(n:ℝ))*ε ≤ ε') : Hits R ε' (x+n*y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨i+n*j,?_⟩
  push_cast
  rw [show x+n*y - (i+(n:ℝ)*j)*R = (x-i*R)+n*(y-j*R) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,Nat.abs_cast]
  linarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n)]

theorem CanPlace.insert {i : I} (h : CanPlace S p ε B) (he : 0 ≤ ε)
    (hi : i ∉ S) {ε' B' h₀ δ : ℝ} (hh : 1 ≤ h₀) (hh' : h₀ ≤ 1 + B)
    (hs : ∀ j ∈ S, Hits (log (p j).val) ε h₀)
    (q : Nat.Primes) (n : ℕ) (hn : 1 ≤ n) (hd : 0 < δ)
    (avoid : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ m : ℤ, δ ≤ |k*h₀/log q.val-m|)
    (ht : log q.val/(n+1) ≤ ε') (hε : (1+n/δ)*ε ≤ ε')
    (hb : B + n/δ*(1+B) ≤ B') :
    CanPlace (insert i S) (Function.update p i q) ε' B' := by
  intro x
  obtain ⟨t,ht₀,ht₁,hx⟩ := h x
  have hr : 0 < log q.val := log_pos (by exact_mod_cast q.property.one_lt)
  obtain ⟨a,ha,ja,hja⟩ := rotation hr hd n hn avoid (x i-t)
  refine ⟨t+a*h₀,add_nonneg ht₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)),
    (add_le_add ht₁ (mul_le_mul ha hh' (by linarith) (by positivity))).trans hb,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · rw [Function.update_self]
    exact ⟨ja, by rw [show t+a*h₀-x j = a*h₀-(x j-t) by ring]; exact hja.trans ht⟩
  · have hji : j ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hji,show t+a*h₀-x j = t-x j+a*h₀ by ring]
    exact (hx j hj).add_multiple (hs j hj) a
      ((mul_le_mul_of_nonneg_right (by linarith : 1+(a:ℝ) ≤ 1+n/δ) he).trans hε)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.CanPlace.insert
