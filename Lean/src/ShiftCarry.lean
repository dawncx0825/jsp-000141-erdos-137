import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos137.Shift
open Real Finset
noncomputable section

def carry (θ A B u : ℝ) : ℤ := ⌊A*u+θ⌋ - ⌊B*u+θ⌋ - ⌊(A-B)*u⌋

theorem binary (θ A B u : ℝ) : carry θ A B u = 0 ∨ carry θ A B u = 1 := by
  have h1 := Int.le_floor_add (B*u+θ) ((A-B)*u)
  have h2 := Int.le_floor_add_floor (B*u+θ) ((A-B)*u)
  rw [show B*u+θ+(A-B)*u = A*u+θ by ring] at h1 h2
  unfold carry
  omega

def saw (v : ℝ) := Int.fract v - 1/2

lemma carry_saw (θ A B u : ℝ) :
    (carry θ A B u:ℝ) = 1/2 - saw (A*u+θ) + saw (B*u+θ) + saw ((A-B)*u) := by
  unfold carry saw Int.fract
  push_cast
  ring

lemma saw_periodic (v : ℝ) (k : ℤ) : saw (v+k) = saw v := by
  simp [saw,Int.fract_add_intCast]

/-- The high slot at the nth prime-power dilation has shift nθ mod 1.
The integer multiple of one cancels between the two shifted floors. -/
lemma prime_saw (θ A B u : ℝ) (n : ℕ) :
    (carry (Int.fract (n*θ)) A B (n*u):ℝ) =
      1/2 - saw (n*(A*u+θ)) + saw (n*(B*u+θ)) + saw (n*((A-B)*u)) := by
  rw [carry_saw,Int.fract]
  have e (X : ℝ) : X*(n*u) + (n*θ-⌊n*θ⌋) = n*(X*u+θ) + ((-⌊n*θ⌋:ℤ):ℝ) := by
    push_cast
    ring
  rw [e,e,saw_periodic,saw_periodic,show (A-B)*(n*u)=n*((A-B)*u) by ring]

theorem floor_total (v : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Ico 1 M, ⌊v+i/M⌋) = ⌊M*v⌋ - ⌊v⌋ := by
  rw [← Int.sum_floor_add_div v M,← sum_range_add_sum_Ico _ hM]
  simp

theorem carry_total (A B u : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Ico 1 M, carry (i/M) A B u) =
      ⌊M*(A*u)⌋ - ⌊A*u⌋ - (⌊M*(B*u)⌋ - ⌊B*u⌋) - (M-1:ℤ)*⌊(A-B)*u⌋ := by
  simp only [carry,sum_sub_distrib,floor_total _ hM,sum_const,Nat.card_Ico,
    nsmul_eq_mul,Nat.cast_sub hM,Nat.cast_one]

def label (M j : ℕ) : ℝ := 1-(j:ℝ)/M
def atom (M j : ℕ) (l r u : ℝ) := carry (label M j) (1/(M*l)) (1/(M*r)) u

lemma first_floor {M j : ℕ} (hj : 1 ≤ j) (hm : j ≤ M)
    {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (h : u < M*l) :
    ⌊1/(M*l)*u + label M j⌋ = if j*l ≤ u then (1:ℤ) else 0 := by
  have hM : (0:ℝ) < M := by exact_mod_cast hj.trans hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hθ : 0 ≤ label M j := sub_nonneg.mpr ((div_le_one hM).mpr (by exact_mod_cast hm))
  have hθ' : label M j < 1 := sub_lt_self _ (by positivity)
  have hv : 1/(M*l)*u < 1 := by rw [div_mul_eq_mul_div,one_mul]; exact (div_lt_one (by positivity)).mpr h
  have he : 1 ≤ 1/(M*l)*u + label M j ↔ j*l ≤ u := by
    unfold label
    rw [show (j:ℝ)/M = (j*l)/(M*l) by field_simp,div_mul_eq_mul_div,one_mul]
    rw [← div_le_div_iff_of_pos_right (a:=(j:ℝ)*l) (b:=u) (by positivity : 0 < M*l)]
    constructor <;> intro <;> linarith
  split
  next h =>
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_one]
    exact ⟨he.mpr h,by linarith⟩
  next h =>
    exact Int.floor_eq_zero_iff.mpr ⟨by positivity,lt_of_not_ge (mt he.mp h)⟩

theorem atom_first {M j : ℕ} (hj : 1 ≤ j) (hm : j ≤ M)
    {l r u : ℝ} (hl : 0 < l) (hr : l ≤ r) (hu : 0 ≤ u) (h : u < M*l) :
    atom M j l r u = if j*l ≤ u ∧ u < j*r then (1:ℤ) else 0 := by
  have hM : (0:ℝ) < M := by exact_mod_cast hj.trans hm
  have hle := mul_le_mul_of_nonneg_left hr hM.le
  have hle' := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg j)
  have he : ⌊(1/(M*l)-1/(M*r))*u⌋ = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    refine ⟨mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle)) hu,?_⟩
    rw [sub_mul]
    have h1 : 1/(M*l)*u < 1 := by
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_lt_one (by positivity)).mpr h
    exact (sub_le_self _ (by have := hl.trans_le hr; positivity)).trans_lt h1
  rw [atom,carry,first_floor hj hm hl hu h,
    first_floor hj hm (hl.trans_le hr) hu (h.trans_le hle),he]
  split_ifs <;> first | omega | exfalso; grind

end
end Erdos137.Shift
#print axioms Erdos137.Shift.binary
#print axioms Erdos137.Shift.prime_saw
#print axioms Erdos137.Shift.carry_total
#print axioms Erdos137.Shift.atom_first
