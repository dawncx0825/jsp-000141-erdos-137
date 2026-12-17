import ShiftBand

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset
open scoped Classical
noncomputable section

structure Rule (X M : ℕ) (L : Type) where
  far : (X:ℝ) < M-1
  side : Bool → L
  num : Bool → L → ℕ
  positive : ∀ b i, 1 ≤ num b i
  upper : ∀ b i, num b i < M
  withSide : ∀ b, num b (side b) = 1
  across : ∀ b c, b ≠ c → num b (side c) = M-1

namespace Rule
variable {X M : ℕ} {L : Type} (R : Rule X M L)

def bit (z : Bool × Cell X) (i : L) (u : ℝ) : ℕ :=
  (atom M (R.num z.1 i) (left z.2) (right z.2) u).toNat

def value (f : Bool × Cell X → ℕ) (i : L) (u : ℝ) :=
  ∑ z, f z * R.bit z i u

def extend (Y : ℝ) (f : Bool × Cell X → ℕ) (p : L × ℝ) :=
  if p.2 < Y then R.value f p.1 p.2 else 0

theorem monotone (Y : ℝ) : Monotone (R.extend Y) := by
  intro f g h p
  unfold extend value
  split
  · exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)
  exact le_rfl

@[simp] lemma zero (Y : ℝ) : R.extend Y 0 = 0 := by
  funext p
  simp [extend,value]

theorem add (Y : ℝ) (f g : Bool × Cell X → ℕ) :
    R.extend Y (f+g) = R.extend Y f + R.extend Y g := by
  funext p
  simp only [extend,value,Pi.add_apply,add_mul,sum_add_distrib]
  split <;> simp

lemma bit_one (z : Bool × Cell X) (i : L) (u : ℝ) : R.bit z i u ≤ 1 := by
  unfold bit atom
  rcases binary (label M (R.num z.1 i)) (1/(M * left z.2)) (1/(M * right z.2)) u with h|h <;>
    rw [h] <;> decide

lemma bit_before (z : Bool × Cell X) (i : L) {u : ℝ} (hu : 0 ≤ u) (hl : u < 1) :
    R.bit z i u = 0 := by
  have h := bounds z.2
  have h1 : (1:ℝ) ≤ R.num z.1 i := by exact_mod_cast R.positive z.1 i
  have h2 : (1:ℝ) ≤ M := by exact_mod_cast (R.positive z.1 i).trans (R.upper z.1 i).le
  have hm := hl.trans_le (one_le_mul_of_one_le_of_one_le h2 h.1)
  have hh := hl.trans_le (one_le_mul_of_one_le_of_one_le h1 h.1)
  rw [bit,atom_first (R.positive ..) (R.upper ..).le (zero_lt_one.trans_le h.1) h.2.1 hu hm,
    ite_eq_right (fun e => hh.not_ge e.1)]
  rfl

lemma vanishes (Y : ℝ) (f : Bool × Cell X → ℕ) (i : L) {u : ℝ} (hu : 0 ≤ u) (hl : u < 1) :
    R.extend Y f (i,u) = 0 := by
  simp [extend,value,fun z => R.bit_before z i hu hl]

lemma bit_at (z : Bool × Cell X) (c : Bool) {u : ℝ} (hu : 0 < u) (hx : u < M-1) :
    R.bit z (R.side c) u = if z.1 = c ∧ inside z.2 u then 1 else 0 := by
  unfold bit
  by_cases h : z.1 = c
  · rw [h,R.withSide,atom_on R.far z.2 hu hx,inside_range _ hu]
    split_ifs <;> simp_all
  rw [R.across _ _ h,atom_off R.far z.2 hu hx,ite_eq_right (fun e => h e.1)]
  rfl

theorem core {Y : ℝ} (hy : (X:ℝ) ≤ Y) (f : Bool × Cell X → ℕ) (c : Bool)
    {u : ℝ} (hu : 1 ≤ u) (hx : u < X) (s : Cell X) (hs : inside s u) :
    R.extend Y f (R.side c,u) = f (c,s) := by
  have ht := hx.trans R.far
  have hp := zero_lt_one.trans_le hu
  rw [extend,ite_eq_left (hx.trans_le hy),value,sum_eq_single (c,s)]
  · simp [R.bit_at _ c hp ht,hs]
  · intro z _ hn
    change f z * R.bit z (R.side c) u = _
    rw [R.bit_at _ c hp ht,ite_eq_right (by
      intro h
      exact hn (Prod.ext h.1 ((inside_unique hu hx _ h.2).trans (inside_unique hu hx s hs).symm))),mul_zero]
  simp

theorem gap (Y : ℝ) (f : Bool × Cell X → ℕ) (c : Bool)
    {u : ℝ} (hu : 0 < u) (hx : (X:ℝ) ≤ u) (hh : u < M-1) :
    R.extend Y f (R.side c,u) = 0 := by
  unfold extend
  split
  · apply sum_eq_zero
    intro z _
    change f z * R.bit z (R.side c) u = _
    rw [R.bit_at _ c hu hh,ite_eq_right (by
      intro h
      exact (not_lt.mpr ((bounds z.2).2.2.trans hx)) ((inside_range _ hu).mp h.2).2),mul_zero]
  rfl

end Rule
end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.Rule.core
#print axioms Erdos137.Shift.Band.Rule.gap
#print axioms Erdos137.Shift.Band.Rule.monotone
