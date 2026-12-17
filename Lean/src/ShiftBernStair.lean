import ShiftBernWeak

namespace Erdos137.Shift.JumpTest
open Real MeasureTheory Filter Set
open scoped Classical Topology
noncomputable section

def plus (J L : JumpTest) : JumpTest where
  I := J.I ⊕ L.I
  pos := Sum.elim J.pos L.pos
  coeff := Sum.elim J.coeff L.coeff
  positive := by rintro (i|i); exact J.positive _; exact L.positive _
  finite := by
    intro R
    apply (((J.finite R).image Sum.inl).union ((L.finite R).image Sum.inr)).subset
    rintro (i|i) hi
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨i,hi,rfl⟩
  small := Summable.sum _ J.small L.small

theorem eval_hasSum (J : JumpTest) (t : ℝ) :
    HasSum (fun i => if J.pos i ≤ t then J.coeff i else 0) (J.eval t) := by
  have he : J.eval t = ∑ i ∈ J.trunc t, if J.pos i ≤ t then J.coeff i else 0 :=
    J.eval_eq le_rfl
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun i hi =>
    if_neg (fun h => hi (J.mem_trunc.mpr h)))

@[simp] theorem plus_eval (J L : JumpTest) (t : ℝ) :
    (J.plus L).eval t = J.eval t + L.eval t := by
  apply ((J.plus L).eval_hasSum t).unique
  exact HasSum.sum (J.eval_hasSum t) (L.eval_hasSum t)

def ofFinite {ι : Type} [Fintype ι] (l c : ι → ℝ) (hl : ∀ i, 0 < l i) : JumpTest where
  I := ι
  pos := l
  coeff := c
  positive := hl
  finite _ := Set.toFinite _
  small := (hasSum_fintype _).summable

theorem ofFinite_eval {ι : Type} [Fintype ι] (l c : ι → ℝ) (hl : ∀ i, 0 < l i) (t : ℝ) :
    (ofFinite l c hl).eval t = ∑ i, if l i ≤ t then c i else 0 :=
  ((ofFinite l c hl).eval_hasSum t).unique (hasSum_fintype (fun i : ι => if l i ≤ t then c i else 0))

variable {A θ : ℝ}

def stairs (hA : 0 < A) (hθ : 0 ≤ θ) (hθ' : θ < 1) (c : ℝ) : JumpTest where
  I := ℕ
  pos n := ((n:ℝ)+1-θ)/A
  coeff _ := c
  positive n := div_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hA
  finite R := by
    apply (Finset.range ⌊R*A+θ⌋₊).finite_toSet.subset
    intro n hn
    have he := (div_le_iff₀ hA).mp hn
    exact Finset.mem_range.mpr (show n+1 ≤ ⌊R*A+θ⌋₊ from Nat.le_floor
      (by rw [Nat.cast_succ]; linarith))
  small := by
    let d := (1-θ)/A
    have hd : 0 < d := div_pos (by linarith) hA
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show (1:ℕ)<2 by decide))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hs.mul_left (|c|/d^2))
    have hl : d*(n+1:ℝ) ≤ ((n:ℝ)+1-θ)/A := by
      unfold d
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hA.le
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [Nat.cast_succ,← mul_div_assoc,mul_one,div_div,← mul_pow]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hl _)

variable (hA : 0 < A) (hθ : 0 ≤ θ) (hθ' : θ < 1)

theorem stairs_eval (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (stairs hA hθ hθ' c).eval t = c * (⌊A*t+θ⌋:ℝ) := by
  have he : (stairs hA hθ hθ' c).trunc t = Finset.range ⌊A*t+θ⌋₊ := by
    ext n
    rw [mem_trunc]
    change ℕ at n
    change ((n:ℝ)+1-θ)/A ≤ t ↔ n ∈ Finset.range ⌊A*t+θ⌋₊
    rw [Finset.mem_range]
    change ((n:ℝ)+1-θ)/A ≤ t ↔ n+1 ≤ ⌊A*t+θ⌋₊
    rw [Nat.le_floor_iff (by positivity),Nat.cast_succ,div_le_iff₀ hA,mul_comm t]
    constructor <;> intro h <;> linarith
  unfold eval
  rw [he]
  change ∑ _i ∈ Finset.range ⌊A*t+θ⌋₊, c = _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,
    ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ A*t+θ),Int.cast_natCast]

end
end Erdos137.Shift.JumpTest
#print axioms Erdos137.Shift.JumpTest.stairs_eval
