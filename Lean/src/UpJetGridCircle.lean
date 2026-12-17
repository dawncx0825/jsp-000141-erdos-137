import UpChebRealTiles

namespace Erdos137.PrimeSplit
open Finset Real OAI.NumberTheory.Beal
open scoped Classical
noncomputable section

/-- Pack arbitrary log intervals in one period by translating only downwards.
The leftmost initial point supplies the cut of the circle, so no interval
can cross the right edge. The common log translation is free. -/
theorem circle_pack {ι : Type} [Fintype ι] [Nonempty ι] (p : Nat.Primes)
    (x w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hsep : ∀ i j, ∀ a b : ℝ, x i ≤ a → a < x i + w i → x j ≤ b → b < x j + w j →
      ∀ m : ℤ, a-b = m * log p.val → i = j ∧ m = 0) :
    ∃ shift : ι → ℕ, ∀ c : ℝ, ∃ (B : Band) (C : ι → Band),
      B.hi = (p.val:ℝ)*B.lo ∧ (∀ i, C i ≤ B) ∧
      (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) ∧
      (∀ i, (C i).len = w i) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).lo = exp (c+x i)) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).hi = exp (c+x i+w i)) := by
  let R := log p.val
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hR : 0 < R := log_pos hp
  obtain ⟨j,_,hj⟩ := univ.exists_min_image x univ_nonempty
  let s (i : ι) : ℕ := ⌊(x i - x j)/R⌋₊
  let y (i : ι) := x i - s i * R
  have hpos (i) : 0 ≤ (x i - x j)/R :=
    div_nonneg (sub_nonneg.mpr (hj i (mem_univ _))) hR.le
  have left (i) : x j ≤ y i := by
    have h : (s i:ℝ)*R ≤ x i-x j := (le_div_iff₀ hR).mp (Nat.floor_le (hpos i))
    unfold y
    linarith only [h]
  have right (i) : y i + w i ≤ x j + R := by
    have h : x i - x j < ((s i:ℝ)+1)*R :=
      (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
    unfold y
    by_contra! hcross
    have he := (hsep i j (x j + ((s i:ℝ)+1)*R) (x j)
      (by linarith only [h]) (by linarith only [hcross]) le_rfl
      (lt_add_of_pos_right _ (hw j)) ((s i:ℤ)+1)
      (by change _ = _ * R; push_cast; ring)).2
    omega
  refine ⟨s, fun c => ?_⟩
  let B : Band := ⟨exp (c+x j),exp (c+x j+R),exp_pos _,
    exp_lt_exp.mpr (lt_add_of_pos_right _ hR)⟩
  let C : ι → Band := fun i => ⟨exp (c+y i),exp (c+y i+w i),exp_pos _,
    exp_lt_exp.mpr (lt_add_of_pos_right _ (hw i))⟩
  have unit (i) : (p.val:ℝ)^(s i) = exp (s i * R) := by
    rw [← exp_log (show 0 < (p.val:ℝ)^(s i) by positivity),log_pow]
  refine ⟨B,C,?_,?_,?_,?_,?_,?_⟩
  · change exp (c+x j+log p.val) = (p.val:ℝ)*exp (c+x j)
    rw [exp_add,exp_log (zero_lt_one.trans hp),mul_comm]
  · intro i
    apply Band.le_iff.mpr
    change exp (c+x j) ≤ exp (c+y i) ∧ exp (c+y i+w i) ≤ exp (c+x j+R)
    exact ⟨exp_le_exp.mpr (by linarith only [left i]),
      exp_le_exp.mpr (by linarith only [right i])⟩
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have read (l : ι) (hl : z ∈ C l) :
        x l ≤ log z - c + s l*R ∧ log z - c + s l*R < x l + w l := by
      change exp (c+y l) ≤ z ∧ z < exp (c+y l+w l) at hl
      have hpz := (exp_pos _).trans_le hl.1
      rw [← log_le_log_iff (exp_pos _) hpz,← log_lt_log_iff hpz (exp_pos _),
        log_exp,log_exp] at hl
      unfold y at hl
      constructor <;> linarith only [hl.1,hl.2]
    exact hik (hsep i k _ _ (read i hz).1 (read i hz).2 (read k hz').1 (read k hz').2
      ((s i:ℤ)-s k) (by change _ = _ * R; push_cast; ring)).1
  · intro i
    rw [Band.len_eq]
    change log (exp (c+y i+w i)) - log (exp (c+y i)) = _
    rw [log_exp,log_exp,add_sub_cancel_left]
  · intro i
    change (p.val:ℝ)^(s i)*exp (c+y i) = _
    rw [unit,← exp_add]
    unfold y
    congr 1
    ring
  intro i
  change (p.val:ℝ)^(s i)*exp (c+y i+w i) = _
  rw [unit,← exp_add]
  unfold y
  congr 1
  ring

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.circle_pack
