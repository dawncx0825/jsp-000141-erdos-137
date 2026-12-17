import ShiftBilin

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
noncomputable section

theorem test_int (J : JumpTest) (n : ℕ) {a X : ℝ} (_ha : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => J.eval (u/n)) volume a X := by
  have hm : Measurable (fun u : ℝ => J.eval (u/n)) := J.measurable.comp (by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  refine (integrableOn_const measure_Ioc_lt_top.ne
    (C:=∑ i ∈ J.trunc (X/n), |J.coeff i|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have ht := div_le_div_of_nonneg_right hu.2 (Nat.cast_nonneg n)
  rw [norm_eq_abs,J.eval_eq ht]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  split <;> simp

theorem down_eval (J T : JumpTest) (n : ℕ) {a X : ℝ} (ha : 0 < a) (hx : a ≤ X) :
    Eval a X (down J.eval T.eval n) (contact a X J.eval T.eval n) :=
  ⟨J.int_weighted ha hx (test_int T n ha hx),rfl⟩

variable {ι : Type*}
structure Expansion (s : Finset ι) (c : ι → ℝ) (F : Rows) (q : ι → Rows) : Prop where
  val : ∀ j u, (F j).eval u = ∑ i ∈ s, c i * (q i j).eval u
  ends : ∀ j a X f, (F j).ends a X f = ∑ i ∈ s, c i * (q i j).ends a X f

def Comb (s : Finset ι) (c : ι → ℝ) (v : ℝ) (q : ι → ℝ) := v = ∑ i ∈ s, c i * q i

variable {s : Finset ι} {c : ι → ℝ} {F : Rows} {q : ι → Rows} {a X : ℝ}
namespace Comb
variable {v z : ℝ} {p r : ι → ℝ}

lemma add (hv : Comb s c v p) (hz : Comb s c z r) :
    Comb s c (v+z) (fun i => p i + r i) := by
  simp only [Comb,mul_add,sum_add_distrib] at *
  rw [hv,hz]

lemma sub (hv : Comb s c v p) (hz : Comb s c z r) :
    Comb s c (v-z) (fun i => p i - r i) := by
  simp only [Comb,mul_sub,sum_sub_distrib] at *
  rw [hv,hz]

lemma left (hv : Comb s c v p) (d : ℝ) : Comb s c (d*v) (fun i => d*p i) := by
  unfold Comb at *
  rw [hv,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma right (hv : Comb s c v p) (d : ℝ) : Comb s c (v*d) (fun i => p i*d) := by
  unfold Comb at *
  rw [hv,sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

lemma div (hv : Comb s c v p) (d : ℝ) : Comb s c (v/d) (fun i => p i/d) := by
  simpa only [div_eq_mul_inv] using hv.right d⁻¹

lemma sum {β : Type*} (t : Finset β) {v : β → ℝ} {p : ι → β → ℝ}
    (h : ∀ j ∈ t, Comb s c (v j) (fun i => p i j)) :
    Comb s c (∑ j ∈ t, v j) (fun i => ∑ j ∈ t, p i j) := by
  unfold Comb
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl h

lemma integral {f : ℝ → ℝ} {g : ι → ℝ → ℝ} (hv : Eval a X f v)
    (hp : ∀ i, Eval a X (g i) (p i)) (he : ∀ u, Comb s c (f u) (fun i => g i u)) :
    Comb s c v p := by
  have h (i : ι) (_ : i ∈ s) := (hp i).int.const_mul (c i)
  unfold Comb
  simp_rw [← hv.val,← (hp _).val,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum h]
  exact intervalIntegral.integral_congr (fun u _ => he u)

end Comb

namespace Expansion
variable (h : Expansion s c F q)
include h

theorem contact_left (ha : 0 < a) (hx : a ≤ X) (j : ℕ) (T : JumpTest) (n : ℕ) :
    Comb s c (contact a X (F j).eval T.eval n)
      (fun i => contact a X (q i j).eval T.eval n) :=
  Comb.integral (down_eval (F j) T n ha hx) (fun i => down_eval (q i j) T n ha hx)
    fun u => ((Comb.right (show Comb s c ((F j).eval u) (fun i => (q i j).eval u)
      from h.val j u) (T.eval (u/n))).div (u^2))

theorem contact_right (ha : 0 < a) (hx : a ≤ X) (j : ℕ) (T : JumpTest) (n : ℕ) :
    Comb s c (contact a X T.eval (F j).eval n)
      (fun i => contact a X T.eval (q i j).eval n) :=
  Comb.integral (down_eval T (F j) n ha hx) (fun i => down_eval T (q i j) n ha hx)
    fun u => ((Comb.left (show Comb s c ((F j).eval (u/n)) (fun i => (q i j).eval (u/n))
      from h.val j (u/n)) (T.eval u)).div (u^2))

end Expansion
end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.Expansion.contact_left
