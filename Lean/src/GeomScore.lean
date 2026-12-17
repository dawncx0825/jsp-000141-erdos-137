import OAI.NumberTheory.Beal.Gauss.Monomial
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/- Lower bounds for every monomial score of a polynomial. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal.Gauss Finset MvPolynomial
variable {α A : Type} [Fintype α] [CommRing A] {w : α → ℝ} {s t : ℝ}
    {P Q : MvPolynomial α A}

def High (w : α → ℝ) (s : ℝ) (P : MvPolynomial α A) : Prop :=
  ∀ d ∈ P.support, s ≤ wt d w

namespace High

theorem formula (d : α →₀ ℕ) : wt d w = ∑ j, (d j : ℝ) * w j :=
  Finsupp.sum_fintype d (fun i a => (a : ℝ) * w i) (by simp)

omit [Fintype α] in
theorem zero : High w s (0 : MvPolynomial α A) := by simp [High]

omit [Fintype α] in
theorem weaken (h : High w s P) (h' : t ≤ s) : High w t P :=
  fun _ hd => h'.trans (h _ hd)

omit [Fintype α] in
theorem var (i : α) : High w (w i) (X i : MvPolynomial α A) := by
  intro d hd
  rw [eq_single_of_mem_support_X hd]
  simp [wt]

theorem generic (hw : ∀ i, 0 ≤ w i) (P : MvPolynomial α A) : High w 0 P := by
  intro d _
  rw [formula]
  exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)

omit [Fintype α] in
theorem add (h : High w s P) (k : High w s Q) : High w s (P+Q) :=
  fun d hd => (mem_support_add hd).elim (h d) (k d)

omit [Fintype α] in
theorem neg (h : High w s P) : High w s (-P) := by
  intro d hd
  exact h d (by simpa using hd)

omit [Fintype α] in
theorem sub (h : High w s P) (k : High w s Q) : High w s (P-Q) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : High w s P) (k : High w t Q) : High w (s+t) (P*Q) := by
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := mem_support_mul hd
  refine (add_le_add (h e he) (k f hf)).trans_eq ?_
  simp [formula, add_mul, sum_add_distrib]

omit [Fintype α] in
theorem const (a : A) : High w 0 (C a) := by
  intro d hd
  rw [eq_zero_of_mem_support_C hd]
  simp [wt]

theorem left (a : A) (h : High w s P) : High w s (C a * P) := by
  simpa using (const a).mul h

theorem right (a : A) (h : High w s P) : High w s (P * C a) := by
  simpa using h.mul (const a)

omit [Fintype α] in
theorem sum {J : Type} {d : Finset J} {f : J → MvPolynomial α A}
    (h : ∀ i ∈ d, High w s (f i)) : High w s (∑ i ∈ d, f i) := by
  intro e he
  obtain ⟨i,hi,hm⟩ := mem_support_sum he
  exact h _ hi _ hm

end High
end Erdos137.Relative
#print axioms Erdos137.Relative.High.mul
