import PriceSymmetricQuote
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {s : Slot p K} {k : ℕ} {a b y : P.R}

theorem eta_of_mul (hy : P.ev s y ≠ 0) (h : P.eta s^k ∣ y*a) :
    P.eta s^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hu := (P.ker s _).mpr ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    rw [map_mul] at hu
    obtain ⟨z,rfl⟩ := (P.ker _ _).mp ((mul_eq_zero.mp hu).resolve_left hy)
    rw [pow_succ',mul_left_comm] at h
    obtain ⟨w,hw⟩ := h
    rw [mul_assoc] at hw
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨w,(mul_cancel_left_mem_nonZeroDivisors
      (P.eta_regular s)).mp hw⟩)

theorem eta_lead (h : P.eta s^(k+1) ∣ y*(P.eta s^k*a) - P.eta s^k*b) :
    P.ev s y * P.ev s a = P.ev s b := by
  rw [mul_left_comm,← mul_sub,pow_succ] at h
  obtain ⟨z,hz⟩ := h
  rw [mul_assoc] at hz
  rw [← map_mul,← sub_eq_zero,← map_sub]
  exact (P.ker ..).mpr ⟨z,(mul_cancel_left_mem_nonZeroDivisors
    (pow_mem (P.eta_regular s) k)).mp hz⟩

variable {β : Type} [Fintype β] {f : β → Slot p K} {d : β → ℕ}
  {A : β → Matrix (Fin 2) (Fin 2) P.R} {M : Matrix (Fin 2) (Fin 2) P.R} {t : β}

theorem divided_book (hl : ∀ l, P.ev (f l) (A l).det ≠ 0)
    (hd : M.det = ∏ l, P.eta (f l)^d l)
    (hk : ∀ l i, P.eta (f l)^d l ∣ (A l * M) 0 i)
    {u v : P.R} (hy : P.ev (f t) y ≠ 0)
    (h₀ : P.eta (f t)^(d t+1) ∣ y*(A t * M) 0 0 - P.eta (f t)^d t*u)
    (h₁ : P.eta (f t)^(d t+1) ∣ y*(A t * M) 0 1 - P.eta (f t)^d t*v)
    (hv : P.ev (f t) v = 0) :
    ∃ Y, SymBook P f d A Y M t ∧ P.ev (f t) y * P.ev (f t) (Y t 0 0) = P.ev (f t) u := by
  choose z hz using hk
  let Y (l : β) := !![z l 0,z l 1;(A l*M) 1 0,(A l*M) 1 1]
  rw [hz] at h₀ h₁
  refine ⟨Y,⟨hl,hd,?_,?_⟩,eta_lead h₀⟩
  · intro l
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,Matrix.mul_apply,Fin.sum_univ_two] <;>
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using hz l _
  exact (mul_eq_zero.mp ((eta_lead h₁).trans hv)).resolve_left hy
end
end Erdos137.Price
#print axioms Erdos137.Price.divided_book
