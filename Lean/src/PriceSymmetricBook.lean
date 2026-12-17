import PriceDeckCharge
import ScalarDet
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {β : Type} [Fintype β] [DecidableEq β]
  (s : β → Jets.Slot p K) (k : β → ℕ) (A Y : β → Matrix (Fin 2) (Fin 2) P.R)
  (M : Matrix (Fin 2) (Fin 2) P.R) (t : β)

structure SymBook (P : Prism p K) {β : Type} [Fintype β]
    (s : β → Jets.Slot p K) (k : β → ℕ)
    (A Y : β → Matrix (Fin 2) (Fin 2) P.R)
    (M : Matrix (Fin 2) (Fin 2) P.R) (t : β) : Prop where
  live : ∀ l, P.ev (s l) (A l).det ≠ 0
  det : M.det = ∏ l, P.eta (s l)^k l
  atRow : ∀ l, A l*M = !![P.eta (s l)^k l,0;0,1] * Y l
  zero : P.ev (s t) (Y t 0 1) = 0

def stageDepth (n h : ℕ) (l : β) (i : Fin (n+1)) :=
  k l * i.val + if l=t then min h i.val else 0

def stageMatrix (n h : ℕ) :=
  rho n M * diagonal (fun i : Fin (n+1) => P.eta (s t) ^ min h i.val)

variable {s k A Y M t}

theorem SymBook.stage_entry (H : SymBook P s k A Y M t) (n h : ℕ) (l : β)
    (i j : Fin (n+1)) :
    (rho n (A l) * stageMatrix s M t n h) i j =
      P.eta (s l)^(k l*i.val) * rho n (Y l) i j * P.eta (s t)^min h j.val := by
  rw [stageMatrix,← Matrix.mul_assoc,← rho_mul,H.atRow,rho_mul,rho_diagonal,mul_diagonal,
    diagonal_mul,one_pow,mul_one,pow_mul]

theorem SymBook.stage_det (H : SymBook P s k A Y M t) (n h : ℕ) :
    (stageMatrix s M t n h).det = depthProd P s (stageDepth k t n h) := by
  have he : (∑ i : Fin (n+1), i.val) = n*(n+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]
  rw [stageMatrix,det_mul,det_diagonal,rho_det,H.det,← prod_pow,depthProd]
  simp only [stageDepth,pow_add,prod_mul_distrib,pow_mul,prod_pow_eq_pow_sum,he]
  congr 1
  rw [prod_eq_single t]
  · simp
  · intro l _ hl; simp [hl]
  simp

theorem SymBook.stage (H : SymBook P s k A Y M t) (n h : ℕ) :
    DepthBook P s (stageDepth k t n h) (fun l => rho n (A l)) (stageMatrix s M t n h) := by
  refine ⟨fun l => ?_,H.stage_det n h,?_⟩
  · rw [rho_det,map_pow];exact pow_ne_zero _ (H.live l)
  intro l i j
  rw [H.stage_entry,stageDepth,pow_add,mul_assoc]
  refine mul_dvd_mul_left _ ?_
  by_cases hl : l=t
  · subst l
    rw [ite_eq_left rfl]
    refine (pow_dvd_pow _ (show min h i.val ≤ i.val-j.val+min h j.val by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (entry_dvd n i.val j.val ((P.ker _ _).mp H.zero)) dvd_rfl
  rw [ite_eq_right hl,pow_zero]
  exact one_dvd _

end
end Erdos137.Price
#print axioms Erdos137.Price.SymBook.stage
