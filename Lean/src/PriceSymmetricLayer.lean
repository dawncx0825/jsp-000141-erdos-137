import PriceSymmetricBook
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {β : Type} [Fintype β] [DecidableEq β]
  {s : β → Jets.Slot p K} {k : β → ℕ} {A Y : β → Matrix (Fin 2) (Fin 2) P.R}
  {M : Matrix (Fin 2) (Fin 2) P.R} {t : β}

def symActive (V : Matrix (Fin 2) (Fin 2) P.R) (n h : ℕ) :=
  (rho n V).submatrix (fun i : Active n h => i.val) (fun i : Active n h => i.val)

def symProject (P : Prism p K) (n h : ℕ) : Matrix (Active n h) (Fin (n+1)) P.R :=
  Matrix.of fun i j => if j=i.val then 1 else 0

theorem symProject_entry (V : Matrix (Fin 2) (Fin 2) P.R) (n h : ℕ)
    (i : Active n h) (j : Fin (n+1)) :
    (symActive V n h * symProject P n h) i j = if h < j.val then rho n V i.val j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : h < j.val
  · rw [sum_eq_single (⟨j,hj⟩ : Active n h)]
    · simp [symProject,symActive,hj]
    · intro a _ ha
      simp [symProject,show j ≠ a.val from fun e => ha (Subtype.ext e.symm)]
    simp
  rw [ite_eq_right hj]
  refine sum_eq_zero fun a _ => ?_
  simp [symProject,show j ≠ a.val from fun e => hj (e ▸ a.property)]

theorem SymBook.stage_grade (H : SymBook P s k A Y M t) (n h : ℕ)
    (i : Active n h) (j : Fin (n+1)) :
    P.eta (s t)^(stageDepth k t n h t i.val+1) ∣
      (rho n (A t)*stageMatrix s M t n h) i.val j -
      P.eta (s t)^stageDepth k t n h t i.val * (symActive (Y t) n h * symProject P n h) i j := by
  rw [stageDepth,ite_eq_left rfl,min_eq_left i.property.le,H.stage_entry,symProject_entry]
  by_cases hj : h < j.val
  · rw [ite_eq_left hj,min_eq_left hj.le,pow_add _ (k t * i.val.val) h]
    convert! dvd_zero (P.eta (s t)^(k t * i.val.val + h + 1)) using 1
    ring
  rw [ite_eq_right hj,mul_zero,sub_zero,add_assoc,pow_add,mul_assoc]
  exact mul_dvd_mul_left _ (vanished_column n _ _ h ((P.ker _ _).mp H.zero)
    (not_lt.mp hj) i.property)

omit [DecidableEq β] in
theorem SymBook.stage_layer (H : SymBook P s k A Y M t) (n h : ℕ) :
    P.ev (s t) (symActive (Y t) n h).det =
      (layer n h (P.ev (s t) (Y t 0 0)) (P.ev (s t) (Y t 1 0)) (P.ev (s t) (Y t 1 1))).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [symActive,rho,layer,RingHom.mapMatrix_apply,entry_map,H.zero]

omit [DecidableEq β] in
theorem SymBook.stage_live (H : SymBook P s k A Y M t)
    (ha : P.ev (s t) (Y t 0 0) ≠ 0) (hd : P.ev (s t) (Y t 1 1) ≠ 0) (n h : ℕ) :
    P.ev (s t) (symActive (Y t) n h).det ≠ 0 := by
  rw [H.stage_layer,layer_det]
  exact prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)

end
end Erdos137.Price
#print axioms Erdos137.Price.SymBook.stage_grade
