import ScalarMainBlock

namespace Erdos137.Scalar.Frame
open Erdos137.Relative NumberField Finset Matrix Real
open scoped Classical
noncomputable section
variable {E M : Type} [Field E] [NumberField E] [Fintype M] [DecidableEq M]

def meanPrefix (E : Type) [Field E] [NumberField E] {n : ℕ} (R : Matrix (Fin n) M ℂ) :
    PrefixSum (InfinitePlace E) M where
  count := Fintype.card (InfinitePlace E)
  point := (Fintype.equivFin _).symm
  coeff _ := (Fintype.card (InfinitePlace E):ℝ)⁻¹
  len _ := n
  row _ := R

omit [Fintype M] [DecidableEq M] in
theorem mean_degree {n : ℕ} (R : Matrix (Fin n) M ℂ) :
    (meanPrefix E R).degree = (n:ℝ) := by
  have hn : (Fintype.card (InfinitePlace E):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ _ : Fin (Fintype.card (InfinitePlace E)),
    (Fintype.card (InfinitePlace E):ℝ)⁻¹ * n) = (n:ℝ)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem mean_eval {n : ℕ} (R : Matrix (Fin n) M ℂ)
    (Q : InfinitePlace E → Matrix M M ℂ) (c : ℝ)
    (h : ∀ v, (R * (Q v)⁻¹ * Rᴴ).det ≠ 0 ∧ prefixLog R (Q v) = c) :
    (meanPrefix E R).Good Q ∧ (meanPrefix E R).eval Q = c := by
  have hn : (Fintype.card (InfinitePlace E):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun i => (h _).1,?_⟩
  change (∑ i : Fin (Fintype.card (InfinitePlace E)), (Fintype.card (InfinitePlace E):ℝ)⁻¹ *
    prefixLog R (Q ((Fintype.equivFin _).symm i))) = c
  simp_rw [fun v => (h v).2]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

variable (n : ℕ) (J : Type) [Fintype J] [DecidableEq J]
  (A : InfinitePlace E → Matrix (Fin 2) (Fin 2) ℂ) (ha : ∀ v, ‖(A v).det‖ = 1)

abbrev Coordinates (n : ℕ) (J : Type) := Fin (n+1) ⊕ J

def blockForm (v : InfinitePlace E) := form (blocks J (mainBlock n (A v)))

def metric (flags : PrefixSum (InfinitePlace E) (Coordinates n J)) : GraphMetric E (Coordinates n J) J where
  main := meanPrefix E (embedMain J (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
  scalar j := meanPrefix E (unitRow J (Fin (n+1)) j)
  flags := flags

include ha in
theorem block_ne (v : InfinitePlace E) : (blockForm n J A v).det ≠ 0 :=
  form_det _ (blocks_det J _ (main_ne n _ (ha v)))

include ha in
theorem metric_fits (flags : PrefixSum (InfinitePlace E) (Coordinates n J))
    (e C : ℝ) (hg : flags.Good (blockForm n J A)) (hd : flags.degree = 0)
    (hf : flags.eval (blockForm n J A) = e*(index n*C)) :
    (metric n J flags).Fits (blockForm n J A) n e C := by
  have hm := mean_eval (embedMain J (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    (blockForm n J A) (gram n) (fun v => by
      have h := main_gram J _ (main_ne n _ (ha v))
      rw [main_det n _ (ha v),Real.log_exp] at h
      exact h)
  refine ⟨hm.1,?_,hm.2,?_,hg,hd,hf⟩
  · simpa only [metric,Nat.cast_add,Nat.cast_one] using
      mean_degree (E:=E) (embedMain J (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
  · intro j
    have hs := mean_eval (unitRow J (Fin (n+1)) j) (blockForm n J A) 0
      (fun v => unit_prefix J _ (main_ne n _ (ha v)) j)
    exact ⟨hs.1,by simpa [metric] using mean_degree (E:=E) (unitRow J (Fin (n+1)) j),hs.2⟩

end
end Erdos137.Scalar.Frame
