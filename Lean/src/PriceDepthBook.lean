import PriceRowPivot
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Matrix Finset
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (s : β → Jets.Slot p K) (d : β → α → ℕ)

def depthSum := ∑ t, ∑ j, d t j

def depthProd := ∏ t, ∏ j, P.eta (s t) ^ d t j

def dropDepth (t : β) (i : α) (l : β) (j : α) :=
  if l=t ∧ j=i then d l j - 1 else d l j

omit [Fintype α] [Fintype β] in
theorem dropDepth_le (t : β) (i : α) (l : β) (j : α) :
    dropDepth d t i l j ≤ d l j := by unfold dropDepth; split <;> omega

theorem depth_remove (t : β) (i : α) (h : 0 < d t i) :
    depthSum d = depthSum (dropDepth d t i) + 1 ∧
    depthProd P s d = P.eta (s t) * depthProd P s (dropDepth d t i) := by
  have he (l) (j) : d l j = (if l=t ∧ j=i then 1 else 0) + dropDepth d t i l j := by
    unfold dropDepth
    by_cases h₀ : l=t ∧ j=i
    · rw [ite_eq_left h₀,ite_eq_left h₀,h₀.1,h₀.2]; omega
    simp [h₀]
  constructor
  · unfold depthSum
    conv_lhs => enter [2,l,2,j]; rw [he l j]
    simp only [sum_add_distrib,ite_and]
    simp [sum_ite,add_comm]
  · unfold depthProd
    conv_lhs => enter [2,l,2,j]; rw [he l j,pow_add]
    simp only [prod_mul_distrib,ite_and]
    simp [ite_pow,apply_ite]

structure DepthBook (R : β → Matrix α α P.R) (M : Matrix α α P.R) : Prop where
  live : ∀ l, P.ev (s l) (R l).det ≠ 0
  det : M.det = depthProd P s d
  zeros : ∀ l j k, P.eta (s l)^d l j ∣ (R l*M) j k

variable {R : β → Matrix α α P.R} {M : Matrix α α P.R}

theorem depth_step (hs : Function.Injective s) (h : DepthBook P s d R M)
    (t : β) (i : α) (hi : 0 < d t i) :
    ∃ (k : α) (U N : Matrix α α P.R) (S : β → Matrix α α P.R),
      let J := U * cutAxis P (s t) k
      U.det = 1 ∧ P.ev (s t) (R t i k) ≠ 0 ∧
      (∀ j, P.ev (s t) ((R t*U) i j) = if j=k then P.ev (s t) (R t i k) else 0) ∧
      M = J*N ∧ (R t * J = cutAxis P (s t) i * S t) ∧
      (∀ l, l ≠ t → S l = R l * J) ∧ DepthBook P s (dropDepth d t i) S N := by
  obtain ⟨k,U,W,N,hu,hk,he,hW,hN,hw⟩ := row_step P (s t) (R t) M i (h.live t)
    (fun j => (dvd_pow_self _ hi.ne').trans (h.zeros t i j))
  let J := U * cutAxis P (s t) k
  let S (l) := if l=t then W else R l * J
  have hw' : S t = W := ite_eq_left rfl
  have hm : J.det = P.eta (s t) := by rw [det_mul,hu,one_mul,cutAxis_det]
  refine ⟨k,U,N,S,hu,hk,he,hN,by rw [hw'];exact hW,
    fun l hl => ite_eq_right hl,?_,?_,?_⟩
  · intro l
    by_cases hl : l=t
    · rw [hl,hw',hw]; exact h.live t
    rw [show S l = _ from ite_eq_right hl,det_mul,hm,map_mul]
    exact mul_ne_zero (h.live l) (P.ev_eta_ne (fun e => hl (hs e)))
  · have hh := h.det
    rw [hN,det_mul,hm,(depth_remove P s d t i hi).2] at hh
    exact (mul_cancel_left_mem_nonZeroDivisors (P.eta_regular (s t))).mp hh
  · intro l j q
    have hh := h.zeros l j q
    rw [hN,← Matrix.mul_assoc] at hh
    by_cases hl : l=t
    · subst l
      rw [hW,Matrix.mul_assoc,cutAxis,diagonal_mul] at hh
      rw [hw',dropDepth]
      by_cases hj : j=i
      · subst j
        rw [ite_eq_left ⟨rfl,rfl⟩]
        rw [ite_eq_left rfl,show d t i = d t i - 1 + 1 by omega,pow_succ'] at hh
        obtain ⟨x,hx⟩ := hh
        rw [mul_assoc] at hx
        exact ⟨x,(mul_cancel_left_mem_nonZeroDivisors (P.eta_regular (s t))).mp hx⟩
      rw [ite_eq_right hj,one_mul] at hh
      simpa [hj] using hh
    simpa [S,J,dropDepth,hl] using hh
end
end Erdos137.Price
#print axioms Erdos137.Price.depth_step
