import PriceDepthBook
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Matrix Finset
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (s : β → Jets.Slot p K)

set_option maxHeartbeats 900000 in
theorem depth_exists (d : β → α → ℕ) (R : β → Matrix α α P.R)
    (hs : Function.Injective s) (hr : ∀ t, P.ev (s t) (R t).det ≠ 0) :
    ∃ M : Matrix α α P.R, DepthBook P s d R M := by
  by_cases hh : ∀ t i, d t i = 0
  · exact ⟨1,hr,by simp [depthProd,hh],by simp [hh]⟩
  push Not at hh
  obtain ⟨t,i,h₀⟩ := hh
  have hi := Nat.pos_of_ne_zero h₀
  obtain ⟨k,U,W,_,hu,_,_,hW,_,hw⟩ := row_step P (s t) (R t) 0 i (hr t)
    (fun j => by simp)
  let J := U * cutAxis P (s t) k
  let S (l) := if l=t then W else R l * J
  have hm : J.det = P.eta (s t) := by rw [det_mul,hu,one_mul,cutAxis_det]
  have hl (l) : P.ev (s l) (S l).det ≠ 0 := by
    by_cases he : l=t
    · simpa [he,S,hw] using hr t
    rw [show S l = _ from ite_eq_right he,det_mul,hm,map_mul]
    exact mul_ne_zero (hr l) (P.ev_eta_ne (fun e => he (hs e)))
  obtain ⟨N,hN⟩ := depth_exists (dropDepth d t i) S hs hl
  refine ⟨J*N,hr,?_,?_⟩
  · rw [det_mul,hm,hN.det,(depth_remove P s d t i hi).2]
  intro l j q
  have hd := hN.zeros l j q
  rw [← Matrix.mul_assoc]
  by_cases ht : l=t
  · subst l
    rw [show R t * J = _ from hW,Matrix.mul_assoc,cutAxis,diagonal_mul]
    by_cases hj : j=i
    · subst j
      simp only [S,dropDepth,ite_true,and_self] at hd
      rw [ite_eq_left rfl,show d t i = d t i - 1 + 1 by omega,pow_succ']
      exact mul_dvd_mul_left _ hd
    rw [ite_eq_right hj,one_mul]
    simpa [S,dropDepth,hj] using hd
  simpa [S,ht,dropDepth] using hd
termination_by depthSum d
decreasing_by
  have := (depth_remove P s d t i hi).1
  omega

end
end Erdos137.Price
#print axioms Erdos137.Price.depth_exists
