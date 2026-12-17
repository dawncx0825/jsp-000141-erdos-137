import JSP300.ArchRootMetric

namespace Erdos364.ArchRoot
open Polynomial Finset Real Erdos364.Score
noncomputable section

variable {ι : Type*} [Fintype ι] {t : ι → ℂ} {n : ℕ} {I : ℂ}

/-- Cancellation against the unused roots bounds the error also in degrees 9 to 11. -/
theorem complement_bound [Nonempty ι] (hn : 1 < n) (hi : I^2 = -1)
    (ht : Function.Injective t) (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) :
    ‖frameOff t‖ ≤ (2/(Fintype.card ι:ℝ)) * ((12-(Fintype.card ι:ℝ))*exp (-2*h n)) := by
  classical
  let p : ℂ[X] := X^12-1-C (2*I*n)*X^6
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    norm_num [p] at h0
  let T := p.roots.toFinset
  let s := univ.image t
  have hm (x : ℂ) : x ∈ T ↔ x^12-1 = 2*I*n*x^6 := by
    simp only [T,Multiset.mem_toFinset,mem_roots hp,IsRoot,p,eval_sub,eval_pow,
      eval_X,eval_one,eval_mul,eval_C,sub_eq_zero]
  have hT : T.card ≤ 12 := by
    apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' p).trans
    unfold p
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_sub_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hs : s ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hm _).mpr (he i)
  have hc : s.card = Fintype.card ι := by
    rw [show s = univ.image t from rfl,card_image_of_injective _ ht,card_univ]
  have neg (x : ℂ) (hx : x ∈ T) : -x ∈ T := by
    rw [hm,show (-x)^12=x^12 by ring,show (-x)^6=x^6 by ring]
    exact (hm _).mp hx
  have hsum : (∑ x ∈ T, off x) = -(∑ x ∈ T, off x) := by
    rw [← sum_neg_distrib]
    apply sum_bij' (fun x _ => -x) (fun x _ => -x) neg neg (fun x _ => neg_neg x)
      (fun x _ => neg_neg x)
    intro x _
    simp [off,neg_div]
  have hzero : (∑ x ∈ T, off x) = 0 := by
    have H : (2:ℂ) * (∑ x ∈ T, off x) = 0 := by
      rw [two_mul,← sub_neg_eq_add,← hsum,sub_self]
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have hdiff := sum_sdiff hs (f:=off)
  rw [hzero] at hdiff
  unfold s at hdiff
  rw [sum_image ht.injOn] at hdiff
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [frameOff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    eq_neg_of_add_eq_zero_right hdiff,norm_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun x hx => off_bound hn hi ((hm x).mp (mem_sdiff.mp hx).1))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hc]
  exact sub_le_sub (by exact_mod_cast hT) le_rfl

end
end Erdos364.ArchRoot
