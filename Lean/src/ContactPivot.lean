import ContactPrism

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets IsUltrametricDist
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  (P : Prism p F) (i : Slot p F)

/-- Extra property available for actual Fontaine prisms. -/
def ComparableTeich : Prop :=
  ∀ (i : Slot p F) (x y : P.R), P.isTeich x → P.isTeich y →
    ‖P.ev i y‖ ≤ ‖P.ev i x‖ → x ∣ y

def rowNorm (U V : P.R) := max ‖P.ev i U‖ ‖P.ev i V‖

def jetRow (U V Z a b : P.R) := U*a + (V+P.eta i*Z)*b

theorem first_row (U V Z a b : P.R) :
    ‖P.ev i (jetRow P i U V Z a b)‖ ≤ rowNorm P i U V := by
  simp only [jetRow,map_add,map_mul,P.ev_eta_self,zero_mul,add_zero]
  apply (norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul]
  exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..))
    (mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..))

private lemma quotient_bound (X y q : P.R) (hx : P.ev i X ≠ 0)
    (he : X*y = P.eta i*q) : ‖P.ev i q‖ ≤ ‖P.ev i X‖ := by
  have hz := congrArg (P.ev i) he
  simp only [map_mul,P.ev_eta_self,zero_mul] at hz
  obtain ⟨t,ht⟩ := (P.ker i y).mp ((mul_eq_zero.mp hz).resolve_left hx)
  have hq : q = X*t := by
    apply (mul_cancel_left_mem_nonZeroDivisors (P.eta_regular i)).mp
    rw [← he,ht]
    ring
  rw [hq,map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

private lemma linear_bound (hc : ComparableTeich P) (U V a b q : P.R)
    (hU : P.isTeich U) (hV : P.isTeich V) (hne : P.ev i U ≠ 0)
    (he : U*a + V*b = P.eta i*q) : ‖P.ev i q‖ ≤ rowNorm P i U V := by
  rcases le_total ‖P.ev i V‖ ‖P.ev i U‖ with h|h
  · have hm := le_max_left ‖P.ev i U‖ ‖P.ev i V‖
    obtain ⟨d,hd⟩ := hc i U V hU hV h
    refine le_trans (quotient_bound P i U (a+d*b) q hne ?_) hm
    rw [← he,hd]
    ring
  · have hm := le_max_right ‖P.ev i U‖ ‖P.ev i V‖
    have hn := norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_le h)
    obtain ⟨d,hd⟩ := hc i V U hV hU h
    refine le_trans (quotient_bound P i V (d*a+b) q hn ?_) hm
    rw [← he,hd]
    ring

/-- The second pivot is bounded on the entire first kernel, for either
choice of pivot column. In particular the derivative costs only one factor U. -/
theorem second_row (hc : ComparableTeich P) (U V Z a b q : P.R)
    (hU : P.isTeich U) (hV : P.isTeich V) (hne : P.ev i U ≠ 0)
    (he : jetRow P i U V Z a b = P.eta i*q) :
    rowNorm P i U V * ‖P.ev i q‖ ≤
      max (rowNorm P i U V ^ 2) (‖P.ev i U‖ * ‖P.ev i Z‖) := by
  have hm : 0 ≤ rowNorm P i U V := le_max_of_le_left (norm_nonneg _)
  have hl := linear_bound P i hc U V a b (q-Z*b) hU hV hne (by
    unfold jetRow at he
    linear_combination he)
  have hz := congrArg (P.ev i) he
  simp only [jetRow,map_add,map_mul,P.ev_eta_self,zero_mul,add_zero] at hz
  have hb : rowNorm P i U V * ‖P.ev i b‖ ≤ ‖P.ev i U‖ := by
    unfold rowNorm
    rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
    refine max_le (mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)) ?_
    rw [← norm_mul, eq_neg_of_add_eq_zero_right hz,norm_neg,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)
  have hq : ‖P.ev i q‖ ≤ max ‖P.ev i (q-Z*b)‖ ‖P.ev i (Z*b)‖ := by
    simpa only [← map_add,sub_add_cancel] using
      norm_add_le_max (P.ev i (q-Z*b)) (P.ev i (Z*b))
  apply (mul_le_mul_of_nonneg_left hq hm).trans
  rw [mul_max_of_nonneg _ _ hm,sq,map_mul,norm_mul,mul_left_comm _ ‖P.ev i Z‖,
    mul_comm ‖P.ev i U‖]
  exact max_le_max (mul_le_mul_of_nonneg_left hl hm)
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end
end Erdos137.Relative
#print axioms Erdos137.Relative.second_row
