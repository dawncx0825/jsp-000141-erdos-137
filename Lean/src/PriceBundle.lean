import PriceProjection
import PriceArch

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Erdos137.Shift.Pair Erdos137.Relative.Joint
open scoped Classical ComplexConjugate
noncomputable section

variable {E : Type} [Field E] [NumberField E] (J : Pieces E) {κ a X : ℝ}

def Fits (κ a X : ℝ) :=
  ∀ i, a ≤ (J.band i).lo/κ ∧ (J.band i).hi/κ ≤ X

def atLabel (w : Fin J.N → ℝ) (g : Gal(E/ℚ)) (i : Fin J.N) :=
  if J.label i = g then w i else 0

def point (κ : ℝ) (z : Bool × Fin J.N) :=
  if z.1 then (J.band z.2).lo/κ else (J.band z.2).hi/κ

def coeff (w : Fin J.N → ℝ) (g : Gal(E/ℚ)) (z : Bool × Fin J.N) :=
  if z.1 then atLabel J w g z.2 else -atLabel J w g z.2

theorem point_pos (hk : 0 < κ) (z : Bool × Fin J.N) : 0 < point J κ z := by
  unfold point
  split
  · exact div_pos (J.band z.2).pos hk
  · exact div_pos ((J.band z.2).pos.trans (J.band z.2).lt) hk

def bundle (hk : 0 < κ) (w : Fin J.N → ℝ) : Actual E :=
  fun g => JumpTest.ofFinite (point J κ) (coeff J w g) (point_pos J hk)

theorem bundle_eval (hk : 0 < κ) (w : Fin J.N → ℝ) (g : Gal(E/ℚ)) (u : ℝ) :
    (bundle J hk w g).eval u = ∑ i,
      if (J.band i).lo/κ ≤ u ∧ u < (J.band i).hi/κ then atLabel J w g i else 0 := by
  rw [bundle,JumpTest.ofFinite_eval,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := div_lt_div_of_pos_right (J.band i).lt hk
  simp only [point,coeff,ite_true,Bool.false_eq_true,ite_false]
  by_cases h : (J.band i).hi/κ ≤ u
  · simp only [hi.le.trans h,h,not_lt.mpr h,ite_true,and_false,ite_false,add_neg_cancel]
  · simp only [lt_of_not_ge h,h,ite_false,add_zero,and_true]

theorem bundle_ends (hk : 0 < κ) (hf : Fits J κ a X) (w : Fin J.N → ℝ) (g : Gal(E/ℚ))
    (f : ℝ → ℝ) :
    (bundle J hk w g).ends a X f = ∑ i, atLabel J w g i * (f (J.p κ i) - f (J.q κ i)) := by
  have he : (bundle J hk w g).trunc X = (univ : Finset (Bool × Fin J.N)) := by
    refine eq_univ_of_forall (α:=Bool × Fin J.N) fun z =>
      ((bundle J hk w g).mem_trunc (i:=z)).mpr ?_
    change point J κ z ≤ X
    unfold point
    split
    · exact (div_lt_div_of_pos_right (J.band z.2).lt hk).le.trans (hf _).2
    · exact (hf _).2
  rw [JumpTest.ends,he]
  change (∑ z : Bool × Fin J.N, coeff J w g z * (f (max a (point J κ z))⁻¹ - f X⁻¹)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := div_lt_div_of_pos_right (J.band i).lt hk
  simp only [point,coeff,ite_true,Bool.false_eq_true,ite_false,max_eq_right (hf i).1,
    max_eq_right ((hf i).1.trans hi.le),inv_div,Pieces.p,Pieces.q]
  ring

theorem kernel_bundle (hk : 0 < κ) (hf : Fits J κ a X) (w v : Fin J.N → ℝ)
    (K : ℝ → ℝ → ℝ) (g h : Gal(E/ℚ)) :
    kernel a X K (bundle J hk w g) (bundle J hk v h) =
      ∑ i, ∑ j, atLabel J w g i * atLabel J v h j *
        rect K (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j) := by
  rw [kernel,bundle_ends J hk hf]
  refine sum_congr rfl fun i _ => ?_
  rw [bundle_ends J hk hf,bundle_ends J hk hf,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold rect
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.kernel_bundle
