import ShiftPrescription

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair
open scoped Classical
noncomputable section
variable {X M : ℕ}

def point (z : Bool × Cell X) := if z.1 then left z.2 else right z.2
def coeff (v : Cell X → ℝ) (z : Bool × Cell X) := if z.1 then v z.2 else -v z.2

lemma point_pos (z : Bool × Cell X) : 0 < point z := by
  have h := bounds z.2
  unfold point
  split <;> linarith [h.1,h.2.1]

def fixed (v : Cell X → ℝ) := JumpTest.ofFinite point (coeff v) point_pos

lemma fixed_eval (v : Cell X → ℝ) {u : ℝ} (hu : 0 < u) :
    (fixed v).eval u = ∑ s, if inside s u then v s else 0 := by
  rw [fixed,JumpTest.ofFinite_eval,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h := (bounds s).2.1
  simp only [point,coeff,Bool.false_eq_true,ite_false,ite_true,inside_range _ hu]
  split_ifs <;> first | ring1 | exfalso; grind

theorem fixed_inside (v : Cell X → ℝ) {u : ℝ} (hu : 1 ≤ u) (hx : u < X)
    (s : Cell X) (hs : inside s u) : (fixed v).eval u = v s := by
  rw [fixed_eval _ (zero_lt_one.trans_le hu),sum_eq_single s]
  · exact ite_eq_left hs
  · exact fun z _ hn => ite_eq_right fun h =>
      hn ((inside_unique hu hx _ h).trans (inside_unique hu hx _ hs).symm)
  simp

theorem fixed_outside (v : Cell X → ℝ) {u : ℝ} (hu : 0 < u) (h : u < 1 ∨ (X:ℝ) ≤ u) :
    (fixed v).eval u = 0 := by
  rw [fixed_eval _ hu]
  refine sum_eq_zero fun s _ => ite_eq_right fun hs => ?_
  obtain ⟨h1,h2⟩ := (inside_range s hu).mp hs
  obtain ⟨hl,_,hr⟩ := bounds s
  rcases h with hh|hh <;> linarith

def coreProbe (v : ℕ → Cell X → ℝ) : Probe M where
  J j := fixed (v j)
  zero j _ _ hu h := fixed_outside _ hu (.inl h)
  bound j _ := by
    refine ⟨∑ s, |v j s|,fun u hu => ?_⟩
    rw [fixed_eval _ hu]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro s _
    split <;> simp

theorem fixed_bill (hm : M.Prime) (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ)
    (v : ℕ → Cell X → ℝ) : Balanced (bill hm h f (coreProbe v)) :=
  bill_balanced hm h f _

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.fixed_inside
#print axioms Erdos137.Shift.Band.fixed_outside
#print axioms Erdos137.Shift.Band.fixed_bill
