import GeomTariffTest
import OAI.NumberTheory.Beal.Weighted

/- Exact denominator corrections in relative band units. The width of
   the absolute band is multiplied by κ, hence the relative width here. -/
noncomputable section
namespace Erdos137.Relative.Joint.Rows
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Real Weighted
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {κ : ℝ} (Y : Rows E A)

def weight (i : Fin Y.count) := (Y.W i).cut.I.mass * (Y.D i).width

def finiteDebt (v : FinPlace E) :=
  ∑ i, Y.weight i * (-log (v.abv (Y.W i).d))

def archDebt :=
  ∑ i, Y.weight i * (𝔼 σ : E →+* ℂ, log ‖σ (Y.W i).d‖)

theorem cancel (hk : 0 < κ) {V : Finset (FinPlace E)} (h : (Y.test hk).Covered V) :
    ∑ v ∈ V, v.place.weight * Y.finiteDebt v = Y.archDebt := by
  have H : Total Y.finiteDebt Y.archDebt := by
    apply Total.sum (f := fun i (v : FinPlace E) => Y.weight i * (-log (v.abv (Y.W i).d)))
    intro i _
    simpa only [neg_neg] using ((total_log ((Y.W i).d:E)).neg.mul (Y.weight i))
  have hv : ∀ i, ∀ v : FinPlace E, v ∉ V → v.abv (Y.W i).d = 1 := by
    simpa only [test,Test.Covered,Test.all_sum,Test.all_win,mem_univ,forall_const] using h
  rw [← H.eq, wsum]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv'
  by_contra ho
  apply hv'
  have he : Y.finiteDebt v = 0 :=
    sum_eq_zero fun i _ => by rw [hv i v ho,log_one,neg_zero,mul_zero]
  exact mul_eq_zero_of_right _ he

end Erdos137.Relative.Joint.Rows
#print axioms Erdos137.Relative.Joint.Rows.cancel
