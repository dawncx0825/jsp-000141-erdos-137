import ContactWave

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Classical Interval
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {Q : Prism p E} {φ : F →+* ℂ_[p]}

theorem older_int (m : ℕ) :
    Integrable (fun t => Mixed.profile (t/(p.val:ℝ)^m) * older Q φ m t) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  simp only [older,mul_sum]
  refine integrable_finsetSum _ fun j hj => ?_
  have hj' : j ≤ m := (mem_range.mp hj).le
  have hz (t : ℝ) : t/(p.val:ℝ)^j = (p.val:ℝ)^(m-j)*(t/(p.val:ℝ)^m) := by
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_comm ((p.val:ℝ)^(m-j)),mul_assoc,← pow_add,Nat.sub_add_cancel hj']
  simp_rw [mul_left_comm _ (earlierWeight Q φ m j),hz]
  exact ((Mixed.overlap_integrable (pow_pos hp (m-j))).comp_div
    (pow_pos hp m).ne').const_mul _

variable {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)

def Selected.headRate (n m : ℕ) := mixedRate
  (fun t => firstRate n (finrank F E) (deltaLocal F E v.resPrime) (S.u m) (f.w/t))
  (fun t => bothRate n (finrank F E) (deltaLocal F E v.resPrime) (S.u m) (S.b m) (f.w/t))

theorem Selected.headRate_int (n m : ℕ) : Integrable (S.headRate n m) := by
  have cont {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
      ContinuousOn (fun t => f.w/t) [[a,z]] :=
    continuousOn_const.div continuousOn_id
      (fun _ ht => ne_of_mem_of_not_mem ht (Set.notMem_uIcc_of_lt ha hz))
  apply mixedRate_int
  · exact (continuousOn_const.mul ((continuousOn_const.mul
      ((firstValue_cont _).comp_continuousOn (cont (by norm_num) (by norm_num)))).add
      continuousOn_const)).intervalIntegrable
  · exact (continuousOn_const.mul ((continuousOn_const.mul
      ((secondValue_cont _ _).comp_continuousOn (cont (by norm_num) (by norm_num)))).add
      continuousOn_const)).intervalIntegrable

theorem Selected.charge_eq (n m : ℕ) (t : ℝ) :
    bandCharge S n m t (f.w/t) =
    ((v.resPrime.val:ℝ)^m)⁻¹ * S.headRate n m (t/(v.resPrime.val:ℝ)^m) -
      index n * (Mixed.profile (t/(v.resPrime.val:ℝ)^m) *
      older D.Q ((emb v 1).comp (algebraMap F E)) m t)/2 := by
  simp only [bandCharge,headRate,mixedRate,Set.indicator,div_div_eq_mul_div]
  rw [← div_eq_inv_mul]
  simp only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem Selected.integral_eq (n : ℕ) :
    (∑ m ∈ range 4, ∫ t in (1/(v.resPrime.val:ℝ))..1,
      bandCharge S n m t (f.w/t)) = S.net n := by
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  rw [Selected.net,← past_integral,foldedRate,mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [S.charge_eq]
  rw [intervalIntegral.integral_sub
    (((S.headRate_int n m).comp_div (pow_pos hp m).ne').const_mul _).intervalIntegrable
    (((older_int m).const_mul _).div_const _).intervalIntegrable,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  rfl

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.integral_eq
