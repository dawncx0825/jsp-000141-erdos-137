import UpLineBox
import NeutralBoxes

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open Gauge OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box prime_log_pos prime_pos)
open scoped Classical
noncomputable section

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra F K] (v : FinPlace K) (φ : Gal(K/ℚ)) (D : Band)

theorem good_flag (f : Erdos364.Relative.Flag F) : GoodAt (Neutral.flagBox φ f D) v := by
  refine ⟨Neutral.flagBox_unit φ f D v, ?_, ?_⟩
  · exact fun i j => v.abv_le_one
      (RingOfIntegers.mapRingHom φ.toRingEquiv.toRingHom (f.coeff K i j))
  · exact mul_le_mul_of_nonneg_right ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le)
      (div_nonneg f.w_nonneg zero_le_two)

theorem good_std : GoodAt Box.std v := by
  refine ⟨?_,?_,le_rfl⟩
  · simp [Box.UnitDet,Box.det,Box.std]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Box.std]

theorem exact_std : Box.std.Exact v :=
  fun _ => ⟨1, by simp [Box.std]⟩

def resonance (y : K) (n : ℕ) : Box K where
  b := ![![1,y], ![0,1]]
  w := ![(n:ℝ)*log v.resPrime.val, 0]

theorem good_resonance (y : K) (n : ℕ) (hy : v.abv y ≤ 1) :
    GoodAt (resonance v y n) v := by
  refine ⟨by simp [Box.UnitDet,Box.det,resonance],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [resonance,hy]
  · exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le

theorem exact_resonance (y : K) (n : ℕ) : (resonance v y n).Exact v := by
  intro j
  fin_cases j
  · refine ⟨((v.resPrime.val : K)⁻¹)^n,?_⟩
    simp [v.abv_resPrime,resonance,exp_nat_mul,exp_log (prime_pos _)]
  · exact ⟨1,by simp [resonance]⟩

theorem pole_exact (y : K) (n : ℕ) (x : Row K) :
    (resonance v y n).Contains v x ↔
      v.abv (x 0) ≤ exp ((n:ℝ)*log v.resPrime.val) ∧ v.abv (x 1-y*x 0) ≤ 1 := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,resonance,
      Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,add_zero,mul_comm y]
    simpa [resonance,add_sub_cancel_left] using And.intro (hc 0) (hc 1)
  · rintro ⟨h₀,h₁⟩
    refine ⟨![x 0,x 1-y*x 0],?_,?_⟩
    · intro i
      fin_cases i
      · exact h₀
      · simpa [resonance] using h₁
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_two,resonance] <;> ring

end
end Erdos137.Up
#print axioms Erdos137.Up.good_flag
#print axioms Erdos137.Up.good_resonance
#print axioms Erdos137.Up.exact_resonance
#print axioms Erdos137.Up.pole_exact
