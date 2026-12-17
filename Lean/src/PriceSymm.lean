import PriceEqual
namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open Erdos364.Stability Erdos137.Relative OAI.NumberTheory.Transcendence.Arith
open scoped Classical Pointwise
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)

theorem mult_inverse (P : Ideal (𝓞 E)) (ϖ : 𝓞 E) (σ : inertia P) :
    multiplicity P (Ideal.span {(σ⁻¹).val • ϖ - ϖ}) =
      multiplicity P (Ideal.span {σ.val • ϖ - ϖ}) := by
  apply congrArg ENat.toNat
  rw [emultiplicity_eq_emultiplicity_iff]
  intro n
  have hP : σ.val • P = P := P.inertia_le_stabilizer σ.property
  rw [Ideal.dvd_iff_le,Ideal.dvd_iff_le,Ideal.span_le,Ideal.span_le,
    Set.singleton_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,SetLike.mem_coe,
    ← Ideal.smul_mem_pointwise_smul_iff (a:=σ.val),smul_pow',hP,
    smul_sub,Subgroup.coe_inv,smul_inv_smul,← neg_sub (σ.val • ϖ) ϖ,neg_mem_iff]

theorem equal_comm (P : Ideal (𝓞 E)) (p : ℕ) (ϖ : 𝓞 E) (f : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) :
    (∑ g, equal P p ϖ (fun t => f t g) g) = ∑ g, equal P p ϖ (f g) g := by
  simp only [equal,← sum_div,← mul_sum,mul_sub,sum_sub_distrib]
  congr 3
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (inertia P))]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.inv_apply,mult_inverse]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ.val)]
  simp only [Equiv.coe_mulLeft,Subgroup.coe_inv,inv_mul_cancel_left]

theorem contact_one (a X : ℝ) (f g : ℝ → ℝ) :
    contact a X f g 1 = contact a X g f 1 := by
  simp only [contact,Nat.cast_one,div_one]
  exact intervalIntegral.integral_congr fun _ _ => by rw [mul_comm]

theorem localDiag_comm (a X : ℝ) (S T : Actual E) (v : FinitePlace E) :
    localDiag hζ a X S T v = localDiag hζ a X T S v := by
  rw [localDiag,localDiag,equal_comm _ _ _ (fun t g => contact a X (T g).eval (S t).eval 1)]
  simp only [contact_one a X (T _).eval (S _).eval]

end
end Erdos137.Price
#print axioms Erdos137.Price.localDiag_comm
