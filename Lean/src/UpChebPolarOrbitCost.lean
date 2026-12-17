import UpChebPolarDiagonal
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Function
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {n M : ℕ}
  (v : I → FinPlace K)
open Erdos137.Scalar.Frame.Cold.Prior
open Real Module



variable [IsGalois ℚ K]

theorem orbit_power (hf : ∀ i, (v i).f = 1) :
    Nat.card (∀ j, orbitField v j) = orbitMod v ^ finrank ℚ K := by
  rw [Nat.card_pi,Fintype.prod_prod_type,orbitMod,← prod_pow]
  simp only [orbit_card v hf,prod_const,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

theorem orbit_avoids (hf : ∀ i, (v i).f = 1)
    (hp : ∀ i, n.Coprime (v i).resPrime.val) : n.Coprime (Nat.card (∀ j, orbitField v j)) := by
  rw [orbit_power v hf]
  exact (Nat.Coprime.prod_right fun i _ => hp i).pow_right _

theorem orbit_pay (hf : ∀ i, (v i).f = 1) (δ : Fin n → I × Gal(K/ℚ) → ℝ)
    (b : I → ℝ) (hb : ∀ i g, (∑ j, δ j (i,g)) = b i) :
    (∑ j, ∑ u, δ j u * log (Nat.card (orbitField v u))) =
      ∑ i, b i * (finrank ℚ K * log (v i).resPrime.val) := by
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_mul,hb,orbit_card v hf,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.orbit_avoids
#print axioms Erdos137.Calibration.orbit_pay
