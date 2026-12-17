import PriceWireNetwork
namespace Erdos137.Price.Vol
open Matrix Finset
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    {A B C D : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (B i)]
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    (f g : I → Prop) [DecidablePred f] [DecidablePred g]
    (X : ∀ i, Matrix (A i) (B i) E) (L : ∀ i, A i → E)
    (Y : ∀ i, Matrix (C i) (D i) E) (R : ∀ i, C i → E)
    (M : Matrix I (J ⊕ I) E)



theorem bank_mul (a : Σ i, A i) (b : J ⊕ I) :
    (bank L * M) a b = L a.1 a.2 * M a.1 b := by
  rw [Matrix.mul_apply,sum_eq_single a.1]
  · simp [bank]
  · intro c _ h
    simp [bank,h.symm]
  · simp

theorem net_main (a : Σ i, A i) (b : J) :
    net X L Y R M (.inl a) (.inr (.inl b)) = L a.1 a.2 * M a.1 (.inl b) := by
  change (bank L * M * bypass R J) a (.inl b) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [bypass,Matrix.one_apply,mul_ite,bank_mul]

theorem net_late (a : Σ i, A i) (b : Σ i, C i) :
    net X L Y R M (.inl a) (.inr (.inr b)) =
      L a.1 a.2 * M a.1 (.inr b.1) * R b.1 b.2 := by
  change (bank L * M * bypass R J) a (.inr b) = _
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp_rw [bank_mul]
  simp [bypass,bank,mul_ite]

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.net_late
