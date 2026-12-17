import PriceRung
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J : Type} [Fintype J]

theorem paid_exchange [Profiles] (P : WindowPrice.System E) (hk : 0 < κ)
    (T : Test E A) (M : Test E (A.prod B)) (Z₀ : Test E B) (F : J → Test E B) (g : J → ℝ)
    (hz : ∀ L : ScaledModel v κ, (Z₀.read L).right (fun _ => A) ≤ M.read L)
    (hp : ∀ L : ScaledModel v κ, ∀ i, CanPay (M.read L) ((F i).read L) (g i))
    (hd : ∀ L : ScaledModel v κ, ∃ D : Read L.series (fun _ => B),
      (T.read L).left (fun _ => B) ≤ M.read L ⊔ D.right (fun _ => A)) :
    (P.W v κ).cost T + (P.W v κ).cost (Z₀ + ∑ i, F i) ≤
      (P.W v κ).cost M + ∑ i, g i := by
  transfer_price P.W_transfer v hk
  intro L
  obtain ⟨D,hD⟩ := hd L
  have h := ((CanPay.sum (hp L)).attach (Z₀.read L) (hz L)).decouple D hD
  rw [← Asymptotic.const_le (u:=L.U),map_add,map_add,L.const_testPrice,L.const_testPrice,
    L.const_testPrice,Test.read_add,Test.read_sum]
  exact h

end
end Erdos137.Price
#print axioms Erdos137.Price.paid_exchange
