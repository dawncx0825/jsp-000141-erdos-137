import PricePrismMark
import PriceRefilled
import PriceNetProbe
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α γ : Type} [Fintype α] [Fintype γ]
  {m : α → ℕ} {k n r : ℕ} (g : Branch E r → Gal(E/F)) (z : Fin 2 → 𝓞 E)
  (d : Branch E r → Fin (n+1) → ℕ) (D : Band)
  (τ : Fin (n+1) ⊕ Whole m k → ℝ)

def mainTuple (γ : Type) (m : α → ℕ) (k n : ℕ) (j : ι) :
    ((γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E) →+ prismTuple T (Fin (n+1)) j :=
  AddMonoidHom.pi fun i => (T.lit j).comp
    (Pi.evalAddMonoidHom _ (Sum.inr (Sum.inl i)))

omit [NumberField F] in
theorem main_tuple_row (l : Branch E r) (i : Fin (n+1)) (A : BProbe L I T.X) :
    (A.pull (word T (axis T) (prismMark v P g z n l i))).pull (mainTuple v T γ m k n) =
      A.pull (literalRow T (mainForm v (b:=b) r g z γ m k n l i).toAddMonoidHom) := by
  let R := rho (R:=𝓞 E) n (integralMark (g l) z)
  rw [pull_pull]
  refine pull_congr A ?_
  filter_upwards [Filter.eventually_all.mpr (fun j => T.compatible (R i j))] with j hj x
  change word T (axis T) (fun k => P.of (R i k)) j (mainTuple v T γ m k n j x) =
    T.literal j (∑ a, modO _ (rightPad (α:=γ)
      (Sum.elim (R i) (fun _ : Whole m k => 0)) a)*x a)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,Coeff.act_apply,hj,rightPad,Sum.elim_inl,Sum.elim_inr,
    map_zero,zero_mul,sum_const_zero,zero_add,add_zero,map_sum,map_mul]
  rfl

omit [NumberField F] in
theorem lowMain_deck {H : ℝ} (ht : ∀ i, τ (.inl i) = H) :
    lowMain v T I (γ:=γ) r d g z D τ =
      (deck T I (realSlot v) d (prismMark v P g z n) (Strip.rect b D H)).pull
        (mainTuple v T γ m k n) := by
  simp only [lowMain,mainJet,Function.comp_apply,ht,deck_axis,pull_finset_sup,
    main_tuple_row,rowJet]

end
end Erdos137.Price
#print axioms Erdos137.Price.lowMain_deck
