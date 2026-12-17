import PriceFlagCap
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α γ : Type} [Fintype α] [Fintype γ]
  {m : α → ℕ} {k n : ℕ} (f : Flag F)

def flagGrid (E : Type) [Field E] [Algebra F E] (γ : Type) (m : α → ℕ) (k n : ℕ)
    (f : Flag F) (i : Fin (n+1)) : γ ⊕ Fin (n+1) ⊕ Whole m k → 𝓞 E :=
  rightPad (Sum.elim (flagMatrix E f n i) (fun _ => 0))

theorem flag_pull (i : Fin (n+1)) (A : BProbe L I T.X) :
    ((A.pull (axis T i)).pull (matrixAct T (P.of.mapMatrix (flagMatrix E f n)))).pull
      (mainTuple v T γ m k n) =
      (A.pull T.lit).pull (fun _ =>
        (modForm (v.resPrime.val^b.n) (flagGrid E γ m k n f i)).toAddMonoidHom) := by
  let R := flagMatrix E f n
  rw [pull_pull,pull_pull,pull_pull]
  refine pull_congr A ?_
  filter_upwards [eventually_all.mpr (fun j => T.compatible (R i j))] with j hj x
  change word T (axis T) (fun k => P.of (R i k)) j (mainTuple v T γ m k n j x) =
    T.literal j (∑ a, modO _ (rightPad (α:=γ)
      (Sum.elim (R i) (fun _ : Whole m k => 0)) a)*x a)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,Coeff.act_apply,hj,rightPad,Sum.elim_inl,Sum.elim_inr,
    map_zero,zero_mul,sum_const_zero,zero_add,add_zero,map_sum,map_mul]
  rfl

theorem flag_taps {D : Band} (t : Fin (n+1) → ℝ) (g : Fin (n+1) → Strip b)
    (hf : ∀ i, (g i).Flat D (t i)) :
    ((stripBundle T I g).pull (matrixAct T (P.of.mapMatrix (flagMatrix E f n)))).pull
      (mainTuple v T γ m k n) ≤
      tapRows I (v.resPrime.val^b.n) univ (flagGrid E γ m k n f) t := by
  rw [stripBundle,pull_finset_sup,pull_finset_sup,tapRows]
  refine Finset.sup_mono_fun fun i _ => ?_
  rw [flag_pull]
  exact pull_mono _ ((le_tap (hf i).1).mpr ((T.ceil_F I _ (hf i).ceil).pull (hf i).1 _))

end
end Erdos137.Price
#print axioms Erdos137.Price.flag_taps
