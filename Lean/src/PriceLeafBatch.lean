import PriceLeafRead
import UpCurrent
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open Erdos137.Relative.Joint
open scoped Classical
noncomputable section
variable {E Y : Type} [Field E] [NumberField E] [Finite Y] [Nonempty Y]
  {A : Env Y} {I : Sector} {x : Y → 𝓞 E} (hx : A.Typed I x)
  {X : ℝ} (a : Mesh X) (V : Actual E)
  {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ℝ)
  {b : ℕ} {ω : ℝ} (C : Current E A b ω) (hb : 0 < b) {Q : ℝ} (hq : 0 ≤ Q)

omit [Finite Y] [Nonempty Y] in
theorem batch_windows (hn : Nonempty (a.Marked V)) :
    (C.batch (a.pieces V hn (mul_pos hc hκ)) H hb hq).test =
      ∑ j, leafWindows (C.typed j) a V hκ hc H := by
  let f := fun (j : Fin b) (σ : Gal(E/ℚ)) (i : ↥a.s) =>
    Test.win (Win.marker (C.I j) (fun y => σ • C.signal j y) ((C.typed j).post (fun z => σ • z)))
      ((a.band i).scale (c*κ) (mul_pos hc hκ)) H
  change (∑ j, ∑ i, f j (a.listMap V i).1 (a.listMap V i).2.val) = _
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.sum_comp (a.listMap V) (fun o => f j o.1 o.2.val),Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (f j σ)).symm

theorem leaf_batch (hn : Nonempty (a.Marked V)) {v : FinPlace E} (u : ℝ)
    (h : ∀ i, WarmUB v κ (leafWindows (C.typed i) a V hκ hc H) 0 ((C.I i).mass*u)) :
    WarmUB v κ (C.batch (a.pieces V hn (mul_pos hc hκ)) H hb hq).test 0 (ω*b*u) := by
  rw [batch_windows a V hκ hc H C hb hq hn]
  have he := WarmUB.sum (S:=univ) (fun i _ => h i)
  simp only [C.mass,sum_const_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [show ω*b*u = b*(ω*u) by ring]
  exact he
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_batch
