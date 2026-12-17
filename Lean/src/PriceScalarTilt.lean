import PriceActualOffer
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {D : Band} {g f : Strip b}
  {α : Type} (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ)

theorem single_defect (x : P.R) (s : Jets.Slot p K) (ht : P.isTeich x) (hn : x ≠ 0)
    (hf : f.High D (P.w s x)) (hle : f ≤ g) (hg : g.On D) :
    (assembled T I S σ m g).defect (T.F I f) ≤
      (assembled T I S σ m (g.tilt (P.w s x))).cap := by
  have hh : g.High D (P.w s x) :=
    ⟨hg,fun r hr => (hf.2 r hr).trans (mul_le_mul_of_nonneg_left (hle r) (D.mem_pos hr).le)⟩
  have hm := pull_loss_mono (T.C.act x)
    (sup_le (assembled_le T I S σ m g) (T.F_mono I hle))
  have he : T.C.star x (assembled T I S σ m g) = assembled T I S σ m (g.tilt (P.w s x)) := by
    rw [assembled,Coeff.star_finset_sup,assembled]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [T.jet_teich I _ _ ht hn,P.teich_w ht _ s]
  rw [← Coeff.star,← Coeff.star,Coeff.star_sup,he,T.star_F I s ht hn,T.star_F I s ht hn] at hm
  have hl : (T.F I g).cap - (T.F I (g.tilt (P.w s x))).cap =
      (T.F I f).cap - (T.F I (f.tilt (P.w s x))).cap := by
    simp only [T.cap_F,← mul_sub,Strip.area_sub_tilt_eq hf (P.w_nonneg ..),
      Strip.area_sub_tilt_eq hh (P.w_nonneg ..)]
  rw [defect]
  linarith only [hm,hl,cap_sup_le (assembled T I S σ m (g.tilt (P.w s x)))
    (T.F I (f.tilt (P.w s x)))]

end
end Erdos137.Price
#print axioms Erdos137.Price.single_defect
