import PriceFlag

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem jet_top (s : Jets.Slot p K) (hj : j+1 ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s (j+1) g) = T.jet I s 1 g := by
  induction j with
  | zero => rw [pow_zero,Coeff.star_one]
  | succ j ih =>
    rw [pow_succ',Coeff.star_mul,jet_cancel T I s hj,ih (by omega)]

theorem layer_loss (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (hg : g.On D) :
    (T.jet I s (j+1) g).defect (T.jet I s j g ⊔ T.C.star a (T.jet I s (j+1) g)) ≤
      D.width * P.w s a := by
  let Q := T.jet I s (j+1) g
  let B := T.jet I s j g ⊔ T.C.star a Q
  have h₀ : B ≤ Q :=
    sup_le (jet_order T I hs hj (Nat.le_succ _) g) (T.C.star_le (T.stable_jet I s (j+1) g) _)
  have h₁ : T.C.ker (P.eta s ^ j) (T.F I g) ≤ B := by
    rw [← jet_ker T I hs (by omega)]
    exact le_sup_left
  have h₂ := T.jet_le I s (j+1) g
  have ht : T.C.star (P.eta s ^ j) Q = T.jet I s 1 g := jet_top T I s (by omega) _
  have hu : T.C.star (P.eta s ^ j) B = T.C.star a (T.jet I s 1 g) := by
    rw [show B = _ from rfl,Coeff.star_sup,jet_kill T I hs (by omega),bot_sup_eq,Coeff.star_swap,ht]
  have h := jet_loss_le T I hs (j:=1) (by omega) ha hg
  change Q.defect B ≤ _
  rw [defect_of_ge h₀,← T.C.cap_add (P.eta s ^ j) Q,← T.C.cap_add (P.eta s ^ j) B,
    T.C.ker_interval (h₁.trans h₀) h₂,T.C.ker_interval h₁ (h₀.trans h₂),ht,hu,
    add_sub_add_right_eq_sub]
  simpa only [Coeff.loss,Nat.cast_one,one_mul] using h

theorem layer_pull (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (hg : g.On D)
    (r : ∀ i, Y i →+ T.X i) (A : BProbe L I Y)
    (h : (T.jet I s j g).pull r ≤ A) (h' : (T.C.star a (T.jet I s (j+1) g)).pull r ≤ A) :
    ((T.jet I s (j+1) g).pull r).defect A ≤ D.width * P.w s a := by
  refine le_trans ?_ ((defect_pull_le (f:=r) _ _).trans (layer_loss T I hs hj ha hg))
  exact defect_mono le_rfl ((pull_sup ..).trans_le (sup_le h h'))

end
end Erdos137.Price
#print axioms Erdos137.Price.layer_pull
