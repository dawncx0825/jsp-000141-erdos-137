import PriceJet
import PriceTeich
import PricePrism

/- Multiplicity-weighted joint-capacity argument, adapted from OpenAI math
d8a83e95, OAI/NumberTheory/Beal/JetBounds/Aligned.lean (Apache 2.0). -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band}
  {α : Type} (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ)

def assembled (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) (m i) g

theorem assembled_stable (g : Strip b) : (assembled T I S σ m g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem assembled_le (g : Strip b) : assembled T I S σ m g ≤ T.F I g :=
  Finset.sup_le fun i _ => T.jet_le I (σ i) (m i) g

variable {S σ m} {a : P.R} {t : ℝ}

theorem loss_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (assembled T I S σ m g) ≤ D.width * toll P S σ m a := by
  rw [toll,mul_sum]
  exact (T.C.loss_finset_sup S _ (fun i _ => T.stable_jet I (σ i) (m i) g) a).trans
    (sum_le_sum fun i hi => jet_loss_le T I (hs i hi) (hj i hi) (ha i hi) hg)

theorem loss_high (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hm : ∀ i ∈ S, 0 < m i) (ht : 0 ≤ t)
    (hcap : ∀ f : Strip b, f.High D t →
      (assembled T I S σ m f).cap = massOrder S m * f.area - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + toll P S σ m a)) :
    T.C.loss a (assembled T I S σ m g) = D.width * toll P S σ m a := by
  obtain ⟨z,c,hz,hz₀,hw,hd,hc,he⟩ := complement P S σ m hm ha
  have star : T.C.star (a*c) (assembled T I S σ m g) =
      assembled T I S σ m (g.tilt (toll P S σ m a)) := by
    rw [assembled,Coeff.star_finset_sup,assembled]
    refine Finset.sup_congr rfl fun i hi => ?_
    have h := T.C.kill_dvd (jet_kill T I (hs i hi) (hj i hi) g) (hd i hi)
    rw [← T.C.star_congr h,T.jet_teich I _ _ hz hz₀,hw]
  have hn := toll_pos P S σ m a
  apply (loss_le T I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a:=D.width * toll P S σ m c)
  calc
    _ = T.C.loss (a*c) (assembled T I S σ m g) := by
      rw [← mul_add,he,Coeff.loss,star,hcap _ (hg.mono (le_add_of_nonneg_right hn)),
        hcap _ (hg.tilt hn),sub_sub_sub_cancel_right,← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (assembled_stable T I S σ m g) ..).trans
      (add_le_add le_rfl (loss_le T I hs hj hc hg.1))

theorem peel_order [DecidableEq α] {x : α} (hs : (σ x).1 ≤ b.shifts)
    (hj : 2*m x ≤ b.n) (S : Finset α) (g : Strip b) :
    (assembled T I (insert x S) σ m g).cap =
      (T.C.star (P.eta (σ x)^m x) (assembled T I S σ m g)).cap + m x * g.area := by
  have he : assembled T I (insert x S) σ m g =
      T.jet I (σ x) (m x) g ⊔ assembled T I S σ m g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^m x),T.C.ker_interval ?_ (assembled_le T I (insert x S) σ m g),
    ← jet_ker T I hs hj,jet_cap T I hs hj,he,Coeff.star_sup,jet_kill T I hs hj,bot_sup_eq]
  rw [he,← jet_ker T I hs hj]
  exact le_sup_left

end
end Erdos137.Price
#print axioms Erdos137.Price.loss_high
