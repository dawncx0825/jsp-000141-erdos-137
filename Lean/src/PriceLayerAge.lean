import PriceLayer
import PriceMatrixLoss
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {s : Jets.Slot p K} {j : ℕ} {g f : Strip b}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem layer_age (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n) (hf : f ≤ g) :
    (T.jet I s (j+1) g).defect (T.jet I s j g ⊔ T.jet I s (j+1) f) =
      g.area - f.area := by
  let Q := T.jet I s (j+1) g
  let B := T.jet I s j g ⊔ T.jet I s (j+1) f
  have h₀ : B ≤ Q := sup_le (jet_order T I hs hj (Nat.le_succ _) g) (T.jet_mono I s _ hf)
  have h₁ : T.C.ker (P.eta s ^ j) (T.F I g) ≤ B := by
    rw [← jet_ker T I hs (by omega)]
    exact le_sup_left
  have h₂ := T.jet_le I s (j+1) g
  have hu : T.C.star (P.eta s ^ j) B = T.jet I s 1 f := by
    rw [show B = _ from rfl,Coeff.star_sup,jet_kill T I hs (by omega),bot_sup_eq,
      jet_top T I s (by omega)]
  change Q.defect B = _
  rw [defect_of_ge h₀,← T.C.cap_add (P.eta s ^ j) Q,← T.C.cap_add (P.eta s ^ j) B,
    T.C.ker_interval (h₁.trans h₀) h₂,T.C.ker_interval h₁ (h₀.trans h₂),
    hu,show Q = _ from rfl,jet_top T I s (by omega),add_sub_add_right_eq_sub,
    T.cap_one I hs,T.cap_one I hs]

theorem layer_age_pull (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n) (hf : f ≤ g)
    (r : ∀ i, Y i →+ T.X i) (A : BProbe L I Y)
    (h : (T.jet I s j g).pull r ≤ A) :
    ((T.jet I s (j+1) g).pull r).defect A ≤
      g.area - f.area + ((T.jet I s (j+1) f).pull r).defect A := by
  let B := T.jet I s j g ⊔ T.jet I s (j+1) f
  refine (defect_triangle _ (B.pull r) _).trans (add_le_add
    ((defect_pull_le ..).trans_eq (layer_age T I hs hj hf)) ?_)
  rw [show B = _ from rfl,pull_sup,defect,defect,sup_comm ((T.jet I s j g).pull r),
    sup_assoc,sup_eq_right.mpr h]

end
end Erdos137.Price
#print axioms Erdos137.Price.layer_age_pull
