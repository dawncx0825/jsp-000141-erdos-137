import PriceFrame
import OAI.NumberTheory.Beal.JetBounds.Mark
import OAI.NumberTheory.Beal.JetBounds.Tile

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector) {D : Band} (g : Strip b)
  {A : Type} [Fintype A] (V U : A → Actual E) (d : ℕ) (X t : ℝ)

def register (V : A → Actual E) : BProbe L I (fun _ => A → b.alphabet E) :=
  univ.sup fun i => ((assembled T I (activeSet (marks v d X t (V i))) (realSlot v)
    (marks v d X t (V i)) g).pull T.lit).pull
      (fun _ => Pi.evalAddMonoidHom (fun _ => b.alphabet E) i)

def totalMarked (V : A → Actual E) := ∑ i, ∑ k, (marks v d X t (V i) k:ℝ)

include hm hg hu in
theorem register_cap (hd : d ≤ b.shifts) (hs : g.Simple)
    (hj : ∀ i k, 2 * marks v d X t (V i) k ≤ b.n)
    (hh : ∀ i, g.High D (chargeAt hζ X (V i) v d t)) :
    (register v T I g d X t V).cap =
      totalMarked v d X t V * g.area - D.width * ∑ i, chargeAt hζ X (V i) v d t := by
  rw [register,cap_tuple,totalMarked,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [T.cap_lit hs (assembled_le T I (activeSet (marks v d X t (V i))) (realSlot v) (marks v d X t (V i)) g)]
  exact charge_cap I hζ hm hg hu v T X t (V i) hd (hj i) (hh i)

include hm hg hu in
theorem signed_read (hd : d ≤ b.shifts) (hs : g.Simple)
    (hj : ∀ i k, 2 * marks v d X t (V i) k ≤ b.n ∧ 2 * marks v d X t (U i) k ≤ b.n)
    (hh : ∀ i, g.High D (chargeAt hζ X (V i) v d t) ∧
      g.High D (chargeAt hζ X (U i) v d t)) :
    ((register v T I g d X t V).read (fun _ => id)).cost -
      ((register v T I g d X t U).read (fun _ => id)).cost =
        Asymptotic.const u (I.mass * ((totalMarked v d X t V - totalMarked v d X t U)*g.area +
          D.width * excess hζ V U X v d t)) := by
  rw [cost_read_id,cost_read_id,← map_sub,scale_apply,
    register_cap hζ hm hg hu v T I g V d X t hd hs (fun i k => (hj i k).1) (fun i => (hh i).1),
    register_cap hζ hm hg hu v T I g U d X t hd hs (fun i k => (hj i k).2) (fun i => (hh i).2),
    excess,sum_sub_distrib]
  congr 2
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.signed_read
