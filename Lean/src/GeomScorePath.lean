import GeomCascadeBound
import GeomScoreReduce

/- Pass the exact polynomial matrices to the profile proof of S §A3.
   The columns here are indexed by the same common sector as the
   incoming and outgoing readings. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u a : ℝ} {α : Type} {weight : α → ℝ}
  {j : ℕ} {z : I → Column n a u B}

def Order.threshold (o : Order z j) (i k : I) : ℝ :=
  if i = k then D (z i) (j+1)
  else max (D (z i) (j+1)) (D (z k) (j+1)) - o.R

def Edge.of_poly (o : Order z j)
    {R : Read L.series A} {cut : Cut} {x w : I → signal L X}
    (y : I → signal L X) (ok : typed A cut y)
    (localInput : layer A cut a (fun i => (z i).G j) y ≤ R)
    (T : Chart L weight) (P : I → I → MvPolynomial α K)
    (h : ∀ i k, High weight (o.threshold i k) (P i k))
    (hp : ∀ i k, 0 < o.threshold i k)
    (hi : ∀ i k d, d ∈ (P i k).support → v.abv ((P i k).coeff d) ≤ 1)
    (update : ∀ i, ∀ᶠ b in L.U, ∀ t, w i b t = y i b t + ∑ k, T.coeff (P i k) b * x k b t) :
    Edge R cut a (fun i => (z i).F (j+1)) (fun i => (z i).G (j+1))
      (fun i => (z i).G j) x w := by
  choose s hs hv using fun i k d => T.poly_value (h i k) (hp i k) (hi i k) d
  refine Edge.of_order o y ok localInput (J := fun i k => ↥(P i k).support)
    (fun i k d => T.reduced d.val ((P i k).coeff d.val)) s hv ?_ ?_ ?_
  · intro i k d he
    simpa [Order.threshold,he] using hs i k d
  · intro i k d he
    simpa [Order.threshold,Ne.symm he] using hs i k d
  · intro i
    simpa only [Chart.coeff,Finset.sum_mul] using update i

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Edge.of_poly
