import UpNet
import UpLineFee
import ScalarFlowView

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink Erdos137.Price Erdos137.Relative
open NumberField Finset
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X M Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (w k l : ℕ)

def col {I : Type} (S : I → Actual E) (σ : Gal(E/ℚ)) := fun i => S i σ

def rowIn := startRow hζ hm a act (Q.T l) (Q.D l) w k
def rowOut := endRow hζ hm a act (Q.T l) (Q.D l) w k

theorem paired (σ τ : Gal(E/ℚ)) {u v : ℝ} (hu : u < Y) (hv : v < Y) :
    let V := col (rowIn hζ hm act Q w k l)
    let P := col (rowOut hζ hm act Q w k l)
    netProd (V σ) (V τ) (P σ) (P τ) u v =
      AtCut.signed hζ hm act Q w k l σ τ u v := by
  intro V P
  have he (ts : List (Label J X)) (e : ts.length = 6*k+3) (z : ℕ) :
      product (col (fun i => galRow hζ hm a act z (grab ts e i)) σ)
              (col (fun i => galRow hζ hm a act z (grab ts e i)) τ) u v =
      AtCut.pairs hζ hm (a:=a) act z ts σ τ u v Y := by
    simp only [AtCut.pairs,ite_eq_left hu,ite_eq_left hv]
    rw [sum_map]
    exact grab_sum ts e (fun p =>
      (galRow hζ hm a act z p σ).eval u * (galRow hζ hm a act z p τ).eval v)
  rw [AtCut.signed_pairs,netProd]
  unfold V P rowIn rowOut
  simp only [show startRow hζ hm a act (Q.T l) (Q.D l) w k = fun i => galRow hζ hm a act (Q.T l).Z (startTag (Q.T l) (Q.D l) w k i) from rfl]
  rw [Q.ht]
  exact congrArg₂ (· - ·) (he _ (incoming_count _ _ _ _) _) (he _ (outgoing_count _ _ _ _) _)

theorem signed_high (σ τ : Gal(E/ℚ)) (u v : ℝ) (hv : Y ≤ v) :
    AtCut.signed hζ hm act Q w k l σ τ u v = 0 := by
  simp [AtCut.signed_pairs,AtCut.pairs,hv.not_gt,List.map_const']

end
end Erdos137.Up
#print axioms Erdos137.Up.paired
