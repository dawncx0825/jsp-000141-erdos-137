import GeomNodePoly

/- The polynomial approximant is affine in the transmitted vector.
   Conjugation is confined to the local input h. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset
variable {I α : Type} [Fintype I] (N : Node I)

abbrev PolyOp (I α : Type) := (I → Pol α) →ₗ[Pol α] (I → Pol α)
def actPoly (Z : I → I → Pol α) : PolyOp I α := Matrix.mulVecLin (Z : Matrix I I (Pol α))
theorem prod_eq (Z : I → I → Pol α) (x : I → Pol α) : prodVec Z x = actPoly Z x := rfl

def loopLin (Z : I → I → Pol α) : ℕ → PolyOp I α
  | 0 => 0
  | n+1 => LinearMap.id - (actPoly Z).comp ((actPoly (matrix N.C)).comp (loopLin Z n))

theorem loop_eq (Z : I → I → Pol α) (x : I → Pol α) (n : ℕ) :
    N.loop Z x n = N.loopLin Z n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,loopLin,ih]; rfl

def linearPart (Z : I → I → Pol α) (n : ℕ) : PolyOp I α :=
  LinearMap.id - (actPoly Z).comp ((actPoly (matrix N.C)).comp (N.loopLin Z n))

theorem part_eq (Z : I → I → Pol α) (u : I → Pol α) (n : ℕ) :
    N.linearPart Z n u = u - prodVec Z (prodVec (matrix N.C) (N.loop Z u n)) := by
  rw [loop_eq]
  rfl

theorem affine (Z : I → I → Pol α) (u : I → Pol α) (h : Vec I) (n : ℕ) :
    N.approx Z u h n = N.approx Z 0 h n + N.linearPart Z n u := by
  rw [part_eq]
  simp only [approx, zero_add, prod_eq, loop_eq, map_add, map_sub]
  abel

def source (d : I → Pol α) (L : Mat I) (i : I) : I → Pol α :=
  fun r => d r * matrix L r i

def signal (d : I → Pol α) (L : Mat I) (x : I → Pol α) : I → Pol α :=
  fun r => d r * prodVec (matrix L) x r

theorem signal_eq (d : I → Pol α) (L : Mat I) (x : I → Pol α) :
    signal d L x = ∑ i, x i • source d L i := by
  funext r
  simp only [signal, prodVec, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, source]
  exact sum_congr rfl fun _ _ => by ring

def incoming (d : I → Pol α) (Z : I → I → Pol α) :=
  fun i j => d i * Z i j * d j

def transmitted (U L : Mat I) (Z : I → I → Pol α) (d : I → Pol α) (n : ℕ) (k i : I) :=
  prodVec (matrix U) (N.linearPart (incoming d Z) n (source d L i)) k

def offset (U : Mat I) (Z : I → I → Pol α) (d : I → Pol α) (h : Vec I) (n : ℕ) :=
  prodVec (matrix U) (N.approx (incoming d Z) 0 h n)

theorem transfer_affine (U L : Mat I) (Z : I → I → Pol α) (d x : I → Pol α)
    (h : Vec I) (n : ℕ) (k : I) :
    prodVec (matrix U) (N.approx (incoming d Z) (signal d L x) h n) k =
      N.offset U Z d h n k + ∑ i, N.transmitted U L Z d n k i * x i := by
  rw [affine, signal_eq]
  simp only [offset,transmitted,prod_eq,map_add,map_sum,map_smul, Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.transfer_affine
