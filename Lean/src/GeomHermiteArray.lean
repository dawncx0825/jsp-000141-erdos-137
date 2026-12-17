import GeomEdgePrice
import GeomHermite
import GeomMatrixSite

/- Coupled Hermite deformation of a routed PowerPrice.Rig.
   At D=1 each entry specializes to the original marked monomial. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton

variable {A X I : Type} [Field A] [CharZero A] [Fintype I] [Finite X] [Nonempty X]
  {ι : I → Type} [∀ i, Fintype (ι i)] {R : Wired A X ι}

abbrev Poly (A X : Type) [Field A] {I : Type} (ι : I → Type) :=
  MvPolynomial (Option (Var X ι)) A

def degree (k : I → Fin (Nat.card X)) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (k i).val)

omit [Finite X] [Nonempty X] in
@[simp] lemma degree_apply (k : I → Fin (Nat.card X)) (i : I) :
    degree k i = (k i).val := rfl

def marker (i : I) (k : Fin (Nat.card X)) : Poly A X ι :=
  mark (fun j => MvPolynomial.X (some j)) i k

omit [Finite X] [Nonempty X] [Fintype I] [∀ i, Fintype (ι i)] [CharZero A] in
theorem marker_spec (i : I) (k : Fin (Nat.card X)) :
    specialize (marker i k : Poly A X ι) =
      mark (MvPolynomial.X : Var X ι → MvPolynomial (Var X ι) A) i k := by
  simp only [marker, mark]
  split
  · exact map_one _
  · simp [specialize, coord]

def scalar (b : ℕ) {D : Type} [CommRing D] [Algebra ℚ D] : D :=
  algebraMap ℚ D (2 * (b : ℚ))⁻¹

structure Model (R : Wired A X ι) where
  φ : Poly A X ι
  y : X → I → Poly A X ι
  Z : I → I → Poly A X ι
  symm : ∀ i j, Z i j = Z j i
  one : specialize φ = 1
  zero : ∀ i j, specialize (Z i j) = 0
  orig : ∀ x i, specialize (y x i) =
    R.poly i x

namespace Model
variable (M : Model R)

def array (b : ℕ) (x : X) (k : I → Fin (Nat.card X)) : Poly A X ι :=
  (∏ i, marker i (k i)) * M.φ ^ b * entry (scalar b) (M.y x) M.Z (degree k)

theorem array_spec (b : ℕ) (x : X) (k : I → Fin (Nat.card X)) :
    specialize (M.array b x k) = R.trial.gears.coeff x k := by
  have z : (fun i j => specialize (M.Z i j)) = 0 := funext fun i => funext (M.zero i)
  rw [array, map_mul, map_mul, map_prod, map_pow, M.one, one_pow, mul_one, map_entry,
    z, entry_zero, mon, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [marker_spec, M.orig, degree_apply]
    rfl

def coupled (b : ℕ) : Coupled R.trial where
  array := M.array b
  spec := M.array_spec b

omit [Finite X] [Nonempty X] in
theorem evaluated {D : Type} [CommRing D] [Algebra ℚ D]
    (σ : Poly A X ι →+* D) (b : ℕ) (x : X) (k : I → Fin (Nat.card X)) :
    σ (M.array b x k) = (∏ i, σ (marker i (k i))) * σ M.φ ^ b *
      entry (scalar b) (fun i => σ (M.y x i)) (fun i j => σ (M.Z i j)) (degree k) := by
  rw [array, map_mul, map_mul, map_prod, map_pow, map_entry]
  simp only [scalar, RingHom.map_rat_algebraMap]

end Model
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Model.array_spec
#print axioms Erdos137.Relative.Hermite.Model.evaluated
