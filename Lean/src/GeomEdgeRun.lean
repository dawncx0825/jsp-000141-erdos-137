import GeomEdgePrefix

/- The entire perturbed sensor, evaluated backwards through the
   matrices. Both root identities are independent of the approximation
   precision and of the chosen noise alphabet. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton MvPolynomial
open scoped Classical

variable {n : ℕ} {A X I : Type} [Field A] [Fintype I]
  {R : Rig A X (fun _ : I => Fin (n+1))}

structure Run (R : Rig A X (fun _ : I => Fin (n+1))) where
  shift : Fin n → X → I → EdgePoly A X I n
  trans : Fin n → I → I → EdgePoly A X I n
  constant : ∀ j x i, specialize (shift j x i) = 0
  diagonal : ∀ j i k, specialize (trans j i k) =
    if i = k then MvPolynomial.X (wire k j.succ) else 0

namespace Run
variable (P : Run R)

def z (x : X) (j : Fin (n+1)) : I → EdgePoly A X I n :=
  Fin.reverseInduction (motive := fun _ => I → EdgePoly A X I n)
    (fun i => C (R.coeff i (Fin.last n) x))
    (fun k z i => C (R.coeff i k.castSucc x) + P.shift k x i +
      ∑ r, P.trans k i r * z r) j

theorem last (x : X) (i : I) : P.z x (Fin.last n) i = C (R.coeff i (Fin.last n) x) := by
  rw [z, Fin.reverseInduction_last]

theorem step (x : X) (j : Fin n) (i : I) :
    P.z x j.castSucc i = C (R.coeff i j.castSucc x) + P.shift j x i +
      ∑ k, P.trans j i k * P.z x j.succ k := by
  rw [z,Fin.reverseInduction_castSucc]
  rfl

theorem seed (x : X) (i : I) :
    MvPolynomial.X (wire i (0 : Fin (n+1))) * specialize (P.z x 0 i) =
      (chain R).poly i x := by
  have h (a : A) : specialize (C a : EdgePoly A X I n) = C a := by simp [specialize]
  refine chain_seed R x i (fun j => P.z x j i) ?_ ?_
  · rw [last, h]
  intro j
  rw [step,map_add,map_add,h,P.constant,add_zero,map_sum]
  simp [P.diagonal,ite_mul]

theorem high {v : Option (Var X (fun _ : I => Fin (n+1))) → ℝ}
    (h₁ : ∀ j x i, High v 0 (P.shift j x i))
    (h₂ : ∀ j i k, High v 0 (P.trans j i k)) (x : X) :
    ∀ j i, High v 0 (P.z x j i) := by
  refine Fin.reverseInduction ?_ ?_
  · intro i
    rw [last]
    exact High.const _
  intro j ih i
  rw [step]
  exact ((High.const _).add (h₁ j x i)).add (High.sum (fun k _ => by
    simpa using (h₂ j i k).mul (ih k)))

end Run
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Run.seed
#print axioms Erdos137.Relative.Hermite.Run.high
