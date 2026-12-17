import UpChebPolarCRT
import UpPolarReduce
import UpPolarResidue
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Function
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {n M : ℕ}
  (v : I → FinPlace K)
open Erdos137.Scalar.Frame.Cold.Prior
open Real Module


variable (h : Injective (fun i => (v i).resPrime.val))
    (u : Fin n → I) (R : Matrix (Fin n) (Fin n) (𝓞 K))
    (hd : ∀ i, R i i = ((v (u i)).resPrime.val : 𝓞 K))

abbrev orbitMap (j : I × Gal(K/ℚ)) := Ideal.Quotient.mk (orbitIdeal v j)
include h hd in
theorem orbit_zero (hu : Injective u) (j : Fin n) (g : Gal(K/ℚ)) (i : Fin n) :
    (R.map (orbitMap v (u j,g))) i i = 0 ↔ i = j := by
  rw [Matrix.map_apply,hd,orbitMap,Ideal.Quotient.eq_zero_iff_mem,orbitIdeal,
      FinPlace.natCast_mem,FinPlace.resPrime_smul]
  rw [Nat.prime_dvd_prime_iff_eq (v (u j)).resPrime.property (v (u i)).resPrime.property]
  exact ⟨fun e => (hu (h e)).symm,fun e => by rw [e]⟩

include h hd in
theorem orbit_match (hu : Injective u) (hl : R.IsLowerTriangular) (j : Fin n)
    (g : Gal(K/ℚ)) (d : ℕ → ℝ) (ha : Antitone d) (hn : ∀ i, 0 ≤ d i) :
    letI := Ideal.Quotient.field (orbitIdeal v (u j,g))
    ∃ (a : Fin n → Fin n → orbitField v (u j,g)) (k : Fin n → ℕ),
      (∀ i, residueMatch (R.map (orbitMap v (u j,g))) d i (a i) (k i)) ∧
      (∑ i, (d (k i)-d (i.val+1))/2) = (d 0-d (j.val+1))/2 := by
  letI := Ideal.Quotient.field (orbitIdeal v (u j,g))
  exact residue_match _ j (reduced_triangle _ _ hl) (orbit_zero v h u R hd hu j g) d ha hn

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.orbit_match
