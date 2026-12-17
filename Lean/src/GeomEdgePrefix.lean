import GeomEdgeTrial
import GeomScoreWarp

/- S §A3 prefix substitution. The recursion is reversed on specialization,
   after all local corrections have disappeared, with no divisions by V. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton MvPolynomial
open scoped Classical

variable {n : ℕ} {A X I : Type} [Field A] [Fintype I]
  (R : Rig A X (fun _ : I => Fin (n+1)))

theorem telescope {D : Type} [CommRing D] (V a z : Fin (n+1) → D)
    (last : z (Fin.last n) = a (Fin.last n))
    (step : ∀ j : Fin n, z j.castSucc = a j.castSucc + V j.succ * z j.succ) :
    V 0 * z 0 = ∑ j, (∏ k ∈ Iic j, V k) * a j := by
  let y (j : Fin (n+1)) := (∏ k ∈ Iic j, V k) * z j
  have h (j : Fin n) : (∏ k ∈ Iic j.castSucc, V k) * a j.castSucc =
      y j.castSucc - y j.succ := by
    have hp : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ ∉ Iic j.castSucc := by simp [Fin.le_def]
    dsimp only [y]
    rw [hp, prod_insert hn, step j]
    ring
  have h0 : y 0 = V 0 * z 0 := by
    have hp : Iic (0 : Fin (n+1)) = {0} := by ext k; simp
    simp [y,hp]
  have hs := Fin.sum_univ_succ y
  rw [Fin.sum_univ_castSucc y] at hs
  rw [Fin.sum_univ_castSucc,← last,← h0]
  simp_rw [h, sum_sub_distrib]
  change y 0 = _ - _ + y (Fin.last n)
  linear_combination -hs

def chain : Wired A X (fun _ : I => Fin (n+1)) where
  toRig := R
  path _ j := Iic j

def wire (i : I) (j : Fin (n+1)) : Var X (fun _ : I => Fin (n+1)) :=
  .inl ⟨i,j⟩

abbrev EdgePoly (A X I : Type) [Field A] (n : ℕ) :=
  MvPolynomial (Option (Var X (fun _ : I => Fin (n+1)))) A

omit [Fintype I] in
theorem chain_seed (x : X) (i : I) (z : Fin (n+1) → EdgePoly A X I n)
    (last : specialize (z (Fin.last n)) = C (R.coeff i (Fin.last n) x))
    (step : ∀ j : Fin n, specialize (z j.castSucc) =
      C (R.coeff i j.castSucc x) + MvPolynomial.X (wire i j.succ) * specialize (z j.succ)) :
    MvPolynomial.X (wire i (0 : Fin (n+1))) * specialize (z 0) = (chain R).poly i x :=
  telescope (fun j => MvPolynomial.X (wire i j))
    (fun j => C (R.coeff i j x)) (fun j => specialize (z j)) last step

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.chain_seed
