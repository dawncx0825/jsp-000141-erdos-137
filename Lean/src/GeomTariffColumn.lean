import OAI.NumberTheory.Beal.PowerPrice.Penalty

/- S §A5, telescoping a whole cascade column. The finite cutoff error
   exp(-2C)/2 is kept exactly as in the OAI expectation envelope. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal.PowerPrice Finset Real

def entropy (p : ℝ) := p * (log p - eulerMascheroniConstant) / 2
def edgeFee (p q L U : ℝ) := entropy p - entropy q - (p*L + q*U)

theorem column {n : ℕ} (p L U : Fin (n+1) → ℝ) (C : ℝ)
    (hL : L (Fin.last n) = log (p (Fin.last n)) / 2)
    (hU : U 0 = C) :
    p (Fin.last n) / 2 - (∑ i, p i * (L i + U i)) + G (exp (-2*C)) (0,p 0) =
      (∑ i : Fin n, edgeFee (p i.castSucc) (p i.succ) (L i.castSucc) (U i.succ)) +
      (1-eulerMascheroniConstant) * p (Fin.last n) / 2 + exp (-2*C) / 2 := by
  have h := Fin.sum_univ_succ (fun i => entropy (p i))
  rw [Fin.sum_univ_castSucc (fun i => entropy (p i))] at h
  have hsum : (∑ i, p i * (L i + U i)) =
      (∑ i : Fin n, p i.castSucc * L i.castSucc) + p (Fin.last n) * L (Fin.last n) +
      (p 0 * U 0 + ∑ i : Fin n, p i.succ * U i.succ) := by
    simp only [mul_add,sum_add_distrib]
    rw [Fin.sum_univ_castSucc (fun i => p i * L i),Fin.sum_univ_succ (fun i => p i * U i)]
  rw [hsum,hL,hU]
  simp only [edgeFee,sum_sub_distrib,sum_add_distrib,G,add_zero,log_exp]
  simp only [entropy] at h ⊢
  linear_combination -h

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.column
