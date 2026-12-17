import PriceTurnTable
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [LinearOrder γ]
  (e : Fin 4 × γ → β) (p : ℕ → ℕ)

theorem turnTable_bump (he : Function.Injective e) (m : Fin 4) (σ : γ) (j : ℕ) :
    turnTable e p m.val (fun τ => (if τ ≤ σ then 1 else 0) + j) =
      fun l => turnTable e p m.val (fun τ => (if τ < σ then 1 else 0) + j) l +
        if l = e (m,σ) then 1 else 0 := by
  funext l
  by_cases hl : ∃ x, e x = l
  · obtain ⟨⟨i,τ⟩,rfl⟩ := hl
    rw [turnTable,turnTable,scatter_apply _ _ he,scatter_apply _ _ he]
    simp only [he.eq_iff,Prod.mk.injEq]
    by_cases hi : i=m
    · subst i
      rcases lt_trichotomy τ σ with h|h|h
      · simp [h,h.le,h.ne]
      · simp [h,add_comm]
      simp [h.le,h.not_ge,h.ne']
    simp [hi,show i.val ≠ m.val from fun h => hi (Fin.ext h)]
  simp [turnTable,scatter,hl,show l ≠ e (m,σ) from fun h => hl ⟨_,h.symm⟩]

theorem turnTable_end (m : ℕ) :
    turnTable e p m (fun _ => p m) = turnTable e p (m+1) (fun _ => 0) := by
  unfold turnTable
  congr 1
  funext x
  rcases lt_trichotomy x.1.val m with h|h|h
  · simp [h,Nat.lt_succ_of_lt h]
  · simp [h]
  simp [h.le,h.ne',show ¬ x.1.val < m+1 by omega]

theorem turnTable_start : turnTable e p 0 (fun _ => 0) = fun _ => 0 := by
  funext x;simp [turnTable,scatter]

theorem turnTable_four : turnTable e p 4 (fun _ => 0) =
    scatter e (fun x => p x.1.val) := by
  unfold turnTable
  congr 1
  funext x
  rw [ite_eq_left x.1.isLt]

end
end Erdos137.Price
#print axioms Erdos137.Price.turnTable_bump
