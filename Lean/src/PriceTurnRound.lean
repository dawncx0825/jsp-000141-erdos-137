import PriceTurnBook
import PriceTurnOrder
import PriceTurnBump
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  {χ : ℂ_[v.resPrime]} {w : ℝ} (B : ∀ i, Wave S χ w i) (t : ℝ)
  {β : Type} [Fintype β] [DecidableEq β] (s : β → Slot v.resPrime E) (e : ActiveCore F v → β)
  (R : β → Matrix (Fin 2) (Fin 2) D.Q.R) (Z : β → ℝ) (δ : ℝ)

variable {B s e R Z δ} (H : TurnRows B s e R Z δ)
  [LinearOrder (FirstFiber F v)] (m : Fin 4) (σ : FirstFiber F v) {j : ℕ}
  (T : FullTurn (B m.val).B D.A (activePast B t m.val) σ j)

def turnMarginal (n : ℕ) (Z w : ℝ) :=
  ∑ i : Fin (n+1), (i.val:ℝ)*((i.val:ℝ)*Z+n/2*w)

include H T in
theorem TurnRows.advance (n : ℕ) (hj : j < 2) :
    DeckCharge s (fun l => rho n (R l))
      (turnDepth (turnCounts e t m σ j) n)
      (turnDepth (turnTable e (pulseLevel v.resPrime t) m.val
        (fun τ => (if τ ≤ σ then 1 else 0) + j)) n)
      ((T.raw n + index n * δ + turnMarginal n (Z (e (m,σ))) (w * v.resPrime.val^m.val))/
        (v.resPrime.val:ℝ)^m.val) := by
  obtain ⟨Y,hY,ha⟩ := H.book t m σ T hj
  rw [turnTable_bump _ _ H.inj]
  exact turn_value T hY H.one (H.atSlot m σ) (H.count t m σ j) (H.det m σ) ha n

include H in
theorem TurnRows.round (U : ∀ σ, FullTurn (B m.val).B D.A (activePast B t m.val) σ j)
    (n : ℕ) (hj : j < 2) :
    DeckCharge s (fun l => rho n (R l))
      (turnDepth (turnTable e (pulseLevel v.resPrime t) m.val (fun _ => j)) n)
      (turnDepth (turnTable e (pulseLevel v.resPrime t) m.val (fun _ => j+1)) n)
      (((∑ σ, ((U σ).raw n + index n * δ)) +
        ∑ σ, turnMarginal n (Z (e (m,σ))) (w * v.resPrime.val^m.val))/(v.resPrime.val:ℝ)^m.val) := by
  let d (A : Finset (FirstFiber F v)) :=
    turnDepth (turnTable e (pulseLevel v.resPrime t) m.val
      (fun τ => (if τ ∈ A then 1 else 0) + j)) n
  let c (σ : FirstFiber F v) :=
    ((U σ).raw n + index n * δ + turnMarginal n (Z (e (m,σ))) (w * v.resPrime.val^m.val))/
        (v.resPrime.val:ℝ)^m.val
  have hh : ∀ σ, DeckCharge s (fun l => rho n (R l))
      (d (univ.filter (· < σ))) (d (univ.filter (· ≤ σ))) (c σ) := by
    intro σ
    simpa only [d,c,turnCounts,levelAt,mem_filter,mem_univ,true_and] using!
      H.advance t m σ (U σ) n hj
  have he := deck_sorted d c hh
  simp only [d,c,mem_univ,ite_true,notMem_empty,ite_false,zero_add,
    Nat.add_comm 1 j,← sum_div,sum_add_distrib] at he
  simpa only [sum_add_distrib] using he

end
end Erdos137.Price
#print axioms Erdos137.Price.TurnRows.round
