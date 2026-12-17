import PriceTurnBand
import PriceRefilled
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

def turnFee {p : Nat.Primes} (s : β → Slot p E) (Z : β → ℝ) (n : ℕ) (w : ℝ)
    (l : β) (i : Fin (n+1)) :=
  (i.val:ℝ) * (Z l / (p.val:ℝ)^(s l).1) + n/2*w

variable {B s e R Z} {q : E} (H : TurnRows B s e R Z (rowDelta v q))

include H in
theorem TurnRows.sums (n : ℕ) :
    (∑ m, turnAdd t e Z n w m) =
      principalFee (turnDepth (scatter e (fun x => pulseLevel v.resPrime t x.1.val)) n)
        (turnFee s Z n w) := by
  simp only [principalFee,turnDepth,Nat.cast_mul,mul_assoc,← mul_sum]
  rw [scatter_sum _ _ H.inj,Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [turnAdd,sum_div,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [turnMarginal,sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [turnFee,H.atSlot]
  dsimp
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  field_simp

variable [LinearOrder (FirstFiber F v)]
  (U : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
  (V : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1)
  (n : ℕ)

include H in
theorem TurnRows.seed :
    let d := turnDepth (scatter e (fun x => pulseLevel v.resPrime t x.1.val)) n
    DeckCharge s (fun l => rho n (R l)) 0 d
      ((∑ m ∈ range 4, bandRow B t m (U m) (V m) n q) + principalFee d (turnFee s Z n w)) := by
  have h := H.four t U V n
  rw [H.sums t n] at h
  exact h

end
end Erdos137.Price
#print axioms Erdos137.Price.TurnRows.seed
