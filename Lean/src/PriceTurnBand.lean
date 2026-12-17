import PriceTurnRound
import PriceTurnMix
import PriceRowRaw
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

def turnAdd (n : ℕ) (w : ℝ) (m : Fin 4) :=
  (pulseLevel v.resPrime t m.val:ℝ) *
    ((∑ σ, turnMarginal n (Z (e (m,σ))) (w * v.resPrime.val^m.val))/(v.resPrime.val:ℝ)^m.val)

variable {B s e R Z} {q : E} (H : TurnRows B s e R Z (rowDelta v q))
  [LinearOrder (FirstFiber F v)]
  (U : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
  (V : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1)
  (n : ℕ)

include H in
theorem TurnRows.band (m : Fin 4) :
    DeckCharge s (fun l => rho n (R l))
      (turnDepth (turnTable e (pulseLevel v.resPrime t) m.val (fun _ => 0)) n)
      (turnDepth (turnTable e (pulseLevel v.resPrime t) (m.val+1) (fun _ => 0)) n)
      (bandRow B t m.val (U m.val) (V m.val) n q + turnAdd t e Z n w m) := by
  rw [← turnTable_end]
  exact deck_mix (fun j => turnDepth (turnTable e (pulseLevel v.resPrime t) m.val
    (fun _ => j)) n) (t / (v.resPrime.val:ℝ)^m.val) _ _ _ _
    (H.round t m (U m.val) n (by decide)) (H.round t m (V m.val) n (by decide))

include H in
theorem TurnRows.four :
    DeckCharge s (fun l => rho n (R l)) 0
      (turnDepth (scatter e (fun x => pulseLevel v.resPrime t x.1.val)) n)
      ((∑ m ∈ range 4, bandRow B t m (U m) (V m) n q) + ∑ m, turnAdd t e Z n w m) := by
  let c (m : ℕ) := bandRow B t m (U m) (V m) n q +
    if h : m < 4 then turnAdd t e Z n w ⟨m,h⟩ else 0
  have h := deck_path 4 (fun m => turnDepth
    (turnTable e (pulseLevel v.resPrime t) m (fun _ => 0)) n) c
    (s:=s) (R:=fun l => rho n (R l)) (by
      intro m hm
      simpa only [c,dite_eq_left hm] using H.band t U V n ⟨m,hm⟩)
  have hzero : turnDepth (β:=β) (fun _ => 0) n = 0 := by ext; simp [turnDepth]
  rw [turnTable_start,hzero,turnTable_four] at h
  have hc : (∑ m ∈ range 4, c m) =
      (∑ m ∈ range 4, bandRow B t m (U m) (V m) n q) + ∑ m, turnAdd t e Z n w m := by
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simp [c,sum_add_distrib]
  rw [hc] at h
  exact h

end
end Erdos137.Price
#print axioms Erdos137.Price.TurnRows.four
