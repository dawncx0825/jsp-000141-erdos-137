import PriceTurnTable
import PriceTurns
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  {χ : ℂ_[v.resPrime]} {w : ℝ} (B : ∀ i, Wave S χ w i) (t : ℝ)
  {β : Type} [Fintype β] (s : β → Slot v.resPrime E) (e : ActiveCore F v → β)
  (R : β → Matrix (Fin 2) (Fin 2) D.Q.R) (Z : β → ℝ) (δ : ℝ)

structure TurnRows : Prop where
  one : Function.Injective s
  inj : Function.Injective e
  atSlot : ∀ m σ, s (e (m,σ)) = (m.val,σ.val)
  live : ∀ l, D.Q.ev (s l) (R l).det ≠ 0
  det : ∀ m σ, price (D.Q.ev (s (e (m,σ))) (R (e (m,σ))).det) =
    Z (e (m,σ)) + w * (v.resPrime.val:ℝ)^m.val
  agree : ∀ m σ, ∃ h : D.Q.R, D.Q.ev (s (e (m,σ))) h ≠ 0 ∧
    price (D.Q.ev (s (e (m,σ))) h) = Z (e (m,σ)) + δ ∧
    ∀ a b : D.Q.R, D.Q.eta (s (e (m,σ)))^2 ∣
      D.Q.teich m.val (B m.val).y * (R (e (m,σ)) 0 0 * a + R (e (m,σ)) 0 1 * b) -
        h * (B m.val).B.liftedRow D.A a b

variable {B s e R Z δ} (H : TurnRows B s e R Z δ)
  [LinearOrder (FirstFiber F v)] (m : Fin 4) (σ : FirstFiber F v) {j : ℕ}
  (T : FullTurn (B m.val).B D.A (activePast B t m.val) σ j)

def turnCounts (e : ActiveCore F v → β) (t : ℝ) (m : Fin 4)
    (σ : FirstFiber F v) (j : ℕ) :=
  turnTable e (pulseLevel v.resPrime t) m.val (levelAt σ j)

include H in
theorem TurnRows.count (j : ℕ) : turnCounts e t m σ j (e (m,σ)) = j := by
  rw [turnCounts,turnTable_new _ _ H.inj]
  simp [levelAt]

include H T in
theorem TurnRows.product :
    (columnPair T.M).det = ∏ l, D.Q.eta (s l)^turnCounts e t m σ j l := by
  rw [columnPair_det,T.det,turnCounts,turnTable_prod _ _ H.inj _ (fun i τ => D.Q.eta (i,τ.val))
    (fun i τ => by rw [H.atSlot]),← mul_assoc,← mul_prod_erase univ
      (fun τ => D.Q.eta (m.val,τ.val)^levelAt σ j τ) (mem_univ σ)]
  simp [levelAt,activePast,Past.factor,pulseLevel]

include H in
theorem TurnRows.divides {i : Fin 4} {τ : FirstFiber F v} {a b : D.Q.R} {u : ℕ}
    (hu : u ≤ 2) (h : D.Q.eta (i.val,τ.val)^u ∣ (B i.val).B.liftedRow D.A a b) :
    D.Q.eta (s (e (i,τ)))^u ∣ R (e (i,τ)) 0 0 * a + R (e (i,τ)) 0 1 * b := by
  obtain ⟨d,_,_,hd⟩ := H.agree i τ
  have hy : D.Q.ev (s (e (i,τ))) (D.Q.teich i.val (B i.val).y) ≠ 0 := by
    rw [H.atSlot,D.Q.ev_teich _ _ _ (B i.val).hy.2]
    exact norm_pos_iff.mp (B i.val).hy.1
  apply eta_of_mul hy
  apply (dvd_sub_left ?_).mp ((pow_dvd_pow _ hu).trans (hd a b))
  rw [H.atSlot]
  exact dvd_mul_of_dvd_right h _

end
end Erdos137.Price
#print axioms Erdos137.Price.TurnRows.divides
