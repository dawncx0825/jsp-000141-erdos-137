import PriceTurnRows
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

variable {B s e R Z δ} (H : TurnRows B s e R Z δ)
  [LinearOrder (FirstFiber F v)] (m : Fin 4) (σ : FirstFiber F v) {j : ℕ}
  (T : FullTurn (B m.val).B D.A (activePast B t m.val) σ j)

include H T in
theorem TurnRows.annihilate (hj : j < 2) (l : β) {a b : D.Q.R} (hab : T.M.spans a b) :
    D.Q.eta (s l)^turnCounts e t m σ j l ∣ R l 0 0 * a + R l 0 1 * b := by
  by_cases hn : turnCounts e t m σ j l = 0
  · simp [hn]
  obtain ⟨i,τ,hi,rfl⟩ := turnTable_cases _ _ _ _ hn
  obtain ⟨hx,hy⟩ := (T.kern a b).mp hab
  unfold turnCounts
  rcases hi.eq_or_lt with he|hi
  · have := Fin.ext he
    subst i
    rw [turnTable_new _ _ H.inj]
    exact H.divides (by unfold levelAt;split <;> omega) (hx τ)
  rw [turnTable_old _ _ H.inj _ _ _ hi]
  exact H.divides (by unfold pulseLevel bandLevel;split_ifs <;> omega) (hy ⟨_,hi⟩ τ)

include H T in
theorem TurnRows.vanish (hj : j < 2) (l : β) (i : Fin 2) :
    D.Q.eta (s l)^turnCounts e t m σ j l ∣ (R l * columnPair T.M) 0 i := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  apply H.annihilate t m σ T hj l
  fin_cases i
  · exact ⟨1,0,by simp [columnPair],by simp [columnPair]⟩
  exact ⟨0,1,by simp [columnPair],by simp [columnPair]⟩

include H T in
set_option maxHeartbeats 800000 in
theorem TurnRows.book (hj : j < 2) :
    ∃ Y, SymBook D.Q s (turnCounts e t m σ j) R Y (columnPair T.M) (e (m,σ)) ∧
      price (D.Q.ev (s (e (m,σ))) (Y (e (m,σ)) 0 0)) =
        price (D.Q.ev (m.val,σ.val) T.H.a) + Z (e (m,σ)) + δ - (B m.val).B.L +
          w * v.resPrime.val^m.val/2 := by
  obtain ⟨d,hn,hz,hd⟩ := H.agree m σ
  have hy : D.Q.ev (s (e (m,σ))) (D.Q.teich m.val (B m.val).y) = (B m.val).y := by
    rw [H.atSlot,D.Q.ev_teich _ _ _ (B m.val).hy.2]
  have hy' := hy.trans_ne (norm_pos_iff.mp (B m.val).hy.1)
  have hx (a b u : D.Q.R) (h : (B m.val).B.liftedRow D.A a b =
      D.Q.eta (m.val,σ.val)^j * u) :
      D.Q.eta (s (e (m,σ)))^(turnCounts e t m σ j (e (m,σ))+1) ∣
        D.Q.teich m.val (B m.val).y * (R (e (m,σ)) 0 0 * a + R (e (m,σ)) 0 1 * b) -
        D.Q.eta (s (e (m,σ)))^turnCounts e t m σ j (e (m,σ))*(d*u) := by
    rw [H.count]
    apply (pow_dvd_pow _ (show j+1 ≤ 2 by omega)).trans
    have hh := hd a b
    rw [h,mul_left_comm d,← H.atSlot] at hh
    exact hh
  have he : D.Q.ev (s (e (m,σ))) (d*T.H.b) = 0 := by rw [map_mul,H.atSlot,T.H.gone,mul_zero]
  obtain ⟨Y,hY,h₀⟩ := divided_book H.live (H.product t m σ T) (H.vanish t m σ T hj) hy'
    (u:=d*T.H.a) (by rw [Matrix.mul_apply,Fin.sum_univ_two];exact hx _ _ _ T.H.left)
    (by rw [Matrix.mul_apply,Fin.sum_univ_two];exact hx _ _ _ T.H.right) he
  refine ⟨Y,hY,?_⟩
  rw [map_mul] at h₀
  have hh : D.Q.ev (s (e (m,σ))) T.H.a ≠ 0 := by rw [H.atSlot];exact T.H.live
  have h₁ := (mul_ne_zero_iff.mp (h₀.trans_ne (mul_ne_zero hn hh))).2
  have h₂ := congrArg price h₀
  rw [price_mul hy' h₁,price_mul hn hh,hz,hy,price] at h₂
  rw [(B m.val).norm]
  rw [H.atSlot] at h₂ ⊢
  linarith only [h₂]

end
end Erdos137.Price
#print axioms Erdos137.Price.TurnRows.book
