import PriceFlagCost
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (v : FinPlace E) (P : Prism v.resPrime E) {χ : ℂ_[v.resPrime]} {w : ℝ}
  (hw : 0 ≤ w) (hχ : ‖χ‖ = Real.exp (-w)) {r : ℕ} (hr : 3 ≤ r)
  (z : Fin 2 → 𝓞 E) (f : Flag F)

include hw hχ in
theorem flag_refilled (hz : (z 0:E) ≠ 0) (N X : ℕ) (hX : 9 ≤ (X:ℝ))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (B : Refill v hr F X (2*N) t) :
    let H := seedOrder v hr F (2*N) t
    let J := principalOrder hF v (r:=r) N X ht ht'
    let c := flagFee hF v P z w (2*N) (r:=r)
    DeckCharge (realSlot v) (flagSym hF v P z f χ (2*N)) H J
      (principalFee J c - principalFee H c + ((2*N:ℕ)+1:ℝ)*B.cost P) := by
  intro H J c
  have hd (l) : (∑ i, H l i) = Fintype.card (Fin (2*N+1)) * B.m 0 l := by
    rw [B.first]
    exact seed_sum v hr N t l
  have hp := refill_all (realSlot v) (flagSym hF v P z f χ (2*N)) H c
    (realSlot_inj v) (flagSym_live hF v P hw hχ z f hz (2*N)) B.r B.m B.k B.next hd
    (flagFee_sum hF v P hw hχ z f hz (2*N))
  have he : (fun l i => H l i + (B.m B.r l - B.m 0 l)) = J := by
    rw [B.first,B.last]
    exact funext fun l => funext fun i => (selected_seed hF v hr N X hX ht ht' l i).symm
  rw [he,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hp
  exact hp

variable {v z f} {D : LocalPair F E v.resPrime} {S : Selected v D z f}
  {b : 𝓞 F} (hf : f.Fits b v (fun i => (z i:E)))
  [LinearOrder (FirstFiber F v)]

include hw hχ hf in
theorem flag_selected {q : E} (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q)
    (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (B : ∀ i, Wave S χ w i)
    (U : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
    (V : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1)
    (J : Refill v hr F X (2*N) t) :
    let d := principalOrder hF v (r:=r) N X ht ht'
    let a := (∑ m ∈ range 4, bandRow B t m (U m) (V m) (2*N) q) + ((2*N:ℕ)+1:ℝ)*J.cost D.Q
    DeckCharge (realSlot v) (flagSym hF v D.Q z f χ (2*N)) 0 d
      (a + principalFee d (markFee v D.Q (flagConj hF) z (2*N)) +
        (depthSum d:ℝ)*(((2*N:ℕ):ℝ)/2*w)) := by
  intro d a
  have hh := (flag_turns hF hw hχ hr hf hz hq B).seed t U V (2*N)
  have he : turnDepth (scatter (embedCore (F:=F) v hr)
      (fun x => pulseLevel v.resPrime t x.1.val)) (2*N) = seedOrder v hr F (2*N) t :=
    funext fun l => funext fun i => Nat.mul_comm _ _
  dsimp only at hh
  rw [he] at hh
  have h := flag_refilled hF v D.Q hw hχ hr z f hz N X hX ht ht' J
  apply (hh.chain h).weak
  change _ ≤ (_ + principalFee _ (flagFee hF v D.Q z w (2*N))) +
    (principalFee d (flagFee hF v D.Q z w (2*N)) - _ + _)
  rw [flagFee_clear hF v D.Q z (2*N) d w]
  unfold a flagFee
  exact le_of_eq (by ring)

end
end Erdos137.Price
#print axioms Erdos137.Price.flag_selected
