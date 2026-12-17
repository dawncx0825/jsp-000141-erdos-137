import PriceCoreOrder
namespace Erdos137.Price
open NumberField Erdos137.Relative Erdos364.Relative Finset Module Scalar Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2) (v : FinPlace E)
  (P : Prism v.resPrime E) {r : ℕ} (hr : 3 ≤ r)
  (g : Branch E r → Gal(E/F)) (z : Fin 2 → 𝓞 E)

def principalOrder (N X : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (l : Branch E r) :=
  selectedOrder N X ((baseEquiv hF).symm l.2).2 (level_ge v ht ht' l.1.val)

theorem selected_refilled (hz : (z 0:E) ≠ 0) (N X : ℕ) (hX : 9 ≤ (X:ℝ))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (B : Refill v hr F X (2*N) t) :
    let H := seedOrder v hr F (2*N) t
    let J := principalOrder hF v (r:=r) N X ht ht'
    let c := markFee v P g z (2*N)
    DeckCharge (realSlot v) (prismMark v P g z (2*N)) H J
      (principalFee J c - principalFee H c + ((2*N:ℕ)+1:ℝ)*B.cost P) := by
  intro H J c
  have hd (l) : (∑ i, H l i) = Fintype.card (Fin (2*N+1)) * B.m 0 l := by
    rw [B.first]
    exact seed_sum v hr N t l
  have hp := refill_all (realSlot v) (prismMark v P g z (2*N)) H c
    (realSlot_inj v) (prismMark_live v P g z (2*N) hz) B.r B.m B.k B.next hd
    (prismMark_price v P g z (2*N))
  have he : (fun l i => H l i + (B.m B.r l - B.m 0 l)) = J := by
    rw [B.first,B.last]
    exact funext fun l => funext fun i => (selected_seed hF v hr N X hX ht ht' l i).symm
  rw [he,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hp
  exact hp

theorem selected_charged (hz : (z 0:E) ≠ 0) (N X : ℕ) (hX : 9 ≤ (X:ℝ))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (B : Refill v hr F X (2*N) t)
    (a : ℝ)
    (h : DeckCharge (realSlot v) (prismMark v P g z (2*N)) 0 (seedOrder v hr F (2*N) t)
      (a + principalFee (seedOrder v hr F (2*N) t) (markFee v P g z (2*N)))) :
    let J := principalOrder hF v (r:=r) N X ht ht'
    DeckCharge (realSlot v) (prismMark v P g z (2*N)) 0 J
      (a + ((2*N:ℕ)+1:ℝ)*B.cost P + principalFee J (markFee v P g z (2*N))) := by
  intro J
  refine (h.chain (selected_refilled hF v P hr g z hz N X hX ht ht' B)).weak ?_
  unfold J
  exact le_of_eq (by ring)
end
end Erdos137.Price
#print axioms Erdos137.Price.selected_charged
