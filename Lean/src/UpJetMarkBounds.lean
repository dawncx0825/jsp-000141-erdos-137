import UpJetMarkMesh
import UpJetMarkPass
import UpJetGridPast
namespace Erdos137.PrimeSplit.Placement
open NumberField Filter Finset Real Erdos137.Up.Calendar Erdos137.Up
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k e G D : ℕ} {p₀ : Nat.Primes}
    {C : ℝ} {p : Option (Fin (k+1)) → Nat.Primes}
    {I : Fin (k+1) → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j))
    (a : Allocation K C D G e p₀ (ordinary p) (volume A))
    (hr : 0 < ordinary p 0) (hs : ∀ j i, (A j).start i < ordinary p 0)
    (s : Fin (k+1))

theorem local_count :
    Fintype.card (LocalSlots A a s) ≤ Fintype.card (I s) + Fintype.card (Extras A a) := by
  unfold LocalSlots Pattern.Slots Extras
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Fintype.card_le_of_injective runMap runMap_injective) _) _

theorem slot_width (he : 0 < e) (hz : volume A 0 = 0) (u : LocalSlots A a s) :
    Pattern.lengths A hr hs s (a.width s) u ≤ ordinary p s := by
  have hsum := Pattern.lengths_total A hr hs s (a.width s)
  refine (single_le_sum (f:=Pattern.lengths A hr hs s (a.width s))
    (fun l _ => (slot_pos A a hr hs s l).le) (mem_univ u)).trans_eq ?_
  exact hsum.trans (a.fit s he hz).symm

theorem placed_bounds (he : 0 < e) (hz : volume A 0 = 0)
    (h₀ : ordinary p 0 ≤ (G:ℝ)/4) (h₁ : ordinary p s ≤ (G:ℝ)/4)
    {x y c t₀ : ℝ} {t : Extras A a → ℝ}
    (hc : -(G:ℝ)/2 + eps G ≤ c) (hc' : c ≤ 0)
    (hbase : x ≤ t₀ ∧ t₀ ≤ y) (ht : ∀ r, x ≤ t r ∧ t r ≤ y)
    (u : LocalSlots A a s) :
    x-(G:ℝ)/2 + eps G ≤ log (placed A a hr hs s c t₀ t u).lo ∧
    log (placed A a hr hs s c t₀ t u).hi ≤ y+(G:ℝ)/2 := by
  have han : x ≤ anchor A a s t₀ t u ∧ anchor A a s t₀ t u ≤ y + (G:ℝ)/4 := by
    have hh (r) : x ≤ t r ∧ t r ≤ y+(G:ℝ)/4 :=
      ⟨(ht r).1,(ht r).2.trans (le_add_of_nonneg_right (by positivity))⟩
    rcases u with i | (q|r)
    · exact ⟨hbase.1.trans (le_add_of_nonneg_right ((A s).nn i)),
        add_le_add hbase.2 ((hs s i).le.trans h₀)⟩
    · exact hh (.inl q)
    exact hh (.inr (runMap r))
  have hw := (placed_len A a hr hs s c t₀ t u).le.trans
    ((slot_width A a hr hs s he hz u).trans h₁)
  rw [Band.len_eq,placed_log] at hw
  rw [placed_log]
  constructor
  · linarith only [hc,han.1]
  linarith only [hc',han.2,hw]

end
end Erdos137.PrimeSplit.Placement
open Erdos137.PrimeSplit.Placement
#print axioms local_count
#print axioms slot_width
#print axioms placed_bounds
