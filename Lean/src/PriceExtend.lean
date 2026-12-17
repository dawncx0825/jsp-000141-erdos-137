import PriceBatch

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {β : Type} [Finite β] {m n s r N : ℕ} [NeZero m] [NeZero n] [NeZero s] [NeZero r] [NeZero N]
  {R H : ℝ}

abbrev Tuple (L : Series u) (I : Sector) (β K : Type) [Finite β] [Field K] [NumberField K]
    (m : ℕ) [NeZero m] := BProbe L I (fun _ => β → ModO K m)

def front (H : ℝ) (h : s ∣ m) : Tuple L I β K m :=
  (tap H : Tuple L I β K s).pull (FlagOverlap.lower h)

theorem lower_twice (h : s ∣ m) (h' : m ∣ n) (Q : Tuple L I β K s) :
    (Q.pull (FlagOverlap.lower h)).pull (FlagOverlap.lower h') =
      Q.pull (FlagOverlap.lower (h.trans h')) := by
  rw [pull_pull]
  refine pull_congr _ (.of_forall fun i x => funext fun j => ?_)
  change down h i (down h' i (x j)) = down (h.trans h') i (x j)
  obtain ⟨y,hy⟩ := modO_surjective (x j)
  rw [← hy,down_modO,down_modO,down_modO]

theorem front_mono (hs : s ∣ N) (hN : N ∣ n) (hr : 0 ≤ R) (hR : R ≤ H) :
    (front R (hs.trans hN) : Tuple L I β K n) ≤ front H hN := by
  unfold front
  rw [← lower_twice hs hN]
  exact pull_mono _ ((le_tap (hr.trans hR)).mpr (((ceil_tap hr).pull hr _).mono hR))

theorem front_cap (hd : s ∣ m) (hH : 0 ≤ H) :
    (front H hd : Tuple L I β K m).cap =
      H * (Nat.card β * (Module.finrank ℚ K * log s)) := by
  rw [front,cap_pull _ _ (FlagOverlap.surj_lower _ hd),cap_tap hH,
    Nat.card_fun,ModO.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]

theorem extend_defect (hR : 0 ≤ R) (hH : R ≤ H) (hs : s ∣ r) (hr : r ∣ m)
    (hr' : r ∣ N) (hm : m ∣ n) (hN : N ∣ n)
    (Q : Tuple L I β K m) (hQ : Q ≤ front H (hs.trans hr) ⊔ front R hr)
    {gain : ℝ} (hc : gain ≤ Q.cap - (front H (hs.trans hr) : Tuple L I β K m).cap) :
    (front H hN).defect (Q.pull (FlagOverlap.lower hm)) ≤
      H * (Nat.card β * (Module.finrank ℚ K * (log N - log s))) - gain := by
  have h₀ := hR.trans hH
  have hl : Q.pull (FlagOverlap.lower hm) ≤ front H hN := by
    refine (pull_mono _ hQ).trans ?_
    rw [pull_sup,front,front,lower_twice,lower_twice]
    exact sup_le (front_mono (hs.trans hr') hN h₀ le_rfl) (front_mono hr' hN hR hH)
  rw [defect_of_ge hl,cap_pull _ _ (FlagOverlap.surj_lower _ hm),front_cap _ h₀]
  rw [front_cap _ h₀] at hc
  linarith only [hc]

end
end Erdos137.Price
#print axioms Erdos137.Price.extend_defect
