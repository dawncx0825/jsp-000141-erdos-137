import Erdos137.SmallValid
import Erdos137.SmallLogs
import Erdos137.MidNat

namespace Erdos137.Beal

def digits8 (z i : ℕ) := z / 100000000^i % 100000000

def sweep (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => sweep f n && f (n+1)

theorem swept {f : ℕ → Bool} {m : ℕ} (h : sweep f m = true) (i : ℕ) (hi : i ≤ m) :
    f i = true := by
  induction m with
  | zero => rwa [show i = 0 by omega]
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with e|e
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

def bill (m : ℕ) (D : ℕ → ℕ) := tally (fun p => D p * price p) (m+1)

def shortOK (m : ℕ) (u v D : ℕ → ℕ) : Prop :=
  sweep (fun i => decide (70000 ≤ u i ∧ u i ≤ 180000 ∧ pointOK m i (u i) (v i))) m = true ∧
  sweep (fun p => if 2 ≤ p ∧ factor p = p then
    sweep (fun J => decide (activeCost m p J v ≤ D p ∧
      (m+1 < p^2 → residueCost m p J v ≤ D p))) m else true) m = true ∧
  1840000 ≤ tally v (m+1) ∧
  1840000*12470 + bill m D < tally v (m+1)*12470 + 512000000

instance (m : ℕ) (u v D : ℕ → ℕ) : Decidable (shortOK m u v D) := by
  unfold shortOK
  infer_instance

theorem readPoint {m : ℕ} {u v D : ℕ → ℕ} (h : shortOK m u v D) (i : ℕ) (hi : i ≤ m) :
    70000 ≤ u i ∧ u i ≤ 180000 ∧ pointOK m i (u i) (v i) :=
  of_decide_eq_true (swept h.1 i hi)

theorem readLoss {m : ℕ} {u v D : ℕ → ℕ} (h : shortOK m u v D) (hm : m ≤ 33) :
    ValidLoss m (fun i => (v i : ℝ)/1000000) (fun p => (D p : ℝ)/1000000) := by
  apply smallValid m v D hm
  intro p hp hpm J hJ
  have ht := swept h.2.1 p hpm
  rw [ite_eq_left (And.intro hp.two_le (factor_prime p hp))] at ht
  exact of_decide_eq_true (swept ht J hJ)

end Erdos137.Beal
