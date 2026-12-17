import Erdos137.ClassCube
import Erdos137.ClassSplitTile

namespace Erdos137.Cube

/-- The low bit distinguishes a proper factor from a prime-cube hint.
Primality is required only in the soundness theorem. -/
def batchStep (A R mask u z : ℕ) : ℕ :=
  let p := unit6 u
  if z%2 = 0 then
    let d := z/2%2048
    if 1 < d ∧ d < p ∧ p%d = 0 then z/4096 else 0
  else if z%4 = 1 then check A R mask p 0 (z/4)
  else check A R mask p (z/4%2^64) (z/2^66)

def batch (A R mask lo hi z : ℕ) :=
  walk (batchStep A R mask) lo (hi-lo) z

def Batch (A R mask lo hi : ℕ) : Prop :=
  ∀ u : ℕ, lo ≤ u → u < hi → (unit6 u).Prime → 5 ≤ unit6 u → Done A R mask (unit6 u)

theorem batchZero (A R mask u : ℕ) : batchStep A R mask u 0 = 0 := by
  simp [batchStep]

theorem batchSound {A R mask lo hi z : ℕ} (h : batch A R mask lo hi z ≠ 0) :
    Batch A R mask lo hi := by
  intro u hl hu hp h5
  obtain ⟨w,hw⟩ := (walkSound _ (batchZero A R mask) lo (hi-lo) z h).2 u hl (by omega)
  unfold batchStep at hw
  dsimp only at hw
  split at hw
  · split at hw
    · rename_i hd
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd.2.2)
      omega
    · contradiction
  · split at hw <;> exact sound hp h5 hw

theorem batchJoin {A R mask lo mid hi : ℕ}
    (left : Batch A R mask lo mid) (right : Batch A R mask mid hi) :
    Batch A R mask lo hi := by
  intro u hl hu
  by_cases h : u < mid
  · exact left u hl h
  · exact right u (by omega) hu

theorem batchOne {A R mask lo : ℕ}
    (h : (unit6 lo).Prime → 5 ≤ unit6 lo → Done A R mask (unit6 lo)) :
    Batch A R mask lo (lo+1) := by
  intro u hl hu
  rw [show u = lo by omega]
  exact h

theorem batchFinish {A R mask P : ℕ} (h : Batch A R mask 1 (P/3+1)) :
    CubePart A R mask P := by
  intro p hp h5 hu
  have hc : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · exact (show ¬ 5 ∣ 6 by decide) hd
    · exact (show ¬ Nat.Prime 6 by decide) hp
  have hh := h (p/3) (by omega) (by omega)
  rw [unit6All _ hc] at hh
  exact hh hp h5

end Erdos137.Cube
#print axioms Erdos137.Cube.batchSound
#print axioms Erdos137.Cube.batchFinish
