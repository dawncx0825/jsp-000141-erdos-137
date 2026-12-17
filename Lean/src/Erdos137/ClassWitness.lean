import Erdos137.SquareGrid

namespace Erdos137

/-- Bit 0 selects the side. The following bits select a prime width or a
roughness threshold. The unused tail always includes a positive sentinel. -/
private def coreDecode (n z : ℕ) : ℕ :=
  if z/2%4 = 0 then
    if singleReject n (z/8%64) then z/2^9 else 0
  else if z/2%4 = 1 then
    if singleReject n (z/8%16384) then z/2^17 else 0
  else if z/2%4 = 2 then
    if roughTest n (z/8%2^40) 256 (z/2^43%2^20) (z/2^63%2^14) then z/2^77 else 0
  else if z/8%2 = 0 then
    if roughTest n (z/16%2^50) 1024 (z/2^54%2^25) (z/2^79%2^17) then z/2^96 else 0
  else
    if roughTest n (z/16%2^70) 16384 (z/2^74%2^35) (z/2^109%2^24) then z/2^133 else 0

/-- Check one centre. The two small exceptions consume no bits. -/
def coreStep (N z : ℕ) : ℕ :=
  if N ≤ 3 then z else coreDecode (if z%2 = 0 then N-1 else N+1) z

theorem coreStepZero (N : ℕ) : coreStep N 0 = 0 := by
  unfold coreStep
  split
  · rfl
  · unfold coreDecode
    rw [ite_eq_left (by decide : (0:ℕ)/2%4 = 0)]
    split <;> rfl

private theorem coreDecodeBad (n z : ℕ) (hw : Weak n) (h : coreDecode n z ≠ 0) : False := by
  unfold coreDecode at h
  split at h
  · split at h
    · exact singleBad _ _ hw (by assumption)
    · contradiction
  split at h
  · split at h
    · exact singleBad _ _ hw (by assumption)
    · contradiction
  split at h
  · split at h
    · exact roughBad _ _ _ _ _ hw (by assumption)
    · contradiction
  split at h
  · split at h
    · exact roughBad _ _ _ _ _ hw (by assumption)
    · contradiction
  split at h
  · exact roughBad _ _ _ _ _ hw (by assumption)
  · contradiction

theorem coreStepSound (N z : ℕ) (h : coreStep N z ≠ 0) (hn : 2 ≤ N)
    (hm : Weak (N-1)) (hp : Weak (N+1)) : N=2 ∨ N=3 := by
  unfold coreStep at h
  split at h
  · omega
  · have hw : Weak (if z%2 = 0 then N-1 else N+1) := by
      split <;> assumption
    exact (coreDecodeBad _ _ hw h).elim

end Erdos137
