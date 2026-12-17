import Erdos137.ClassPellRows
import Erdos137.SquareGrid

namespace Erdos137

private def pellPrimes : List ℕ := [7, 19, 23, 41, 47, 71, 73, 103, 241, 337, 383, 409, 457, 643, 1153, 2399, 2713, 4513, 4799]

private def pellRough : List (ℕ × ℕ × ℕ) := [
  (318781, 564, 68),
  (9706147262707421, 98519781, 213312),
  (65521, 255, 40),
  (478361323441, 691636, 7820),
  (23761, 154, 28),
  (22358088721, 149526, 2817),
  (21036680962799041, 145040273, 276052),
  (865363201999, 930248, 9529),
  (68689595567, 262086, 4095),
  (13325427460799, 3650400, 23707)]

private def pellEndOK (N : ℕ) : Bool :=
  decide (N = 2 ∨ N = 3) ||
    (pellPrimes.any (singleReject (N-1)) ||
      pellRough.any (fun w => roughTest (N-1) w.1 2048 w.2.1 w.2.2))

private theorem pellEndSound (N : ℕ) (h : pellEndOK N = true) (hm : Weak (N-1)) :
    N = 2 ∨ N = 3 := by
  simp only [pellEndOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨p,_,hp⟩ | ⟨w,_,hw⟩
  · exact h
  · exact (singleBad _ _ hm hp).elim
  · exact (roughBad _ _ _ _ _ hm hw).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem pellEndsChecked : pellRows.all (fun r =>
    r.allowed.all (fun x => pellEndOK (r.A*x^2))) = true := by decide +kernel

/-- For these specific Pell candidates the lower neighbour alone suffices. -/
theorem pellRowMinus (r : PellRow) (hr : r ∈ pellRows) (x : ℕ) (hx : x ∈ r.allowed)
    (hm : Weak (r.A*x^2-1)) : r.A*x^2 = 2 ∨ r.A*x^2 = 3 :=
  pellEndSound _ (List.all_eq_true.mp (List.all_eq_true.mp pellEndsChecked r hr) x hx) hm

theorem pellRowEnd (r : PellRow) (hr : r ∈ pellRows) (x : ℕ) (hx : x ∈ r.allowed)
    (_hn : 2 ≤ r.A*x^2) (hm : Weak (r.A*x^2-1)) (_hp : Weak (r.A*x^2+1)) :
    r.A*x^2 = 2 ∨ r.A*x^2 = 3 :=
  pellRowMinus r hr x hx hm

end Erdos137
