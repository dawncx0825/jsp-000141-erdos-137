import ShiftConvolution
import ShiftRank

namespace Erdos137.Shift
open Real Set
noncomputable section

structure Slot where
  M : ℕ
  j : ℕ
  lo : 1 ≤ j
  valid : (M = 1 ∧ j = 1) ∨ (M.Prime ∧ j < M)

namespace Slot
variable (s : Slot) {A B X u : ℝ}

def α := (s.j:ℝ)/s.M
def premium := (s.M:ℝ)*log s.M/(s.M-1:ℝ)

lemma pos : 1 ≤ s.M := by
  rcases s.valid with h|h
  · exact h.1.ge
  exact h.1.pos

lemma pos_real : (0:ℝ) < s.M := by exact_mod_cast s.pos

lemma mem : s.α ∈ Ioc (0:ℝ) 1 := by
  have hj : (0:ℝ) < s.j := by exact_mod_cast s.lo
  refine ⟨div_pos hj s.pos_real,(div_le_one s.pos_real).mpr ?_⟩
  have h : s.j ≤ s.M := s.valid.elim (fun h => by rw [h.1,h.2]) (fun h => h.2.le)
  exact_mod_cast h

lemma offset_eq (A B : ℝ) : offset s.M A B = coreLog s.α A B := by
  rcases s.valid with h|h
  · simp [α,offset,coreLog,h.1,h.2]
  have hm : (1:ℝ) < s.M := by exact_mod_cast h.1.one_lt
  have ha : s.α < 1 := (div_lt_one s.pos_real).mpr (by exact_mod_cast h.2)
  simp [offset,coreLog,hm.ne',ha.ne]

def finite (A B X u : ℝ) :=
  if s.M = 1 then -ordinaryLower A B u - ordinaryUpper A B X u
  else centerRow s.M s.j A B u - lowerRow s.M s.j A B u - upper s.M s.j A B X u

theorem finite_bound (hb : 0 < B) (ha : B < A) (hu : 0 < u) (hx : u ≤ X) :
    |delta s.α A B u charge + s.finite A B X u + mangoldtSum (X/u)/2 -
      sawDelta s.α A B X u + (mass s.M A B - slopeMass A B)*u| ≤ s.premium*(u/X) := by
  rcases s.valid with h|h
  · simp only [α,finite,mass,premium,h.1,h.2,Nat.cast_one,ite_true,div_one,sub_self,
      div_zero,add_zero,zero_mul]
    rw [show delta 1 A B u charge + (-ordinaryLower A B u - ordinaryUpper A B X u) =
      delta 1 A B u charge - ordinaryLower A B u - ordinaryUpper A B X u by ring,
      ordinary_convolution,abs_zero]
  have hf := shifted_convolution h.1 s.lo h.2 hb ha hu hx
  unfold α finite mass premium
  rw [ite_eq_right h.1.ne_one]
  convert hf using 2
  ring

def stop (A B X u : ℝ) :=
  -((carry (1-s.α) A B X:ℝ) * (log (X-u) - log X) +
    (carry (1-opp s.α) A B X:ℝ) * (log X - log (X+u)))/2

lemma stop_bound (A B : ℝ) (hu : 0 < u) (hx : u < X) : |s.stop A B X u| ≤ major X u := by
  have h1 := log_le_log (sub_pos.mpr hx) (sub_le_self X hu.le)
  have h2 := log_le_log (hu.trans hx) (le_add_of_nonneg_right hu.le)
  rw [stop,major,abs_le]
  rcases binary (1-s.α) A B X with h|h <;>
    rcases binary (1-opp s.α) A B X with k|k <;>
    rw [h,k] <;> push_cast <;> constructor <;> linarith

end Slot
end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.finite_bound
#print axioms Erdos137.Shift.Slot.stop_bound
