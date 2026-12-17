import ShiftJumps
import ShiftPairArch

namespace Erdos137.Shift
open MeasureTheory Real Set Filter
noncomputable section

variable {J : JumpTest} {a X A B d : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

lemma pairStreak (hd : 0 < d) (hA : 0 < A)
    (h : ∀ p, 0 < p → J.PairValue a X (f p) (g p)) :
    J.PairValue a X (fun u => streak d A X (fun p => f p u)) (streak d A X g) := by
  unfold streak
  exact JumpTest.PairValue.sum _ (F:=fun k : ℕ => f ((k+d)/A)) (G:=fun k : ℕ => g ((k+d)/A))
    (fun k _ => h _ (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hd) hA))

lemma pairJumps (hd : 0 < d) (hb : 0 < B) (ha : B < A) (hx : 0 < X)
    (h : ∀ p, 0 < p → J.PairValue a X (f p) (g p)) :
    J.PairValue a X (fun u => jumps d A B X (fun p => f p u)) (jumps d A B X g) :=
  (((pairStreak hd (hb.trans ha) h).sub (pairStreak hd hb h)).sub
    (pairStreak one_pos (sub_pos.mpr ha) h)).sub ((h X hx).scale _)

namespace Slot
variable (s : Slot) (J : JumpTest)

def archCost (a A B X : ℝ) :=
  jumps s.α A B X (fun p => J.ends a X (sameEnd p⁻¹)) +
  jumps (opp s.α) A B X (fun p => J.ends a X (oppEnd p⁻¹))

theorem arch_value (hb : 0 < B) (ha : B < A) (hl : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => J.eval u * (carryRow s.α A B X u + s.stop A B X u) / u^2)
      volume a X ∧
    (∫ u in a..X, J.eval u * (carryRow s.α A B X u + s.stop A B X u) / u^2) =
      s.archCost J a A B X := by
  have hn := pairJumps s.mem.1 hb ha (hl.trans_le hx) (f:=near)
    (g:=fun p => J.ends a X (sameEnd p⁻¹))
    (fun p hp => J.pairEnd hl hx (near_int p _ _) (fun _ hy hz => near_value hp hy hz))
  have hf := pairJumps (opp_mem s.mem).1 hb ha (hl.trans_le hx) (f:=far)
    (g:=fun p => J.ends a X (oppEnd p⁻¹))
    (fun p hp => J.pairEnd hl hx (far_int p _ _) (fun _ hy hz => far_value hp hy hz))
  have he : (fun u => J.eval u * (carryRow s.α A B X u + s.stop A B X u) / u^2)
      =ᵐ[volume.restrict (Ioc a X)] (fun u => J.eval u *
        (jumps s.α A B X (fun p => near p u) + jumps (opp s.α) A B X (fun p => far p u))/u^2) := by
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [fract_pos_ae (hb.trans ha) (1-s.α),fract_pos_ae hb (1-s.α),
      fract_pos_ae (sub_pos.mpr ha) 0,volume.ae_ne X] with u h1 h2 h3 hh hu
    rw [s.split_row hb ha (hl.trans hu.1) (lt_of_le_of_ne hu.2 hh) h1 h2 (by simpa using h3)]
  have hp := hn.add hf
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact hp.1.1.congr he.symm
  · exact (intervalIntegral.integral_congr_ae_restrict
      (by rw [uIoc_of_le hx]; exact he)).trans hp.2

end Slot
end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.arch_value
