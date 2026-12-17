import ShiftBilin

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section
variable {M : ℕ} {a X : ℝ} {f g w v : ℕ → ℝ → ℝ}

theorem contact_congr (ha : 0 < a) (hx : a ≤ X) {b c d e : ℝ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hb : ∀ u, 0 < u → b u = c u) (hd : ∀ u, 0 < u → d u = e u) :
    contact a X b d n = contact a X c e n := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hx]
  intro u hu
  have hp := ha.trans_le hu.1
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  dsimp only
  rw [hb _ hp,hd _ (show 0 < u/n by positivity)]

theorem directed_congr (ha : 0 < a) (hx : a ≤ X)
    (hf : ∀ j ∈ tags M, ∀ u, 0 < u → f j u = g j u)
    (hw : ∀ j ∈ tags M, ∀ u, 0 < u → w j u = v j u) :
    directed a X M f w = directed a X M g v := by
  refine sum_congr rfl fun j hj => sum_congr rfl fun n hn => sum_congr rfl fun i hi => ?_
  rw [contact_congr ha hx (mem_Ioc.mp hn).1 (hf j hj) (hw i hi)]

theorem polarized_congr (ha : 0 < a) (hx : a ≤ X)
    (hf : ∀ j ∈ tags M, ∀ u, 0 < u → f j u = g j u)
    (hw : ∀ j ∈ tags M, ∀ u, 0 < u → w j u = v j u) :
    polarized a X M f w = polarized a X M g v := by
  rw [polarized,polarized,directed_congr ha hx hf hw,directed_congr ha hx hw hf]
  congr 2
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [contact_congr ha hx le_rfl (hf j hj) (hw i hi)]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.polarized_congr
