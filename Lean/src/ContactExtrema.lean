import ContactGain

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  {P : Prism p F} {i : Slot p F} {c d x : ℝ} (B : ShiftedJet P i c d x)

namespace ShiftedJet

theorem first_exact :
    IsGreatest {r : ℝ | ∃ a b, r = ‖P.ev i (jetRow P i B.U B.V B.Z a b)‖}
      (rowNorm P i B.U B.V) := by
  constructor
  · unfold rowNorm
    rcases le_total ‖P.ev i B.V‖ ‖P.ev i B.U‖ with h|h
    · exact ⟨1,0,by simp [jetRow,max_eq_left h]⟩
    · exact ⟨0,1,by simp [jetRow,max_eq_right h]⟩
  · rintro _ ⟨a,b,rfl⟩
    exact first_row .. 

theorem second_exact (hc : ComparableTeich P) :
    IsGreatest {r : ℝ | ∃ a b q, jetRow P i B.U B.V B.Z a b = P.eta i*q ∧
        r = rowNorm P i B.U B.V * ‖P.ev i q‖}
      (max (rowNorm P i B.U B.V ^ 2) (‖P.ev i B.U‖ * ‖P.ev i B.Z‖)) := by
  constructor
  · rcases le_total (‖P.ev i B.U‖ * ‖P.ev i B.Z‖) (rowNorm P i B.U B.V ^ 2) with h|h
    · rw [max_eq_left h]
      obtain ⟨a,b,he⟩ := B.first_exact.1
      refine ⟨P.eta i * a, P.eta i * b, jetRow P i B.U B.V B.Z a b, ?_, ?_⟩
      · unfold jetRow
        ring
      · rw [← he, sq]
    · rw [max_eq_right h]
      rcases le_total ‖P.ev i B.V‖ ‖P.ev i B.U‖ with hm|hm
      · obtain ⟨k,hk⟩ := hc i B.U B.V B.teichU B.teichV hm
        refine ⟨-k,1,B.Z,?_,by rw [rowNorm,max_eq_left hm]⟩
        unfold jetRow
        rw [hk]
        ring
      · obtain ⟨k,hk⟩ := hc i B.V B.U B.teichV B.teichU hm
        refine ⟨-1,k,B.Z*k,?_,?_⟩
        · unfold jetRow
          rw [hk]
          ring
        · rw [rowNorm,max_eq_right hm,hk,map_mul,norm_mul,map_mul,norm_mul]
          ring
  · rintro _ ⟨a,b,q,he,rfl⟩
    exact second_row P i hc _ _ _ a b q B.teichU B.teichV
      (norm_pos_iff.mp (B.normU.symm ▸ exp_pos _)) he

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.second_exact
