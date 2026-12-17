import ShiftTotal

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Sink Finset Filter
noncomputable section

theorem choose_steps (B c ε : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ n Z w : ℕ, k ≤ n → (Z:ℝ) ≤ B*n → (w:ℝ) ≤ 2*Z/k+1 →
      ((n:ℝ)+1) * (2*(Z:ℝ)*c+6*k*(c*w^2)) ≤ ε*index n := by
  obtain ⟨d,hd,h⟩ := parameter_order B (ε/6) hB (by positivity)
  obtain ⟨k,hk,h⟩ := h c hc
  refine ⟨k,hk,fun n Z w hn hz hw => ?_⟩
  have ht := h 0 le_rfl hd.le n Z w hn hz hw
  simp only [mul_zero,add_zero] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  calc
    _ = ε/6 * (((n:ℝ)+1)*n^2) := by ring
    _ ≤ ε/6 * (6*index n) :=
      mul_le_mul_of_nonneg_left (trace_lt (hk.trans_le hn)).le (by positivity)
    _ = _ := by ring

variable {X M : ℕ} {L I : Type} [Countable L] [Fintype I] {G K : Type} [Field K]
  (F : Family G K I X) (rules : I → Rule X M L) (P : ∀ i, Account (F.J i) X)

/-- Line energies are per field degree. Each edge in pairCost is counted
at its own automorphism, so the edge sum already includes this factor. -/
theorem small_schedule (r d e : ℕ) (B ε : ℝ) (hB : 0 ≤ B) (he : 0 < ε)
    (hx : 1 ≤ X) (hm : 2*(X:ℝ) ≤ M-1)
    (ht : ∑ i, Fintype.card (F.J i) = e) (hj : ∀ i, Fintype.card (F.J i) ≤ 2*d)
    (htail : tailScale r d X B M ≤ ε/3)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, (P i).CoreBound (c i)) :
    ∃ k : ℕ, 0 < k ∧ ∀ n Z : ℕ, k ≤ n → (Z:ℝ) ≤ B*n →
      ∃ w : ℕ, 0 < w ∧ 2*Z ≤ k*w ∧
      ∀ (Y : ℝ) (A : ∀ i, Lines (F.J i) (rules i) Y Z) (m : ℕ),
      ∃ᶠ t in atTop,
        e*lineTotal F rules P A r n m w k t + edgeTotal F rules A r n w k t ≤
          e*(ε*index n) := by
  obtain ⟨k,hk,h⟩ := choose_steps B _ (ε/3) hB (baseMass_nonneg F c r hc) (by positivity)
  refine ⟨k,hk,fun n Z hn hz => ?_⟩
  obtain ⟨w,hw,hw',hw''⟩ := mesh Z k hk
  refine ⟨w,hw',hw,fun Y A m => ?_⟩
  have hn' := hk.trans_le hn
  have hi : 0 < index n := by unfold index; positivity
  have hl := (total_bound F rules P A c hb r n w k).trans (h n Z w hn hz hw'')
  apply ((schedule F rules P A r n m w k).small
    (show 0 < ε/3*index n by positivity)).mono
  intro t hsmall
  have ha : edgeTotal F rules A r n w k t ≤ e*(ε/3*index n) :=
    (family_cost F rules t Z (fun i => reset (A i) t) n r d e w k B hn' hx hm hz ht hj).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail hi.le) (Nat.cast_nonneg _))
  have hq : lineTotal F rules P A r n m w k t ≤ 2*(ε/3*index n) := by linarith only [hsmall,hl]
  exact (add_le_add (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg e)) ha).trans_eq (by ring)

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.choose_steps
#print axioms Erdos137.Shift.Band.small_schedule
