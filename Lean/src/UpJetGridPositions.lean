import UpJetGridCircle
import UpChebEdgeMesh

namespace Erdos137.Calibration.Edge
open Finset Real Erdos137.PrimeSplit OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
variable {G : ℕ} {σ ι : Type} [Fintype σ] [Fintype ι] [Nonempty ι]
  {t W : ℝ} (p : Nat.Primes)

/-- All translated intervals, including fillers, are folded in a single
period. Restricting to the candidate indices preserves their physical scales.
The integer shifts are fixed before applying a common real translation. -/
theorem pack_grid (x w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hsep : ∀ i j, ∀ a b : ℝ, x i ≤ a → a < x i + w i → x j ≤ b → b < x j + w j →
      ∀ m : ℤ, a-b = m * log p.val → i = j ∧ m = 0)
    (f : Fin G × σ ↪ ι) (ht : 1 < t) (hlen : ∀ k, w (f k) = log t) :
    ∃ shift : ι → ℕ, ∀ c : ℝ, ∃ (J : Grid G σ t) (C : ι → Band),
      J.U = univ ∧ J.shift = shift ∘ f ∧ J.band = C ∘ f ∧
      J.cover.hi = (p.val:ℝ)*J.cover.lo ∧ (∀ i, C i ≤ J.cover) ∧
      (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) ∧
      (∀ i, (C i).len = w i) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).lo = exp (c+x i)) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).hi = exp (c+x i+w i)) ∧
      (∀ k, (p.val:ℝ)^(J.shift k)*(J.band k).lo = exp (c+x (f k))) := by
  obtain ⟨s,h⟩ := circle_pack p x w hw hsep
  refine ⟨s,fun c => ?_⟩
  obtain ⟨B,C,hB,hc,ha,hl,hl₀,hl₁⟩ := h c
  have wide (k : Fin G × σ) : (C (f k)).lo * t ≤ (C (f k)).hi := by
    have h := congrArg exp ((hl (f k)).trans (hlen k))
    rw [Band.exp_len,exp_log (zero_lt_one.trans ht)] at h
    rw [mul_comm]
    exact ((eq_div_iff (C (f k)).pos.ne').mp h.symm).le
  let J : Grid G σ t :=
    { U := univ
      full := fun _ _ => mem_univ _
      shift := s ∘ f
      band := C ∘ f
      cover := B
      bound := fun _ _ => hc _
      apart := fun _ _ _ _ h => ha _ _ (f.injective.ne h)
      wide := fun k _ => wide k }
  exact ⟨J,C,rfl,rfl,rfl,hB,hc,ha,hl,hl₀,hl₁,fun k => hl₀ (f k)⟩

/-- Apply the circle packing directly to the separation statement from
`PrimeSplit.assign_slots`. All filler windows have the same shift convention. -/
theorem slot_grid {N : ℕ} [NeZero N] (x : ℕ → ℝ)
    (w : Fin N → ℝ) (hw : ∀ i, 0 < w i ∧ w i ≤ W)
    (hsep : ∀ i < N, ∀ j < N, ∀ a b : ℝ, |a-x i| ≤ W → |b-x j| ≤ W →
      ∀ m : ℤ, a-b = m * log p.val → i = j ∧ m = 0)
    (f : Fin G × σ ↪ Fin N) (ht : 1 < t) (hlen : ∀ k, w (f k) = log t) :
    ∃ shift : Fin N → ℕ, ∀ c : ℝ, ∃ (J : Grid G σ t) (C : Fin N → Band),
      J.U = univ ∧ J.shift = shift ∘ f ∧ J.band = C ∘ f ∧
      J.cover.hi = (p.val:ℝ)*J.cover.lo ∧ (∀ i, C i ≤ J.cover) ∧
      (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) ∧
      (∀ i, (C i).len = w i) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).lo = exp (c+x i)) ∧
      (∀ i, (p.val:ℝ)^(shift i)*(C i).hi = exp (c+x i+w i)) ∧
      (∀ k, (p.val:ℝ)^(J.shift k)*(J.band k).lo = exp (c+x (f k))) := by
  refine pack_grid p (fun i : Fin N => x i) w (fun i => (hw i).1) ?_ f ht hlen
  intro i j a b ha ha' hb hb' m he
  have ha₀ : |a - x i| ≤ W := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [ha',(hw i).2]
  have hb₀ : |b - x j| ≤ W := by
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [hb',(hw j).2]
  obtain ⟨h,h'⟩ := hsep _ i.isLt _ j.isLt _ _ ha₀ hb₀ m he
  exact ⟨Fin.ext h,h'⟩

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.pack_grid
#print axioms Erdos137.Calibration.Edge.slot_grid
