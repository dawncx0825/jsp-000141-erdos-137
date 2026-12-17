import UpJetGridOrder
import UpChebRealCircles

namespace Erdos137.Calibration.Edge
open Finset Real Erdos137.PrimeSplit OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
variable {G M F k : ℕ} {t W B d δ : ℝ}
  {p : Option (Fin k) → Nat.Primes}

set_option quotPrecheck false
local notation "size₀" => G*(M+F)
local notation "ix" => candidate G M F
local notation "fx" => filler G M F
local notation "P₀" => ((p none).val:ℝ)

/-- One schedule for all levels and all completion phases. The common
translation can still be chosen after the integer shifts are fixed. -/
theorem ordered_grid [NeZero G] [NeZero M]
    (h : CanPlace univ p δ B) (hd : δ ≤ 1)
    (ht : 1 < t) (hw : log t ≤ W)
    (hs : (G:ℝ)*(M+F:ℕ)*2*(W+2) ≤ log (p none).val)
    (r : Fin G → Fin F → ℝ) (hr : ∀ j i, 0 < r j i ∧ r j i ≤ W)
    (b : Fin G → Fin M → Fin k → ℝ) (a : Fin G → Fin F → Fin k → ℝ) :
    ∃ (x : ℕ → ℝ) (s : Fin size₀ → ℕ),
      (∀ j : ℕ, (j+1:ℝ)*d ≤ x j ∧ x j ≤ (j+1:ℝ)*(d+B)) ∧
      (∀ i j : ℕ, i < j → x i + ((j:ℝ)-i)*d ≤ x j) ∧
      (∀ j i l, Hits (log (p (some l)).val) δ (x (ix (j,i)) - b j i l)) ∧
      (∀ j i l, Hits (log (p (some l)).val) δ (x (fx (j,i)) - a j i l)) ∧
      ∀ c : ℝ, ∃ (J : Grid G (Fin M) t) (C : Fin size₀ → Band),
        J.U = univ ∧ J.shift = s ∘ ix ∧ J.band = C ∘ ix ∧
        J.cover.hi = P₀ * J.cover.lo ∧ (∀ i, C i ≤ J.cover) ∧
        (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) ∧
        (∀ i, (C i).len = table (fun _ (_ : Fin M) => log t) r i) ∧
        (∀ i, P₀^(s i)*(C i).lo = exp (c+x i)) ∧
        (∀ j i, P₀^(s (fx (j,i)))*(C (fx (j,i))).hi = exp (c+x (fx (j,i))+r j i)) ∧
        (∀ u, P₀^(J.shift u)*(J.band u).lo = exp (c+x (ix u))) := by
  let w := table (fun _ (_ : Fin M) => log t) r
  have hω : 0 < log t := log_pos ht
  have hw₀ (i) : 0 < w i ∧ w i ≤ W := by
    obtain ⟨⟨j,i⟩,rfl⟩ := (rowIndex G M F).surjective i
    rcases i with i|i
    · simpa only [w,table,Equiv.symm_apply_apply,Sum.elim_inl] using And.intro hω hw
    simpa only [w,table,Equiv.symm_apply_apply,Sum.elim_inr] using hr j i
  have hlen (u) : w (ix u) = log t := candidate_at _ _ u.1 u.2
  let req : ℕ → Fin k → ℝ := fun n l =>
    if h : n < size₀ then table (fun j i => b j i l) (fun j i => a j i l) ⟨n,h⟩ else 0
  have hroom : ((size₀:ℕ):ℝ)*2*(W+2) ≤ log (p none).val := by
    rw [Nat.cast_mul]
    exact hs
  obtain ⟨x,hb,hg,hx,ha⟩ := assign_slots (d:=d) h hd (hω.le.trans hw) hroom req
  have req_at (n : Fin size₀) (l : Fin k) : req n l =
      table (fun j i => b j i l) (fun j i => a j i l) n := by
    simp only [req,dite_eq_left n.isLt]
  have : NeZero (G*(M+F)) := ⟨(Nat.mul_pos (NeZero.pos G) ((NeZero.pos M).trans_le (Nat.le_add_right M F))).ne'⟩
  obtain ⟨s,hc⟩ := slot_grid (p none) x w hw₀ ha ix ht hlen
  refine ⟨x,s,hb,hg,?_,?_,?_⟩
  · intro j i l
    have hh := hx (ix (j,i)) l
    rw [req_at,candidate_at] at hh
    exact hh
  · intro j i l
    have hh := hx (fx (j,i)) l
    rw [req_at,filler_at] at hh
    exact hh
  intro c
  obtain ⟨J,C,hU,hshift,hband,hcover,hbound,hapart,hwidth,hlo,hhi,hpos⟩ := hc c
  refine ⟨J,C,hU,hshift,hband,hcover,hbound,hapart,hwidth,hlo,?_,hpos⟩
  intro j i
  have hh := hhi (fx (j,i))
  unfold w at hh
  rw [filler_at] at hh
  exact hh

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.ordered_grid
