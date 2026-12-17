import UpJetGridLate
import UpJetGridHeight

namespace Erdos137.Calibration.Edge
open Finset Real Filter Erdos137.PrimeSplit OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
variable {G M F k : ℕ} {t W B d δ : ℝ}
  {p : Option (Fin k) → Nat.Primes}
set_option quotPrecheck false
local notation "size₀" => G*(M+F)
local notation "ix" => candidate G M F
local notation "fx" => filler G M F
local notation "P₀" => ((p none).val:ℝ)

set_option maxHeartbeats 1200000 in
/-- Given any successful selection on every actual grid, fix the strict
higher-frequency part first. This preserves both the ordinary completion
phases and the separate period needed to read the grid. -/
theorem fixed_grid [NeZero G] [NeZero M]
    (h : CanPlace univ p δ B) (hd : δ ≤ 1)
    (ht : 1 < t) (hw : log t ≤ W)
    (hs : (G:ℝ)*(M+F:ℕ)*2*(W+2) ≤ log (p none).val)
    (r : Fin G → Fin F → ℝ) (hr : ∀ j i, 0 < r j i ∧ r j i ≤ W)
    (b : Fin G → Fin M → Fin k → ℝ) (a : Fin G → Fin F → Fin k → ℝ)
    {β : Type} [Finite β]
    (Late : ∀ i : Fin size₀, ({j : Fin size₀ // i < j} → ℝ) → ℝ → Prop)
    (hLate : ∀ i y, ∀ᶠ θ : ℝ in atTop, Late i y θ)
    (Good : ∀ u : Fin G × Fin M, ({j : Fin size₀ // ix u < j} → ℝ) → β → ℝ → Prop)
    (pick : ∀ x : Fin size₀ → ℝ, (∀ i j, i < j → x i + d ≤ x j) →
      (∀ i, Late i (fun j => x j.val) (-x i)) →
      (∀ j i l, Hits (log (p (some l)).val) δ (x (ix (j,i)) - b j i l)) →
      (∀ j i l, Hits (log (p (some l)).val) δ (x (fx (j,i)) - a j i l)) →
      ∀ (s : Fin size₀ → ℕ) (J : Grid G (Fin M) t) (C : Fin size₀ → Band),
        J.U = univ → J.shift = s ∘ ix → J.band = C ∘ ix →
        J.cover.hi = P₀ * J.cover.lo → (∀ i, C i ≤ J.cover) →
        (∀ i j, i ≠ j → Disjoint (C i : Set ℝ) (C j : Set ℝ)) →
        (∀ i, (C i).len = table (fun _ (_ : Fin M) => log t) r i) →
        (∀ i, P₀^(s i)*(C i).lo = exp (x i)) →
        (∀ j i, P₀^(s (fx (j,i)))*(C (fx (j,i))).hi = exp (x (fx (j,i))+r j i)) →
        (∀ u, P₀^(J.shift u)*(J.band u).lo = exp (x (ix u))) →
        ∃ u z, Good u (fun j => x j.val) z (-x (ix u))) :
    ∃ u y z, ∃ᶠ θ : ℝ in atTop, Good u y z θ := by
  by_contra hn
  have he (u) (y) (z) : ∀ᶠ θ : ℝ in atTop, ¬ Good u y z θ :=
    not_not.mp (fun hf => hn ⟨u,y,z,hf⟩)
  let stop (i : Fin size₀) (y : {j : Fin size₀ // i < j} → ℝ) (θ : ℝ) : Prop :=
    Late i y θ ∧ ∀ (u : Fin G × Fin M) (hu : ix u = i) z,
      ¬Good u (fun j => y ⟨j.val,hu ▸ j.property⟩) z θ
  have late i y : ∀ᶠ θ : ℝ in atTop, stop i y θ := by
    refine (hLate i y).and (eventually_all.mpr fun u => eventually_all.mpr fun hu =>
      eventually_all.mpr fun z => he u _ z)
  let req (n : Fin size₀) : Option (Fin k) → ℝ :=
    fun l => Option.elim l (slotCenter W n) (fun l => table (fun j i => b j i l) (fun j i => a j i l) n)
  obtain ⟨x,hx⟩ := h.backwards req d stop late
  have hω : 0 < log t := log_pos ht
  have hw₁ := hω.le.trans hw
  have hδ : 0 ≤ δ := by
    obtain ⟨_,_,_,hh⟩ := h (fun _ => 0)
    obtain ⟨m,hm⟩ := hh none (mem_univ _)
    exact (abs_nonneg _).trans hm
  let x' (j : ℕ) := if h : j < size₀ then x ⟨j,h⟩ else slotCenter W j
  have xx (i : Fin size₀) : x' i.val = x i := by simp [x',i.isLt]
  have phase (j : ℕ) : Hits (log (p none).val) δ (x' j - slotCenter W j) := by
    by_cases hj : j < size₀
    · rw [show x' j = x ⟨j,hj⟩ from xx ⟨j,hj⟩]
      exact (hx ⟨j,hj⟩).2.1 none (mem_univ _)
    exact ⟨0,by simp [x',hj,hδ]⟩
  have hroom : ((size₀:ℕ):ℝ)*2*(W+2) ≤ log (p none).val := by
    rw [Nat.cast_mul]
    exact hs
  have hR : 0 < log (p none).val := log_pos (by exact_mod_cast (p none).property.one_lt)
  have hsep := fun {i j : ℕ} (hi : i < size₀) (hj : j < size₀) {a b : ℝ}
      (ha : |a-x' i| ≤ W) (hb : |b-x' j| ≤ W) {m : ℤ} (he : a-b = m*log (p none).val) =>
    slot_unique hR hw₁ hd hroom phase hi hj ha hb he
  let w := table (fun _ (_ : Fin M) => log t) r
  have hw₀ (i) : 0 < w i ∧ w i ≤ W := by
    obtain ⟨⟨j,i⟩,rfl⟩ := (rowIndex G M F).surjective i
    rcases i with i|i
    · simpa only [w,table,Equiv.symm_apply_apply,Sum.elim_inl] using And.intro hω hw
    simpa only [w,table,Equiv.symm_apply_apply,Sum.elim_inr] using hr j i
  have hlen (u) : w (ix u) = log t := candidate_at _ _ u.1 u.2
  have : NeZero (G*(M+F)) := ⟨(Nat.mul_pos (NeZero.pos G)
    ((NeZero.pos M).trans_le (Nat.le_add_right M F))).ne'⟩
  obtain ⟨s,hc⟩ := slot_grid (p none) x' w hw₀
    (fun _ hi _ hj _ _ ha hb _ he => hsep hi hj ha hb he) ix ht hlen
  obtain ⟨J,C,hU,hshift,hband,hcover,hbound,hapart,hwidth,hlo,hhi,hpos⟩ := hc 0
  simp only [zero_add,xx] at hlo hhi hpos
  have req_at (n : Fin size₀) (l : Fin k) :
      Hits (log (p (some l)).val) δ
        (x n - table (fun j i => b j i l) (fun j i => a j i l) n) :=
    (hx n).2.1 (some l) (mem_univ _)
  have hmain j i l := req_at (ix (j,i)) l
  have hfill j i l := req_at (fx (j,i)) l
  have hi j i := hhi (fx (j,i))
  simp only [candidate_at] at hmain
  unfold w at hi
  simp only [filler_at] at hfill hi
  obtain ⟨u,z,hz⟩ := pick x (fun i => (hx i).1) (fun i => (hx i).2.2.1)
    hmain hfill s J C hU hshift hband hcover hbound hapart hwidth hlo hi hpos
  exact (hx (ix u)).2.2.2 u rfl z hz

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.fixed_grid
