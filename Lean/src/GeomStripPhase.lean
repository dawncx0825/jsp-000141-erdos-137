import GeomStrip

/- The common level after one grid step yields the extra supply
   inequality for every pair of live rows, independently of their
   relative starting times. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Strip
open OAI.NumberTheory.Beal.Profile
open scoped Classical

variable {n : ℕ} {u B : ℝ}

theorem extra (s : Strip (n+1) u B) (i : Fin n) (r : ℝ) (hr : s.r₀ ≤ r)
    (he : s.P (i.val+1) r < s.G i.val r) :
    r * (1+u) ≤ s.l (i.val+1) := by
  by_cases h : r ∈ s.band i.val
  · exact (h.2 (Nat.succ_lt_succ i.isLt)).le
  rw [G,rise_of_notMem _ _ h,max_eq_left
    ((s.radial _ (Nat.le_of_lt (Nat.succ_lt_succ i.isLt))).le (s.pos.trans_le hr))] at he
  exact False.elim (lt_irrefl _ he)

def phase {I : Type} (s : I → Strip (n+1) u B) (j : I → Fin n)
    (T M : ℝ) (hb : 0 ≤ B)
    (hc : ∀ i k, (s i).r₀ = (s k).r₀)
    (ht : ∀ i k, (s i).t ((j i).val+1+1) = (s k).t ((j k).val+1+1))
    (hf : ∀ i, (s i).f ((j i).val+1) = T)
    (hm : ∀ i, M ≤ B/2 * (s i).r₀) :
    Phase (fun i => (s i).column) j where
  R := M
  T := T
  φ i := (s i).φ ((j i).val+1)
  nonneg := hb
  common := hc
  size i := by
    change M + |(s i).δ ((j i).val+1)| ≤ B * (s i).r₀
    linarith only [hm i,(s i).small _ (Nat.succ_lt_succ (j i).isLt)]
  low i _ _ h := (s i).low _ (Nat.lt_succ_of_lt (j i).isLt) h
  levels i r h := by
    change (s i).P ((j i).val+1) r = _
    change (s i).r₀ ≤ r at h
    rw [P,raised,ite_eq_left h,hf]
  extra i r h he := by
    refine ⟨(s i).extra (j i) r h he,fun k => ?_⟩
    have hk : (s k).r₀ ≤ r := (hc k i).le.trans h
    have hp := ((s i).supply_bounds _ (Nat.lt_succ_of_lt (j i).isLt) h).2
    have hq := ((s k).supply_bounds _ (Nat.succ_lt_succ (j k).isLt) hk).1
    change (s i).G (j i).val r - (s k).G ((j k).val+1) r ≤
      (s i).gap ((j i).val+1) + B
    have hc := (abs_le.mp ((s i).close _ (Nat.succ_lt_succ (j i).isLt))).1
    linarith only [hp,hq,hb,ht i k,hc]

end Erdos137.Relative.Cascade.Strip
#print axioms Erdos137.Relative.Cascade.Strip.phase
