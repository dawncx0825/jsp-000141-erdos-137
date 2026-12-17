import GeomDeviceSet

/- A row that has reached its prelude can still be changed through
   an off-diagonal covariance at an earlier sweep step. Retain all
   intermediate readings at the original charge, postponing only
   the F versus G comparison for the final head of each column. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Async
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical
attribute [local instance] Edge.fin
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {I : Type} [Fintype I] {n m : ℕ} {a u B : ℝ}

set_option maxHeartbeats 1100000 in
theorem save_all (R : Read L.series A) (F G : ℕ → Read L.series A)
    (e : ℕ → Asymptotic L.U) (m : ℕ)
    (step : ∀ q ≤ m, (F q).UB (G q) (e q))
    (next : ∀ q ≤ m, G q ≤ R ⊔ G (q+1) ⊔ F (q+1)) (last : G m ≤ R) :
    ∃ V : Read L.series A, R ≤ V ∧ (∀ q ≤ m, G q ≤ V ∧ F q ≤ V) ∧
      V.UB R (∑ q ∈ range (m+1), e q) := by
  induction m generalizing R with
  | zero =>
    rw [sum_range_one]
    refine ⟨R ⊔ F 0, le_sup_left, ?_,
      ((step 0 le_rfl).sup_left R).mono le_rfl (sup_le le_rfl last)⟩
    intro q hq
    obtain rfl : q = 0 := Nat.eq_zero_of_le_zero hq
    exact ⟨last.trans le_sup_left,le_sup_right⟩
  | succ m ih =>
    have ht : G m ≤ R ⊔ F (m+1) := (next m (Nat.le_succ _)).trans
      (sup_le_sup (sup_le le_rfl last) le_rfl)
    have hs (q) (h : q ≤ m) : G q ≤ (R ⊔ F (m+1)) ⊔ G (q+1) ⊔ F (q+1) :=
      (next q (Nat.le.step h)).trans (sup_le_sup (sup_le_sup le_sup_left le_rfl) le_rfl)
    obtain ⟨V,hV,hg,hb⟩ := ih (R ⊔ F (m+1)) (fun q h => step q (Nat.le.step h)) hs ht
    rw [sum_range_succ]
    refine ⟨V,le_sup_left.trans hV,?_,hb.trans
      (((step (m+1) le_rfl).sup_left R).mono le_rfl (sup_le le_rfl last))⟩
    intro q hq
    rcases Nat.lt_or_eq_of_le hq with h|rfl
    · exact hg q (Nat.le_of_lt_succ h)
    exact ⟨last.trans (le_sup_left.trans hV),le_sup_right.trans hV⟩

variable (start : I → ℕ)
def hold (z : I → Column (n+1) a u B) (i : I) (j : ℕ) :=
  if j = 0 then (z i).G 0 else (z i).F j

set_option maxHeartbeats 1000000 in
theorem retire [L.WindowLaws] [Bose] (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A c (fun i => x i j))
    (last : ∀ i, start i + n ≤ m)
    (step : ∀ q < m, Step start R c z x q)
    (tail : layer A c a (fun i => (z i).G n) (fun i => x i n) ≤ R)
    (q : ℕ) :
    atTime start c a (fun i => (z i).G) x n q ≤
      R ⊔ atTime start c a (fun i => (z i).G) x n (q+1) ⊔
        atTime start c a (hold z) x n (q+1) := by
  refine Finset.sup_le fun p hp => ?_
  have hp' : start p.1 + p.2.val = q := (mem_filter.mp hp).2
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.2.isLt) with hj|hj
  · have hq : q < m := by have := last p.1; omega
    let e : Edge _ _ _ _ _ _ _ _ := step q hq
    have h := rows
      (A := A) (c := c) (a := a)
      (fun t : Moving start n q => hx (t.val.2.val+1) t.val.2.isLt t.val.1)
      e.ok
      (fun t : Moving start n q => hx t.val.2.val t.val.2.isLt.le t.val.1)
      (fun t => (z t.val.1).radial_F (t.val.2.val+1) (Nat.succ_lt_succ t.val.2.isLt))
      (fun t => (z t.val.1).available (t.val.2.val+1) (Nat.succ_lt_succ t.val.2.isLt))
      (fun t => (z t.val.1).available t.val.2.val (Nat.lt_succ_of_lt t.val.2.isLt))
      e.localInput e.m e.s e.val e.score e.update
    let t : Moving start n q := ⟨(p.1,⟨p.2.val,hj⟩),hp'⟩
    have hg := inside (A := A) start c a (fun i => (z i).G) x n q
    have hf := inside (A := A) start c a (hold z) x n q
    simp only [hold,Nat.succ_ne_zero,ite_false] at hf
    have hh := h.trans (sup_le_sup (sup_le_sup le_rfl hg) hf)
    exact (Finset.le_sup (f := fun t : Moving start n q =>
      (L.view c .id a ((z t.val.1).G t.val.2.val)).read
        (x t.val.1 t.val.2.val)) (mem_univ t)).trans hh
  rw [hj]
  exact (Finset.le_sup (f := fun i => (L.view c .id a ((z i).G n)).read (x i n))
    (mem_univ p.1)).trans (tail.trans (le_sup_left.trans le_sup_left))

end Erdos137.Relative.Cascade.Async
#print axioms Erdos137.Relative.Cascade.Async.retire
#print axioms Erdos137.Relative.Cascade.Async.save_all
