import GeomAsync

/- Each temporal step is an ordinary joint Edge on the live rows.
   The rows already at their own last slot are paid by the terminal
   noise taps and do not enter that edge. -/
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

abbrev Moving (start : I → ℕ) (n q : ℕ) := {p : I × Fin n // start p.1 + p.2.val = q}

variable (start : I → ℕ)

def Step (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X) (q : ℕ) :=
  Edge R c a
    (fun p : Moving start n q => (z p.val.1).F (p.val.2.val+1))
    (fun p => (z p.val.1).G (p.val.2.val+1))
    (fun p => (z p.val.1).G p.val.2.val)
    (fun p => x p.val.1 (p.val.2.val+1))
    (fun p => x p.val.1 p.val.2.val)

set_option maxHeartbeats 700000 in
theorem inside (c : Cut) (a : ℝ) (F : I → ℕ → ℝ → ℝ) (x : I → ℕ → signal L X)
    (n q : ℕ) :
    layer A c a (fun p : Moving start n q => F p.val.1 (p.val.2.val+1))
      (fun p => x p.val.1 (p.val.2.val+1)) ≤ atTime start c a F x n (q+1) := by
  refine Finset.sup_le fun p _ => ?_
  have he : (p.val.1,p.val.2.succ) ∈ active start n (q+1) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change start p.val.1 + (p.val.2.val+1) = q+1
    rw [← Nat.add_assoc,p.property]
  have hi := member (A := A) start c a F x he
  exact hi

set_option maxHeartbeats 1000000 in
theorem transport_rows [L.WindowLaws] [Bose] (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A c (fun i => x i j))
    (last : ∀ i, start i + n ≤ m)
    (step : ∀ q < m, Step start R c z x q)
    (tail : layer A c a (fun i => (z i).G n) (fun i => x i n) ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B) :
    (layer A c a (fun i => (z i).F 0) (fun i => x i 0)).UB R
      (∑ i, (toll L c.J (z i).base + Asymptotic.const L.U
        (4*((n+1 : ℕ):ℝ)*B*u - c.J.mass *
          (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)))) := by
  have ht (i : I) : (L.view c .id a ((z i).G n)).read (x i n) ≤ R :=
    (Finset.le_sup (f := fun i => (L.view c .id a ((z i).G n)).read (x i n))
      (mem_univ i)).trans tail
  apply transport start R c z x hx last _ _ hu hu' hb
  · intro q _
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
      have hf := inside (A := A) start c a (fun i => (z i).F) x n q
      have hh := h.trans (sup_le_sup (sup_le_sup le_rfl hg) hf)
      exact (Finset.le_sup (f := fun t : Moving start n q =>
        (L.view c .id a ((z t.val.1).G t.val.2.val)).read
          (x t.val.1 t.val.2.val)) (mem_univ t)).trans
        hh
    · rw [hj]
      exact (ht p.1).trans (le_sup_left.trans le_sup_left)
  · refine Finset.sup_le fun p hp => ?_
    have hp' : start p.1 + p.2.val = m := (mem_filter.mp hp).2
    have hj : p.2.val = n := by have := last p.1; omega
    rw [hj]
    exact ht p.1

end Erdos137.Relative.Cascade.Async
#print axioms Erdos137.Relative.Cascade.Async.transport_rows
