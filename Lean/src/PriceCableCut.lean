import PriceCableMatrix
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E I X K : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype K] [DecidableEq K]
    {S C : I → Type} {T D : ∀ i, Request (S i) (C i) X} {w k : ℕ}
    (L : ∀ i, Lane E (T i) (D i) w k) (s : ∀ i, S i ⊕ X) (h : ℕ)
    (m : K → ℕ) (M : Matrix I (K ⊕ I) E)

theorem transport {A B C D : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    {X : Matrix A B E} {Y : Matrix C D E} {z : E}
    (g : Vol X z) (e : A ≃ C) (f : B ≃ D) (he : ∀ i j, Y (e i) (f j) = X i j) :
    Vol Y z := by
  refine vol_convert (g.reindex e.symm f.symm) ?_
  intro i j
  rw [submatrix_apply,← he,e.apply_symm_apply,f.apply_symm_apply]

def midCut := (clip h m M).submatrix (fun i : {i // h ≤ (T i).sink.inlet (s i)} => i.val)
      (incMain (fun i => h ≤ (D i).sink.inlet (s i)) (Live m h))

set_option maxHeartbeats 900000 in
theorem cable_vol {z : E} (hm : Vol (midCut (T:=T) (D:=D) s h m M) z) :
    Vol ((cable L M).submatrix
      (fun i : Live (fun z : I × Fin (6*k+3) =>
        Lane.inputOrder (T z.1) (D z.1) w k (s z.1) z.2) h => i.val)
      (fun j : Live (Sum.elim m (fun z : I × Fin (6*k+3) =>
        Lane.outputOrder (T z.1) (D z.1) w k (s z.1) z.2)) h => j.val)) z := by
  have g := expanded_vol L s h (clip h m M) hm
  rw [← as_net] at g
  exact transport g (sourceIndex T D w k s h) (outputIndex T D w k s h m) (fun _ _ => rfl)
end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.cable_vol
