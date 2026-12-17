import PriceLayer
import PriceWord
import PriceGauss

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable (A : BProbe L I Y)

theorem layer_remove (hj : 2*(j+1) ≤ b.n) {a : P.R} (ha : P.ev s a = 0)
    {r f : ∀ i, Y i →+ T.X i} (hr : (T.jet I s j g).pull r ≤ A)
    (hf : (T.jet I s (j+1) g).pull (term T a r + f) ≤ A) :
    (T.jet I s (j+1) g).pull f ≤ A := by
  refine pull_remove T I _ A (T.stable_jet I s (j+1) g) (g:=term T a r)
    ((congrArg (fun t => (T.jet I s (j+1) g).pull t) (add_comm ..)).trans_le hf) ?_
  have h := T.C.star_anti (T.stable_jet I s (j+1) g) ((P.ker s _).mp ha)
  rw [jet_cancel T I s (by omega)] at h
  refine (pull_pull _ (T.C.act a) r).symm.trans_le ((pull_mono _ h).trans hr)

variable {n : ℕ}

set_option maxHeartbeats 800000 in
theorem layer_matrix (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) (r : Fin n → ∀ i, Y i →+ T.X i)
    (M : Matrix (Fin n) (Fin n) P.R) (hm : detEval P s M ≠ 0)
    (hr : ∀ k, (T.jet I s j g).pull (r k) ≤ A)
    (hw : ∀ k, (T.jet I s (j+1) g).pull (word T r (M k)) ≤ A) :
    (univ.sup fun k => (T.jet I s (j+1) g).pull (r k)).defect A ≤
      D.width * (Scalar.price (detEval P s M) / (p.val:ℝ)^s.1) := by
  induction n with
  | zero => simp [defect,detEval,Scalar.price]
  | succ n ih =>
    obtain ⟨k,c,ha,hn,hz,he⟩ := gauss P s M hm
    let X := Matrix.of (fun i j => M i j + c i * M k j)
    let N := X.submatrix k.succAbove Fin.succ
    let R (i : Fin n) := r i.succ
    let Q := T.jet I s (j+1) g
    have hQ := T.stable_jet I s (j+1) g
    have hN (i : Fin n) : Q.pull (word T R (N i)) ≤ A := by
      have hX : Q.pull (word T r (X (k.succAbove i))) ≤ A :=
        word_mix T I r Q A hQ (hw (k.succAbove i)) (hw k) _
      rw [word_split] at hX
      exact layer_remove T I A hj (hz i) (hr 0) hX
    let B := univ.sup fun i => Q.pull (R i)
    have hB : B.defect A ≤ D.width * (Scalar.price (detEval P s N) / (p.val:ℝ)^s.1) :=
      ih R N hn (fun i => hr i.succ) hN
    have h₀ : ((T.C.star (M k 0) Q).pull (r 0)) ≤ B ⊔ A := by
      rw [Coeff.star,pull_pull]
      have h := hw k
      rw [word_split] at h
      exact pull_remove T I Q (B ⊔ A) hQ (h.trans le_sup_right)
        ((word_le T I R Q B hQ (fun i => Finset.le_sup (f:=fun i => Q.pull (R i))
          (mem_univ i)) _).trans le_sup_left)
    have hp := layer_pull T I hs hj ha hg (r 0) (B ⊔ A) ((hr 0).trans le_sup_right) h₀
    have hu : (univ.sup fun i => Q.pull (r i)) = Q.pull (r 0) ⊔ B := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.le_sup (f:=fun i => Q.pull (r i)) (mem_univ 0))
        (Finset.sup_le fun i _ => Finset.le_sup (f:=fun a => Q.pull (r a)) (mem_univ i.succ)))
      exact Fin.cases le_sup_left (fun i => (Finset.le_sup
        (f:=fun i => Q.pull (R i)) (mem_univ i)).trans le_sup_right) i
    rw [hu,he]
    refine le_trans (le_of_eq ?_) ((add_le_add hp hB).trans_eq ?_)
    · rw [defect,defect,defect,sup_assoc]
      ring
    · unfold Prism.w Scalar.price N X
      ring

end
end Erdos137.Price
#print axioms Erdos137.Price.layer_matrix
