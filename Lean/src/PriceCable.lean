import PriceScalarNet
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E I X K : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype K] [DecidableEq K]
    {S : I → Type} {C : I → Type} (T D : ∀ i, Request (S i) (C i) X) (w k : ℕ)
    (s : ∀ i, S i ⊕ X) (h : ℕ)
    (m : K → ℕ)

abbrev A := Σ i, Live (Lane.srcOrder (T i) w k (s i)) h
abbrev B := Σ i, Live (Lane.earlyOrder (T i) w k (s i)) h
abbrev C₁ := Σ i, Live (Lane.freeOrder (D i) w k (s i)) h
abbrev D₁ := Σ i, Live (Lane.lateOrder (D i) w k (s i)) h

def start (k : ℕ) : Fin (4*k+3) ⊕ Fin (2*k) ≃ Fin (6*k+3) := joinFin (by omega)
def finish (k : ℕ) : Fin (4*k+2) ⊕ Fin (2*k+1) ≃ Fin (6*k+3) := joinFin (by omega)

def unpair {P Q : I → Type} : ((Σ i, P i) ⊕ (Σ i, Q i)) ≃ Σ i, P i ⊕ Q i where
  toFun
    | .inl ⟨i,j⟩ => ⟨i,.inl j⟩
    | .inr ⟨i,j⟩ => ⟨i,.inr j⟩
  invFun
    | ⟨i,.inl j⟩ => .inl ⟨i,j⟩
    | ⟨i,.inr j⟩ => .inr ⟨i,j⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i,j|j⟩ <;> rfl

def splitInput (i : I) :
    Live (Lane.srcOrder (T i) w k (s i)) h ⊕ Live (Lane.freeOrder (D i) w k (s i)) h ≃
      Live (Lane.inputOrder (T i) (D i) w k (s i)) h :=
  (pairLive (fun j => h ≤ Lane.srcOrder (T i) w k (s i) j)
      (fun j => h ≤ Lane.freeOrder (D i) w k (s i) j)).trans
    (Equiv.subtypeEquiv (start k) (by
      rintro (a|a)
      · exact (congrArg (h ≤ ·) (rowOrder_left ((T i).inputs w k) ((D i).sink.inputs w k)
          ((T i).counts w k).1 ((D i).counts w k).2.2.1 (by omega : 4*k+3+2*k=6*k+3) (s i) a)).symm.to_iff
      · exact (congrArg (h ≤ ·) (rowOrder_right ((T i).inputs w k) ((D i).sink.inputs w k)
          ((T i).counts w k).1 ((D i).counts w k).2.2.1 (by omega : 4*k+3+2*k=6*k+3) (s i) a)).symm.to_iff))

def splitOutput (i : I) :
    Live (Lane.earlyOrder (T i) w k (s i)) h ⊕ Live (Lane.lateOrder (D i) w k (s i)) h ≃
      Live (Lane.outputOrder (T i) (D i) w k (s i)) h :=
  (pairLive (fun j => h ≤ Lane.earlyOrder (T i) w k (s i) j)
      (fun j => h ≤ Lane.lateOrder (D i) w k (s i) j)).trans
    (Equiv.subtypeEquiv (finish k) (by
      rintro (a|a)
      · exact (congrArg (h ≤ ·) (rowOrder_left ((T i).residues w k) ((D i).sink.residues w k)
          ((T i).counts w k).2.1 ((D i).counts w k).2.2.2 (by omega : 4*k+2+(2*k+1)=6*k+3) (s i) a)).symm.to_iff
      · exact (congrArg (h ≤ ·) (rowOrder_right ((T i).residues w k) ((D i).sink.residues w k)
          ((T i).counts w k).2.1 ((D i).counts w k).2.2.2 (by omega : 4*k+2+(2*k+1)=6*k+3) (s i) a)).symm.to_iff))

def sourceIndex :
    A T w k s h ⊕ C₁ D w k s h ≃
      Live (fun z : I × Fin (6*k+3) => Lane.inputOrder (T z.1) (D z.1) w k (s z.1) z.2) h :=
  (unpair.trans (Equiv.sigmaCongrRight (splitInput T D w k s h))).trans
    (Stage.Move.splitSigma (fun i => Lane.inputOrder (T i) (D i) w k (s i)) h)

def outputIndex :
    B T w k s h ⊕ Live m h ⊕ D₁ D w k s h ≃
      Live (Sum.elim m (fun z : I × Fin (6*k+3) => Lane.outputOrder (T z.1) (D z.1) w k (s z.1) z.2)) h :=
  let e := (unpair.trans (Equiv.sigmaCongrRight (splitOutput T D w k s h))).trans
    (Stage.Move.splitSigma (fun i => Lane.outputOrder (T i) (D i) w k (s i)) h)
  let a : B T w k s h ⊕ Live m h ⊕ D₁ D w k s h ≃
      Live m h ⊕ B T w k s h ⊕ D₁ D w k s h :=
    (Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  let f := fun z : I × Fin (6*k+3) => Lane.outputOrder (T z.1) (D z.1) w k (s z.1) z.2
  a.trans ((Equiv.sumCongr (Equiv.refl _) e).trans
    ((pairLive (fun i => h ≤ m i) (fun z => h ≤ f z)).trans
      (Equiv.subtypeEquiv (Equiv.refl _) (by rintro (i|i) <;> exact Iff.rfl))))

end
end Erdos137.Price.Vol
