import ScalarWired
import ScalarBasisBound

namespace Erdos137.Scalar
open Module LinearMap NumberField Finset Erdos137.Scalar.Frame
open scoped Classical
noncomputable section

variable {E V I J W : Type} [Field E] [AddCommGroup V] [Module E V]

def depart (e : I ⊕ J ≃ W) : (W → V) ≃ₗ[E] (I → V) × (J → V) where
  toFun x := (fun i => x (e (.inl i)),fun j => x (e (.inr j)))
  invFun y := fun i => Sum.elim y.1 y.2 (e.symm i)
  left_inv x := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp
  right_inv y := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joinFin {r s t : ℕ} (h : r+s=t) := finSumFinEquiv.trans (finCongr h)

def singleTerm : (Fin 1 → E) ≃ₗ[E] E where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv x := funext fun _ => congrArg x (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I] [Fintype J] [Fintype W]

theorem depart_sum (e : I ⊕ J ≃ W) (x : W → V) (f : V → ℝ) :
    let t := depart (E:=E) e x
    (∑ i, f (t.1 i)) + (∑ j, f (t.2 j)) = ∑ i, f (x i) := by
  have h := Equiv.sum_comp e (fun i => f (x i))
  rw [Fintype.sum_sum_type] at h
  exact h

theorem depart_sq (e : I ⊕ J ≃ W) (x : W → E) (v : InfinitePlace E) :
    let t := depart (E:=E) e x
    fieldSq v t.1 + fieldSq v t.2 = fieldSq v x :=
  depart_sum (E:=E) e x (fun x => ‖v.embedding x‖^2)

def emit (k : ℕ) : (Fin (4*k+3) → E) ≃ₗ[E] (Fin (4*k+2) → E) × E :=
  (depart (joinFin (by omega : (4*k+2)+1=4*k+3))).trans
    ((LinearEquiv.refl _ _).prodCongr singleTerm)

def accept (k : ℕ) : (Fin (2*k+1) → E) ≃ₗ[E] E × (Fin (2*k) → E) :=
  (depart (joinFin (by omega : 1+(2*k)=2*k+1))).trans
    (singleTerm.prodCongr (LinearEquiv.refl _ _))

theorem emit_sq (k : ℕ) (x : Fin (4*k+3) → E) (v : InfinitePlace E) :
    let t := emit k x
    fieldSq v t.1 + ‖v.embedding t.2‖^2 = fieldSq v x := by
  have h := depart_sq (joinFin (by omega : (4*k+2)+1=4*k+3)) x v
  unfold fieldSq at h
  simp only [Fin.sum_univ_one] at h
  exact h

theorem accept_sq (k : ℕ) (x : Fin (2*k+1) → E) (v : InfinitePlace E) :
    let t := accept k x
    ‖v.embedding t.1‖^2 + fieldSq v t.2 = fieldSq v x := by
  have h := depart_sq (joinFin (by omega : 1+(2*k)=2*k+1)) x v
  unfold fieldSq at h
  simp only [Fin.sum_univ_one] at h
  exact h

namespace Sink.Circuit
variable {S : Type} {xs ys : List (S → ℕ)} {n r s : ℕ}
  (C : Circuit E S xs ys n) (hi : xs.length = r) (ho : ys.length = s)

def run : (Fin r → E) ≃ₗ[E] (Fin s → E) :=
  ((LinearEquiv.funCongrLeft E E (finCongr (C.card.trans hi))).trans C.transport).trans
    (LinearEquiv.funCongrLeft E E (finCongr (C.output.length.trans (Eq.trans (List.length_map _) ho))).symm)

theorem run_le (x : Fin r → E) (v : InfinitePlace E) :
    fieldSq v (C.run hi ho x) ≤ 4^n * fieldSq v x := by
  let f := fun y : E => ‖v.embedding y‖^2
  let e := finCongr (C.card.trans hi)
  let g := finCongr (C.output.length.trans (Eq.trans (List.length_map _) ho))
  let y := C.transport (x ∘ e)
  change (∑ i, f (y (g.symm i))) ≤ 4^n * (∑ i, f (x i))
  rw [Equiv.sum_comp g.symm (fun i => f (y i)),← Equiv.sum_comp e (fun i => f (x i))]
  exact C.transport_le (squaredEnergy v.embedding.toAddMonoidHom) (x ∘ e)

end Sink.Circuit
end
end Erdos137.Scalar
