import PriceCable
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E S J X : Type} [Field E] {T D : Request S J X} {w k : ℕ}
    (L : Lane E T D w k)

theorem send_left (i : Fin (4*k+3)) :
    L.send (Pi.single (start k (.inl i)) 1) =
      ((fun j => runRows L.forward i (srcEnd k (.inl j)),
        runRows L.forward i (srcEnd k (.inr 0))),0) := by
  have he : Lane.split k (Pi.single (start k (.inl i)) (1:E)) = (Pi.single i 1,0) := by
    apply Prod.ext
    · funext j
      change (Pi.single (start k (.inl i)) (1:E) : Lane.Deck E k)
        (start k (.inl j)) = (Pi.single i (1:E) : Fin (4*k+3) → E) j
      simp [Pi.single_apply]
    · funext j
      change (Pi.single (start k (.inl i)) (1:E) : Lane.Deck E k) (start k (.inr j)) = 0
      simp
  change ((emit k) (L.forward (Lane.split k (Pi.single (start k (.inl i)) (1:E))).1), (Lane.split k (Pi.single (start k (.inl i)) (1:E))).2) = _
  rw [he]
  have hr := run_rows L.forward (Pi.single i 1)
  rw [single_one_vecMul] at hr
  dsimp only
  rw [← hr]
  rfl

theorem send_right (i : Fin (2*k)) :
    L.send (Pi.single (start k (.inr i)) 1) = ((0,0),Pi.single i 1) := by
  have he : Lane.split k (Pi.single (start k (.inr i)) (1:E)) = (0,Pi.single i 1) := by
    apply Prod.ext
    · funext j
      change (Pi.single (start k (.inr i)) (1:E) : Lane.Deck E k) (start k (.inl j)) = 0
      simp
    · funext j
      change (Pi.single (start k (.inr i)) (1:E) : Lane.Deck E k)
        (start k (.inr j)) = (Pi.single i (1:E) : Fin (2*k) → E) j
      simp [Pi.single_apply]
  change ((emit k) (L.forward (Lane.split k (Pi.single (start k (.inr i)) (1:E))).1), (Lane.split k (Pi.single (start k (.inr i)) (1:E))).2) = _
  rw [he]
  simp
  rfl

theorem receive_early (a : Fin (4*k+2) → E) (t : E) (y : Lane.Free E k)
    (j : Fin (4*k+2)) :
    L.receive (a,t,y) (finish k (.inl j)) = a j :=
  congrFun (congrArg Prod.fst ((Lane.merge k).symm_apply_apply
    (a,L.backward ((accept k).symm (t,y))))) j

theorem receive_late (a : Fin (4*k+2) → E) (t : E) (y : Lane.Free E k)
    (j : Fin (2*k+1)) :
    L.receive (a,t,y) (finish k (.inr j)) = L.backward ((accept k).symm (t,y)) j :=
  congrFun (congrArg Prod.snd ((Lane.merge k).symm_apply_apply
    (a,L.backward ((accept k).symm (t,y))))) j

theorem receive_gate (a : Fin (4*k+2) → E) (t : E) (j : Fin (2*k+1)) :
    L.receive (a,t,0) (finish k (.inr j)) = t * runRows L.backward (dstEnd k (.inl 0)) j := by
  rw [receive_late]
  have he : (accept k).symm (t,(0:Lane.Free E k)) =
      t • Pi.single (dstEnd k (.inl 0)) (1:E) := by
    apply (accept k).injective
    rw [LinearEquiv.apply_symm_apply,map_smul]
    apply Prod.ext
    · change t = t * (Pi.single (dstEnd k (.inl 0)) (1:E) : Fin (2*k+1) → E)
        (dstEnd k (.inl 0))
      simp
    · funext i
      change (0:E) = t * (Pi.single (dstEnd k (.inl 0)) (1:E) : Fin (2*k+1) → E)
        (dstEnd k (.inr i))
      simp
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul,← run_rows,single_one_vecMul]
  rfl

theorem receive_free (i : Fin (2*k)) (j : Fin (2*k+1)) :
    L.receive (0,0,Pi.single i 1) (finish k (.inr j)) = runRows L.backward (dstEnd k (.inr i)) j := by
  rw [receive_late]
  have he : (accept k).symm (0,Pi.single i (1:E)) = Pi.single (dstEnd k (.inr i)) (1:E) := by
    apply (accept k).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (0:E) = (Pi.single (dstEnd k (.inr i)) (1:E) : Fin (2*k+1) → E)
        (dstEnd k (.inl 0))
      simp
    · funext l
      change (Pi.single i (1:E) : Lane.Free E k) l =
        (Pi.single (dstEnd k (.inr i)) (1:E) : Fin (2*k+1) → E) (dstEnd k (.inr l))
      simp [Pi.single_apply]
  rw [he,← run_rows,single_one_vecMul]
  rfl

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.receive_gate
