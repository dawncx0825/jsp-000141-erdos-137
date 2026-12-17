import PriceCableMatrix
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset Setting
open scoped Classical
noncomputable section
variable {E X S C : Type} [Field E] {T D : ℕ → Request S C X} {m w k N : ℕ}
    (L : ∀ i : Fin m, Lane E (T i) (D i) w k)
    (F : (Fin m → E) →ₗ[E] (Space E N × (Fin m → E)))
    (R : Space E N ≃ₗ[E] Space E N)
    (a : Fin m) (u : Fin (6*k+3))

theorem start_coordinate (b : Fin m) :
    startPorts L (Pi.single (a,u) 1) b =
      if a = b then (L a).send (Pi.single u 1) else 0 := by
  rw [startPorts]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    congr 1
    funext j
    change (Pi.single (a,u) (1:E) : Panel m k → E) (a,j) = _
    simp [Pi.single_apply]
  · rw [ite_eq_right h,show pack b (Pi.single (a,u) (1:E)) = 0 from ?_,map_zero]
    funext j
    change (Pi.single (a,u) (1:E) : Panel m k → E) (b,j) = 0
    simp [Pi.single_apply,(Ne.symm h)]

theorem live_coordinate :
    live L (Pi.single (a,u) 1) =
      ((L a).send (Pi.single u 1)).1.2 • (Pi.single a (1:E) : Fin m → E) := by
  funext b
  change (startPorts L (Pi.single (a,u) 1) b).1.2 = _
  rw [start_coordinate]
  by_cases h : a = b
  · subst b; simp
  simp [h,Pi.single_eq_of_ne (Ne.symm h)]

theorem primary_coordinate :
    R (panelMap L F (Pi.single (a,u) 1)).1 =
      ((L a).send (Pi.single u 1)).1.2 • R (F (Pi.single a 1)).1 := by
  change R (F (live L (Pi.single (a,u) 1))).1 = _
  rw [live_coordinate,map_smul,Prod.smul_fst,map_smul]

theorem aux_coordinate (b : Fin m) (v : Fin (6*k+3)) :
    (panelMap L F (Pi.single (a,u) 1)).2 (b,v) =
      let t := (L a).send (Pi.single u 1)
      (L b).receive ((if a = b then t.1.1 else 0), t.1.2 * (F (Pi.single a 1)).2 b,
        (if a = b then t.2 else 0)) v := by
  rw [panel_at,Frame.finish,start_coordinate,live_coordinate,map_smul]
  by_cases h : a = b <;> simp only [h,ite_true,ite_false] <;> rfl

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.aux_coordinate
