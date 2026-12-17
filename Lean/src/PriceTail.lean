import PriceRoad

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E J : Type} [Field E] {s : ℕ}
  (R : (Fin s → E) ≃ₗ[E] (Fin s → E))
  (o : Option J → ℕ) (ho : Function.Injective o)
  (j : Fin s ⊕ J) (y : Fin s ⊕ J → E)

theorem earlier_inspection (hy : letI := reading o ho s
    First j (fun k => Probe R k y)) (k : Fin s ⊕ J) (hk : o (part j) < o (part k)) :
    y k = 0 := by
  letI := reading o ho s
  have ha (i : Fin s ⊕ J) (h : o (part j) < o (part i)) : Probe R i y = 0 :=
    hy.2 i (lt_of_not_ge fun he => (not_le.mpr h) (read_rev o ho j i he))
  cases k with
  | inr k => exact ha (.inr k) hk
  | inl k =>
    have h₀ : R (fun i => y (.inl i)) = 0 := funext fun i => ha (.inl i) hk
    exact congrFun (R.injective (h₀.trans (map_zero R).symm)) k

def leadPart (o : Option J → ℕ) (j : Fin s ⊕ J) (y : Fin s ⊕ J → E) (k : Fin s ⊕ J) :=
  if o (part k) = o (part j) then y k else 0

def laterPart (o : Option J → ℕ) (j : Fin s ⊕ J) (y : Fin s ⊕ J → E) (k : Fin s ⊕ J) :=
  if o (part k) < o (part j) then y k else 0

theorem split_inspection (hy : y = 0 ∨ letI := reading o ho s
    First j (fun k => Probe R k y)) (k : Fin s ⊕ J) :
    y k = leadPart o j y k + laterPart o j y k := by
  rcases hy with rfl|h
  · simp [leadPart,laterPart]
  rcases lt_trichotomy (o (part k)) (o (part j)) with h'|h'|h'
  · rw [leadPart,laterPart,ite_eq_right h'.ne,ite_eq_left h',zero_add]
  · rw [leadPart,laterPart,ite_eq_left h',ite_eq_right (not_lt.mpr h'.ge),add_zero]
  · rw [leadPart,laterPart,ite_eq_right h'.ne',ite_eq_right (not_lt.mpr h'.le),
      earlier_inspection R o ho j y h k h',zero_add]

theorem scalar_lead [DecidableEq J] (i : J) (h : letI := reading o ho s
    First (.inr i) (fun k => Probe R k y)) :
    leadPart o (.inr i) y = Pi.single (.inr i) (1:E) := by
  have ht : y (.inr i) = 1 := h.1
  funext k
  by_cases e : k = .inr i
  · subst k
    simp [leadPart,ht]
  have hne : part k ≠ part (.inr i : Fin s ⊕ J) := by
    cases k with
    | inl => simp [part]
    | inr l => exact fun h => e (congrArg Sum.inr (Option.some.inj h))
  rw [leadPart,ite_eq_right (ho.ne hne),Pi.single_eq_of_ne e]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.split_inspection
