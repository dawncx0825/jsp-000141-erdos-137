import PricePrincipal
import PriceDenom

namespace Erdos137.Scalar.Frame
open Module NumberField Relative Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E F I : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {m : I → ℕ} {k n : ℕ}
  (g : Gal(E/F)) (z : Fin 2 → 𝓞 E)

def rowDen : Fin (n+1) ⊕ Whole m k → 𝓞 E :=
  Sum.elim (fun i => twist g (z 0)^i.val) (fun _ => 1)

def paidRow (d : Fin (n+1) ⊕ Whole m k → ℕ)
    (i : Fin (n+1) ⊕ Whole m k) : Fin (n+1) ⊕ Whole m k → 𝓞 E :=
  if d i = 0 then 0 else Sum.elim
    (fun j => Sum.elim (rho (R:=𝓞 E) n (integralMark g z) j) (fun _ => 0))
    (fun j => Pi.single (.inr j) 1) i

theorem rowDen_ne (hz : (z 0:E) ≠ 0) (i : Fin (n+1) ⊕ Whole m k) :
    (rowDen g z i:E) ≠ 0 := by
  rcases i with i|i
  · change (↑(twist g (z 0)^i.val) : E) ≠ 0
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow]
    exact pow_ne_zero _ ((map_ne_zero g.symm).mpr hz)
  exact one_ne_zero

theorem paid_eq (d : Fin (n+1) ⊕ Whole m k → ℕ)
    (R : (Fin (n+1) → E) ≃ₗ[E] (Fin (n+1) → E))
    (Z : Fin (n+1) ⊕ Whole m k → Fin (n+1) ⊕ Whole m k → E)
    (h₀ : ∀ i, d i = 0 → Z i = 0)
    (hm : ∀ i, 0 < d (.inl i) → Z (.inl i) = mainPiece R i)
    (ha : ∀ i, 0 < d (.inr i) → Z (.inr i) = Pi.single (.inr i) 1)
    {q : E} (hq : (z 1:E) = (z 0:E)*q) (a : Bool)
    (he : ∀ i, 0 < d (.inl i) → ∃ h,
      R = (change (rho n (Up.markMatrix q (g,a))) h).symm) :
    ∀ i j, (paidRow g z d i j:E) = (rowDen g z i:E) * Z i j := by
  intro i j
  by_cases h : d i = 0
  · simp [paidRow,h,h₀ _ h]
  rw [paidRow,ite_eq_right h]
  have hp := Nat.pos_of_ne_zero h
  rcases i with i|i
  · obtain ⟨hd,rfl⟩ := he i hp
    rw [hm i hp]
    rcases j with j|j
    · change (rho (R:=𝓞 E) n (integralMark g z) i j:E) =
        (↑(twist g (z 0)^i.val):E) * ((Pi.single i 1) ᵥ* rho n (Up.markMatrix q (g,a))) j
      conv_rhs => rw [RingOfIntegers.coe_eq_algebraMap,map_pow,single_one_vecMul]
      exact mark_clear g z n hq a i j
    change (0:E) = _ * 0
    rw [mul_zero]
  · rw [ha i hp]
    simp [rowDen,Pi.single_apply,apply_ite]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.paid_eq
