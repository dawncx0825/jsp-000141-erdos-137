import GeomPaintEval

/- All inputs at one sheet are linear in the socket variables, before
   centering. There is no letter at a prelude coordinate. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField MvPolynomial
open scoped Classical ComplexConjugate

variable {K F X D I : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}
    {c : I ↪ D} (P : Mux K A Unit D 1) (g : Factor)
    (e : K →+* F) (σ : K →+* ℂ) (τ : F →+* ℂ)
    {l : ℝ} (x : (P.grid g n).Assign l)

namespace Device

def raw : Vec (Live c n q) := fun i => τ (base P g e x i)

theorem base_zero (p : Live c n q) (hp : p.val.2.val = 0) :
    raw P g e τ x p = 0 := by
  rw [raw,base,show p.val.2 = 0 from Fin.ext hp,Fin.cases_zero,map_zero]

theorem present (he : τ.comp e = σ) :
    raw (n := n) (c := c) (q := q) P g e τ x =
      ∑ j : Socket c n q, input P g σ τ x j • Pi.single j.val.1 (1:ℂ) := by
  funext p
  by_cases hp : p.val.2.val = 0
  · rw [base_zero P g e τ x p hp,Finset.sum_apply]
    symm
    refine sum_eq_zero fun j _ => ?_
    have h : p ≠ j.val.1 := by intro ht; rw [ht,j.property] at hp; omega
    simp [h]
  have hj : p.val.2.val-1 < n+1 := by omega
  let a : Socket c n q := ⟨(p,⟨_,hj⟩),show p.val.2.val = (p.val.2.val-1)+1 by omega⟩
  rw [Finset.sum_apply,sum_eq_single a]
  · have h : raw P g e τ x p = input P g σ τ x a := base_at P g e σ τ x he a
    rw [h]
    simp [a]
  · intro b _ hb
    have h : p ≠ b.val.1 := by
      intro ht
      apply hb
      refine Subtype.ext (Prod.ext ht.symm (Fin.ext ?_))
      change b.val.2.val = p.val.2.val - 1
      rw [ht,b.property]
      omega
    simp [h]
  simp

def primary (L : Op (Live c n q)) (t : Socket c n q × Bool) : Vec (Live c n q) :=
  if t.2 then 0 else L (Pi.single t.1.val.1 1)

def secondary (L : Op (Live c n q)) (t : Socket c n q × Bool) : Vec (Live c n q) :=
  if t.2 then bar (L (Pi.single t.1.val.1 1)) else 0

variable {α : Type} (L : Op (Live c n q))
theorem primary_eq (he : τ.comp e = σ) :
    Node.constants (α := α) (L (raw P g e τ x)) =
      Node.gather (fun t => C (digit P g σ τ x t)) (primary L) := by
  rw [present P g e σ τ x he,map_sum]
  funext i
  simp [Node.constants,Node.gather,Fintype.sum_prod_type,primary,digit,
    Finset.sum_apply,smul_eq_mul]

theorem secondary_eq (he : τ.comp e = σ) :
    Node.constants (α := α) (bar (L (raw P g e τ x))) =
      Node.gather (fun t => C (digit P g σ τ x t)) (secondary L) := by
  rw [present P g e σ τ x he,map_sum]
  funext i
  simp [Node.constants,Node.gather,Fintype.sum_prod_type,secondary,digit,
    Finset.sum_apply,smul_eq_mul,bar]

end Device
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Device.primary_eq
#print axioms Erdos137.Relative.Multiplex.Clock.Device.secondary_eq
