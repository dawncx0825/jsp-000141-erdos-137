import PriceExit
import PriceMainMark

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ J : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype J] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (g : Branch E r → Gal(E/F))
  (z : Fin 2 → 𝓞 E) (D : Band)

def mainJet (G : Branch E r → J → Form (b.alphabet E) β)
    (h : Branch E r → J → ℕ) (τ : J → ℝ) :=
  univ.sup fun c => univ.sup fun j =>
    rowJet T I (realSlot v c) (h c j) (Strip.rect b D (τ j)) (G c j)

def auxForm (γ : Type) [Fintype γ] (n : ℕ) (j : Whole m k) :
    Form (b.alphabet E) (γ ⊕ Fin (n+1) ⊕ Whole m k) :=
  modForm _ (rightPad (Pi.single (.inr j) 1))

def mainForm (γ : Type) [Fintype γ] (m : α → ℕ) (k n : ℕ) (c : Branch E r) (j : Fin (n+1)) :
    Form (b.alphabet E) (γ ⊕ Fin (n+1) ⊕ Whole m k) :=
  modForm _ (rightPad (Sum.elim (rho (R:=𝓞 E) n (integralMark (g c) z) j) (fun _ => 0)))

def plan (c : Branch E r) := Sum.elim (d c) (fun i => marks v r X t (U i) c)

theorem exit_main (hs : r ≤ b.shifts) (τ : Fin (n+1) ⊕ Whole m k → ℝ)
    (c : Branch E r) (i : Fin (n+1) ⊕ Whole m k) :
    rowJet T I (realSlot v c) (plan v U r X t d c i) (Strip.rect b D (τ i))
      (modForm _ (rightPad (α:=γ) (paidRow (g c) z (plan v U r X t d c) i))) ≤
        exitRegister v T I U r X t (auxForm v (b:=b) γ n) D (τ ∘ Sum.inr) ⊔
          mainJet v T I r D (mainForm v (b:=b) r g z γ m k n) d (τ ∘ Sum.inl) := by
  by_cases h : plan v U r X t d c i = 0
  · have he : (realSlot v c).1 ≤ b.shifts := (Nat.le_of_lt_succ c.1.isLt).trans hs
    simp [rowJet,h,T.jet_zero I he]
  rw [paidRow,ite_eq_right h]
  cases i with
  | inl i =>
    refine le_sup_of_le_right ?_
    unfold mainJet
    exact Finset.le_sup_of_le (mem_univ c) (Finset.le_sup_of_le (mem_univ i) le_rfl)
  | inr i =>
    refine le_sup_of_le_left ?_
    exact exit_covers v T I U r X t (auxForm v (b:=b) γ n) D (τ ∘ Sum.inr) i c
      (Nat.pos_of_ne_zero h)

end
end Erdos137.Price
#print axioms Erdos137.Price.exit_main
