import GeomEdgeRun
import GeomEdgeIntegral
import GeomHermiteBound

/- Public connection of the finite backwards polynomial recursion,
   the final affine map at H, and the matrix comparison data. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton NumberField
open scoped BigOperators Classical

variable {n : ℕ} {A X I K : Type} [Field A] [Field K] [NumberField K] [Fintype I]
  {R : Rig A X (fun _ : I => Fin (n+1))} {j : K →+* A}

abbrev Ports (X I : Type) (n : ℕ) := Var X (fun _ : I => Fin (n+1))

structure Finish (R : Rig A X (fun _ : I => Fin (n+1))) where
  P : Run R
  c : I → I → A
  r : I → MvPolynomial (Ports X I n) A
  cov : I → I → MvPolynomial (Ports X I n) A
  cov_symm : ∀ i k, cov i k = cov k i
  scalar : MvPolynomial (Ports X I n) A

namespace Finish
variable (D : Finish R)

def outlet : Outlet (chain R) where
  coord i := wire i 0
  z x i := D.P.z x 0 i
  seed x i := D.P.seed x i
  c := D.c
  r := D.r
  cov := D.cov
  cov_symm := D.cov_symm
  scalar := D.scalar

structure Safe (w : Ports X I n → ℝ) (M : ℝ) : Prop where
  head : ∀ i, 0 ≤ w (D.outlet.coord i)
  terminal : D.outlet.Scores w M
  localTerm : ∀ j x i, High (shiftWeight w M) 0 (D.P.shift j x i)
  transfer : ∀ j i k, High (shiftWeight w M) 0 (D.P.trans j i k)

variable [Fintype X] [Nonempty X] {C ε t q M : ℝ} {b : ℕ}
   {w : ∀ _ : I, Fin (n+1) → ℝ} {u : Ports X I n → ℝ}

def place (S : Gauss.System j) (v : InfinitePlace K) (h : D.Safe u M)
    (r : Option (Ports X I n) → ℝ)
    (hs : t • r = shiftWeight u M - fill (extend X w (fee C ε b)) +
      q • fill (extend X w 0 - extend X w (fee C ε b)))
    (hm : ∀ i k, u (.inr (i, k)) = fee C ε b i k.val)
    (B Z : ℝ)
    (ha : ∀ σ : A →+* ℂ, σ.comp j = v.embedding →
      ∀ z : Option (Ports X I n) → ℂ, (∀ i, ‖z i‖ = Real.exp (r i)) →
        ∃ (g : D.outlet.model.Regular (MvPolynomial.eval₂Hom σ z) C) (L : ℝ),
          ‖MvPolynomial.eval₂Hom σ z D.outlet.model.φ‖ ≤ Real.exp L ∧ 0 ≤ L + Z ∧
          (𝔼 x, D.outlet.model.energy (MvPolynomial.eval₂Hom σ z) C g x) + L ≤ B) :
    PlaceData S (chain R) w C ε t q b v where
  model := D.outlet.model
  w₁ := shiftWeight u M
  radius := r
  shift := hs
  unchanged := hm
  f := D.outlet.input S (shiftWeight u M)
  bounded := D.outlet.input_av S h.head
    (fun x i => D.P.high h.localTerm h.transfer x 0 i)
  integral := D.outlet.integral S h.terminal
  B := B
  Z := Z
  average := ha

end Finish
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Finish.place
