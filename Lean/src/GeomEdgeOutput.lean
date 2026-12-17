import GeomScoreCold

/- S §A4 last affine map, in the original coordinates of the cascade.
   All corrections are made *after* the b-independent approximation.
   The common specialization sends D to one. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton MvPolynomial
open scoped Classical

variable {A X I K : Type} [Field A] [Field K] [NumberField K]
  [Fintype I] [Finite X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {R : Wired A X ι} {j : K →+* A}

/-- The polynomial corrections, before multiplying by 1-D. -/
structure Outlet (R : Wired A X ι) where
  coord : I → Var X ι
  z : X → I → Poly A X ι
  seed : ∀ x i, MvPolynomial.X (coord i) * specialize (z x i) = R.poly i x
  c : I → I → A
  r : I → MvPolynomial (Var X ι) A
  cov : I → I → MvPolynomial (Var X ι) A
  cov_symm : ∀ i k, cov i k = cov k i
  scalar : MvPolynomial (Var X ι) A

namespace Outlet
variable (O : Outlet R)

def V (i : I) : Poly A X ι := MvPolynomial.X (some (O.coord i))

def cross (i k : I) : Poly A X ι := warp (C (O.c i k) * MvPolynomial.X (O.coord i))

def model : Model R where
  φ := 1 + warp O.scalar
  y x i := O.V i * O.z x i + ∑ k, O.cross i k * O.z x k + warp (O.r i)
  Z i k := warp (O.cov i k)
  symm i k := by rw [O.cov_symm]
  one := by rw [map_add,map_one,warp_spec,add_zero]
  zero i k := warp_spec _
  orig x i := by
    have h : specialize (O.V i) = MvPolynomial.X (O.coord i) := by
      simp [V,specialize,Newton.coord]
    simp [map_sum,cross,warp_spec,h,O.seed]

def input (S : Gauss.System j) (v : Option (Var X ι) → ℝ) (i : I) (x : X) :=
  S.arena.eval v (O.V i * O.z x i)

structure Scores (w : Var X ι → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  scalar : High w M O.scalar
  offset : ∀ i, High w M (O.r i)
  cov : ∀ i k, High w M (O.cov i k)
  ordered : ∀ i k, O.c i k ≠ 0 → w (O.coord k) + M ≤ w (O.coord i)

variable {w : Var X ι → ℝ} {M : ℝ}

omit [Finite X] [Nonempty X] in
theorem cross_high (h : O.Scores w M) (i k : I) :
    High (shiftWeight w M) (w (O.coord k)) (O.cross i k) := by
  by_cases hh : O.c i k = 0
  · simp only [cross,hh,map_zero,zero_mul,warp,mul_zero]
    exact High.zero
  · exact (((High.var (A := A) (w := w) (O.coord i)).left (O.c i k)).warp h.nonneg).weaken
      (le_sub_iff_add_le.mpr (h.ordered _ _ hh))

end Outlet
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Outlet.model
#print axioms Erdos137.Relative.Hermite.Outlet.cross_high
