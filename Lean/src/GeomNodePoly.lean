import GeomNodeIteration

/- Finite polynomial approximants over the phase variables. In each
   update the outer incoming matrix is retained even at truncation
   order zero. This keeps visible the two factors of its edge. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset MvPolynomial Filter
variable {I α : Type} [Fintype I] (N : Node I)
abbrev Pol (α : Type) := MvPolynomial α ℂ

def prodVec (Z : I → I → Pol α) (x : I → Pol α) : I → Pol α :=
  fun i => ∑ j, Z i j * x j

def evalVec (z : α → ℂ) (x : I → Pol α) : Vec I := fun i => eval z (x i)

def evalMat (z : α → ℂ) (Z : I → I → Pol α) : Mat I := fun i j => eval z (Z i j)

def constants (x : Vec I) : I → Pol α := fun i => MvPolynomial.C (x i)
def matrix (Z : Mat I) : I → I → Pol α := fun i j => MvPolynomial.C (Z i j)

omit [Fintype I] in
@[simp] theorem evalVec_add (z : α → ℂ) (x y : I → Pol α) :
    evalVec z (x+y) = evalVec z x + evalVec z y := by funext i; simp [evalVec]
omit [Fintype I] in
@[simp] theorem evalVec_sub (z : α → ℂ) (x y : I → Pol α) :
    evalVec z (x-y) = evalVec z x - evalVec z y := by funext i; simp [evalVec]
omit [Fintype I] in
@[simp] theorem evalVec_constants (z : α → ℂ) (x : Vec I) :
    evalVec z (constants x) = x := by funext i; simp [evalVec,constants]
omit [Fintype I] in
@[simp] theorem evalMat_matrix (z : α → ℂ) (Z : Mat I) :
    evalMat z (matrix Z) = Z := by funext i j; simp [evalMat,matrix]

@[simp] theorem evalVec_prod (z : α → ℂ) (Z : I → I → Pol α) (x : I → Pol α) :
    evalVec z (prodVec Z x) = run (evalMat z Z) (evalVec z x) := by
  funext i
  simp [evalVec,evalMat,prodVec,run_act,act]

def loop (Z : I → I → Pol α) (y : I → Pol α) : ℕ → I → Pol α
  | 0 => 0
  | n+1 => y - prodVec Z (prodVec (matrix N.C) (loop Z y n))

@[simp] theorem eval_loop (z : α → ℂ) (Z : I → I → Pol α) (y : I → Pol α) (n : ℕ) :
    evalVec z (N.loop Z y n) = N.iterate (evalMat z Z) (evalVec z y) n := by
  induction n with
  | zero => funext i; simp [evalVec,loop,iterate]
  | succ n ih => rw [loop,iterate,evalVec_sub,evalVec_prod,evalVec_prod,evalMat_matrix,ih]

def approx (Z : I → I → Pol α) (u : I → Pol α) (h : Vec I) (n : ℕ) :=
  u + constants h + prodVec Z (constants (bar h) -
    prodVec (matrix N.C) (N.loop Z (u + constants h + prodVec Z (constants (bar h))) n))

theorem approx_bound (z : α → ℂ) (Z : I → I → Pol α) (u : I → Pol α) (h : Vec I)
    (hz : Strict (evalMat z Z)) (n : ℕ) :
    let y := evalVec z u + h + run (evalMat z Z) (bar h)
    size (evalVec z (N.approx Z u h n) - N.solveJ hz y) ≤
      size (N.iterate (evalMat z Z) y n - N.solveJ hz y) := by
  intro y
  let x := N.iterate (evalMat z Z) y n
  let p := N.solveJ hz y
  have h₁ : evalVec z (N.approx Z u h n) =
      evalVec z u + h + run (evalMat z Z) (bar h - run N.C x) := by
    simp only [approx, evalVec_add, evalVec_constants, evalVec_prod, evalVec_sub, evalMat_matrix,
      eval_loop, x, y]
  have h₂ : p = evalVec z u + h + run (evalMat z Z) (bar h - run N.C p) :=
    N.transfer hz (evalVec z u) h
  have he : evalVec z (N.approx Z u h n) - p = -run (evalMat z Z) (run N.C (x-p)) := by
    rw [h₁, map_sub, map_sub, map_sub]
    rw [map_sub] at h₂
    calc
      _ = evalVec z u + h + (run (evalMat z Z) (bar h) - run (evalMat z Z) (run N.C x)) -
          (evalVec z u + h + (run (evalMat z Z) (bar h) - run (evalMat z Z) (run N.C p))) :=
        by rw [← h₂]
      _ = _ := by abel
  rw [he, size_neg]
  exact (size_le hz _).trans (size_le N.strict _)

theorem uniform_approx (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (z : α → ℂ) (Z : I → I → Pol α) (u : I → Pol α) (h : Vec I)
      (hz : Strict (evalMat z Z)),
      let y := evalVec z u + h + run (evalMat z Z) (bar h)
      size y ≤ M → size (evalVec z (N.approx Z u h n) - N.solveJ hz y) < ε := by
  filter_upwards [N.uniform_inverse M he] with n hn
  intro z Z u h hz y hy
  exact (N.approx_bound z Z u h hz n).trans_lt (hn _ hz y hy)

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.uniform_approx
