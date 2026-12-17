import GeomNodeChange

/- Diagonal disk rotations and their exact boundary action on Q. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {Z : Mat I}

def phase (d x : Vec I) := fun i => d i * x i
def rotate (d : Vec I) (Z : Mat I) : Mat I := fun i j => d i * Z i j * d j

omit [Fintype I] in
theorem rotate_sym (d : Vec I) (h : Sym Z) : Sym (rotate d Z) := by
  intro i j
  unfold rotate
  rw [h i j]
  ring

theorem run_rotate (d : Vec I) (Z : Mat I) (x : Vec I) :
    run (rotate d Z) x = phase d (run Z (phase d x)) := by
  funext i
  simp only [run_act, act, rotate, phase, mul_sum, mul_assoc]

theorem phase_bound (d : Vec I) (hd : ∀ i, ‖d i‖ ≤ 1) (x : Vec I) :
    energy (phase d x) ≤ energy x := by
  rw [energy, energy, dot_bar, dot_bar]
  exact sum_le_sum fun i _ => by
    rw [phase, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd i)) _

theorem rotate_strict (d : Vec I) (hd : ∀ i, ‖d i‖ ≤ 1) (h : Strict Z) :
    Strict (rotate d Z) := by
  intro x hx
  rw [← dot_bar, ← dot_bar, ← run_act, run_rotate]
  by_cases he : phase d x = 0
  · have hpos := lt_of_le_of_lt (energy_nonneg _) (contract h _ hx)
    rw [he,map_zero,show phase d 0 = 0 by funext i; simp [phase]]
    exact (show energy (0 : Vec I) < energy x by simpa using hpos)
  exact (phase_bound d hd _).trans_lt ((contract h _ he).trans_le (phase_bound d hd x))

omit [Fintype I] in
theorem phase_conj (d : Vec I) (hd : ∀ i, ‖d i‖ = 1) (x : Vec I) :
    phase d (bar (phase d x)) = bar x := by
  funext i
  simp only [phase, bar, map_mul, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
  simp

theorem phase_dot (d : Vec I) (hd : ∀ i, ‖d i‖ = 1) (x y : Vec I) :
    dot (bar (phase d x)) (phase d y) = dot (bar x) y := by
  have h : dot (phase d (bar (phase d x))) y = dot (bar (phase d x)) (phase d y) := by
    exact sum_congr rfl fun i _ => by unfold phase; congr 1; ring
  rw [← h, phase_conj d hd]

theorem rotate_Q (d : Vec I) (hd : ∀ i, ‖d i‖ = 1) (hz : Strict Z) (W : Vec I) :
    Q (rotate d Z) (rotate_strict d (fun i => (hd i).le) hz) (phase d W) = Q Z hz W := by
  let v := solution Z hz W
  have hv : W = v + run Z (bar v) := sol_eq hz W
  have he : phase d W = phase d v + run (rotate d Z) (bar (phase d v)) := by
    rw [run_rotate, phase_conj d hd, hv]
    funext i
    simp [phase, mul_add]
  rw [Q_eq _ he, Q_eq _ hv, phase_dot d hd]

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.rotate_Q
