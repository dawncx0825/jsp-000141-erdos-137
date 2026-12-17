import GeomNodeMargin
import GeomNodeAction

/- Uniform polynomial iteration on every incoming Siegel disk.
   The contraction rate depends only on the fixed node C, including
   when the edge phases approach the boundary of the polydisk. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Filter
open scoped Topology
variable {I : Type} [Fintype I] (N : Node I) {Z : Mat I} (hz : Strict Z)

def iterate (Z : Mat I) (y : Vec I) : ℕ → Vec I
  | 0 => 0
  | n+1 => y - run Z (run N.C (iterate Z y n))

theorem solve_eq (y : Vec I) :
    N.solveJ hz y = y - run Z (run N.C (N.solveJ hz y)) := by
  apply eq_sub_iff_add_eq.mpr
  exact apply_inv (N.J Z) (N.injective_J Z hz) y

theorem solve_bound {ρ : ℝ} (hρ : 0 < ρ) (hc : Margin N.C ρ) (y : Vec I) :
    size (N.solveJ hz y) ≤ size y / ρ := by
  let p := N.solveJ hz y
  have h := size_add y (-run Z (run N.C p))
  rw [← sub_eq_add_neg, ← N.solve_eq hz, size_neg] at h
  rw [le_div_iff₀ hρ]
  linarith only [h, size_le hz (run N.C p), hc p]

theorem iterate_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hc : Margin N.C ρ) (y : Vec I) (n : ℕ) :
    size (N.iterate Z y n - N.solveJ hz y) ≤ (1-ρ)^n * (size y / ρ) := by
  induction n with
  | zero => simpa [iterate] using N.solve_bound hz hρ hc y
  | succ n ih =>
    let p := N.solveJ hz y
    have e : N.iterate Z y (n+1) - p =
        -run Z (run N.C (N.iterate Z y n - p)) := by
      rw [iterate, map_sub, map_sub]
      have h : p = y - run Z (run N.C p) := N.solve_eq hz y
      calc
        _ = y - run Z (run N.C (N.iterate Z y n)) - (y - run Z (run N.C p)) := by rw [← h]
        _ = _ := by abel
    rw [e, size_neg, pow_succ', mul_assoc]
    exact (size_le hz _).trans ((hc _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hρ')))

theorem uniform_inverse (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Z : Mat I) (hz : Strict Z) (y : Vec I), size y ≤ M →
      size (N.iterate Z y n - N.solveJ hz y) < ε := by
  obtain ⟨ρ,hρ,hρ',hc⟩ := N.strict.margin
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hρ')
    (sub_lt_self 1 hρ)).mul_const (M/ρ)
  rw [zero_mul] at h
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with n hn
  intro Z hz y hy
  exact (N.iterate_bound hz hρ hρ' hc y n).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy hρ.le)
      (pow_nonneg (sub_nonneg.mpr hρ') n)) hn)

theorem transfer (u h : Vec I) :
    let p := N.solveJ hz (u + h + run Z (bar h))
    p = u + h + run Z (bar h - run N.C p) := by
  dsimp only
  rw [map_sub]
  exact (N.solve_eq hz _).trans (by abel)

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.uniform_inverse
#print axioms Erdos137.Relative.Hermite.Node.transfer
