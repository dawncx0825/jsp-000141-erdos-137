import GeomNode

/- Graph form of S §A4's Jacobi transform. We work with the two
   residual vectors x-Cp and p-C* x to avoid expanding inverse Gram
   matrices. The norm and alternating identities hold for every pair. -/
noncomputable section
namespace Erdos137.Relative.Hermite
variable {I : Type} [Fintype I]

structure Node (I : Type) [Fintype I] where
  C : Mat I
  T : Mat I
  sym : Sym C
  strict : Strict C
  gram : ∀ x y : Vec I, dot (run T x) (run (flip T) y) =
    dot x y - dot (run C x) (run (flip C) y)

namespace Node
variable (N : Node I)

theorem norm_T (x : Vec I) :
    energy (run N.T x) = energy x - energy (run N.C x) := by
  have h := N.gram x (bar x)
  simpa only [energy, run_flip, bar_bar] using h

theorem injective_T : Function.Injective (run N.T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have he := N.norm_T x
  rw [hx,energy_zero] at he
  exact (sub_pos.mpr (contract N.strict _ h)).ne he

theorem injective_conj : Function.Injective (run (flip N.T)) := by
  intro x y h
  rw [run_flip, run_flip] at h
  have t := congrArg bar h
  simp only [bar_bar] at t
  simpa using congrArg bar (N.injective_T t)

theorem energy_sub (x y : Vec I) :
    energy (x-y) = energy x + energy y - 2 * dot (bar x) y := by
  simp only [energy, bar_sub, dot_sub_l, dot_sub_r, ← bar_dot x y, dot_symm y (bar x)]
  ring

theorem norm_graph (x p : Vec I) :
    energy (run (flip N.T) x) - energy (run N.T p) =
      energy (x - run N.C p) - energy (p - run (flip N.C) x) := by
  rw [run_flip, run_flip, energy_bar, N.norm_T, N.norm_T,
    energy_sub, energy_sub, energy_bar, energy_bar,
    dot_bars, run_sym N.sym, dot_symm (run N.C (bar x)) p]
  ring

theorem alt_graph (x y p q : Vec I) :
    dot (run N.T p) (run (flip N.T) y) - dot (run N.T q) (run (flip N.T) x) =
      dot (p - run (flip N.C) x) (y - run N.C q) -
      dot (q - run (flip N.C) y) (x - run N.C p) := by
  rw [N.gram, N.gram]
  simp only [dot_sub_l, dot_sub_r]
  rw [run_sym N.sym p q, dot_symm (run N.C p) q,
    ← run_sym (flip_sym N.sym) x y, dot_symm x (run (flip N.C) y),
    dot_symm (run N.C p) (run (flip N.C) y), dot_symm (run N.C q) (run (flip N.C) x)]
  ring

def J (Z : Mat I) : Op I := LinearMap.id + (run Z).comp (run N.C)
theorem J_apply (Z : Mat I) (x : Vec I) : N.J Z x = x + run Z (run N.C x) := rfl

theorem injective_J (Z : Mat I) (hz : Strict Z) : Function.Injective (N.J Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [J_apply] at hx
  by_contra hne
  have h : run Z (run N.C x) = -x := eq_neg_of_add_eq_zero_left ((add_comm ..).trans hx)
  have hc : run N.C x ≠ 0 := by
    intro he
    simp [he, hne] at hx
  have he := contract hz _ hc
  rw [h,energy_neg] at he
  exact (contract N.strict _ hne).not_ge he.le

end Node
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.norm_graph
#print axioms Erdos137.Relative.Hermite.Node.alt_graph
