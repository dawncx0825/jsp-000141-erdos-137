import GeomNodeSqueeze

/- Exact changes in the Hermite cost, including the cross term. -/
noncomputable section
namespace Erdos137.Relative.Hermite
variable {I : Type} [Fintype I] {Z : Mat I}

theorem sol_eq (hz : Strict Z) (W : Vec I) :
    W = solution Z hz W + run Z (bar (solution Z hz W)) :=
  funext (solution_spec _ _ _)

theorem Q_eq (hz : Strict Z) {W v : Vec I} (hv : W = v + run Z (bar v)) :
    Q Z hz W = dot (bar v) W := by
  have hh : solution Z hz W = v := hz.bijective.injective ((sol_eq hz W).symm.trans hv)
  rw [Q,cost,hh]

theorem translate (hz : Strict Z) (hs : Sym Z) (W h : Vec I) :
    Q Z hz (W+h+run Z (bar h)) =
      Q Z hz W + dot (bar h) (W+W+h+run Z (bar h)) := by
  let v := solution Z hz W
  have hv : W = v + run Z (bar v) := sol_eq hz W
  have he : W+h+run Z (bar h) = (v+h)+run Z (bar (v+h)) := by
    rw [bar_add, map_add, hv]
    abel
  rw [Q_eq hz he, Q_eq hz hv, bar_add, dot_add_l, dot_add_r, dot_add_r,
    run_sym hs (bar v) (bar h), dot_symm (run Z (bar v)) (bar h),
    bar_dot v h, dot_symm v (bar h)]
  rw [hv]
  simp only [dot_add_r]
  ring

namespace Node
variable (N : Node I) (hz : Strict Z)

private theorem cost_T {w v : Vec I} (hw : v = w + run (flip N.C) (bar w)) (p : Vec I) :
    dot (bar (run N.T w)) (run N.T p) = dot (bar v) p - dot v (run N.C p) := by
  have h := N.gram p (bar w)
  simp only [run_flip, bar_bar] at h
  rw [dot_symm, h, hw, run_flip, bar_bar, bar_add, bar_bar, dot_add_l, dot_add_l,
    ← run_sym N.sym w, dot_symm p (bar w), dot_symm (run N.C p) (bar (run N.C w))]
  ring

private theorem updated {p w v W : Vec I} (hp : W = p + run Z (run N.C p))
    (hv : W = v + run Z (bar v)) (hw : v = w + run (flip N.C) (bar w)) :
    run N.T p = run N.T w + run (N.squeeze hz) (bar (run N.T w)) := by
  have hbar : bar v = bar w + run N.C w := by rw [hw,run_flip,bar_bar,bar_add,bar_bar]
  have hg : N.graph (Z := Z) (bar w) (p-w) := by
    rw [graph, show p-w-run (flip N.C) (bar w) = p-v by rw [hw]; abel,
      map_sub (run N.C), show bar w - (run N.C p - run N.C w) = bar v - run N.C p by rw [hbar]; abel,
      map_sub]
    rw [show run Z (bar v) = W - v by rw [hv]; abel, show run Z (run N.C p) = W - p by rw [hp]; abel]
    abel
  have he := N.squeeze_graph hz _ _ hg
  rw [run_flip, bar_bar, map_sub] at he
  rw [he]
  abel

theorem change (hs : Sym Z) (W : Vec I) :
    Q (N.squeeze hz) (N.squeeze_strict hz) (N.transformed hz W) =
      Q Z hz W - dot W (run N.C (N.solveJ hz W)) := by
  let p := N.solveJ hz W
  let v := solution Z hz W
  let w := bar (solution N.C N.strict (bar v))
  have hp : W = p + run Z (run N.C p) := (apply_inv (N.J Z) (N.injective_J Z hz) W).symm
  have hv : W = v + run Z (bar v) := sol_eq hz W
  have hw : v = w + run (flip N.C) (bar w) := by
    have h := congrArg bar (sol_eq N.strict (bar v))
    rw [bar_bar, bar_add] at h
    rw [run_flip, bar_bar]
    exact h
  change Q _ _ (run N.T p) = Q Z hz W - dot W (run N.C p)
  rw [Q_eq _ (N.updated hz hp hv hw), Q_eq _ hv, N.cost_T hw]
  have h₁ : dot (bar v) W = dot (bar v) p + dot (bar v) (run Z (run N.C p)) :=
    by rw [hp, dot_add_r]
  have h₂ : dot W (run N.C p) = dot v (run N.C p) + dot (run Z (bar v)) (run N.C p) :=
    by rw [hv, dot_add_l]
  rw [h₁, h₂, run_sym hs]
  ring

end Node
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.change
#print axioms Erdos137.Relative.Hermite.translate
