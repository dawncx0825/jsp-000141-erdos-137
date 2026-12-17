import GeomNodeGraph

/- The Siegel disk map takes strict symmetric contractions to strict
   symmetric contractions. Finite-dimensional inverses are constructed
   from the injectivity proved in GeomNodeGraph. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
variable {I : Type} [Fintype I]

def inverse (f : Op I) (h : Function.Injective f) : Op I :=
  (LinearEquiv.ofBijective f ⟨h, LinearMap.surjective_of_injective h⟩).symm.toLinearMap

@[simp] theorem inv_apply (f : Op I) (h : Function.Injective f) (x : Vec I) :
    inverse f h (f x) = x :=
  (LinearEquiv.ofBijective f ⟨h, LinearMap.surjective_of_injective h⟩).symm_apply_apply x

@[simp] theorem apply_inv (f : Op I) (h : Function.Injective f) (x : Vec I) :
    f (inverse f h x) = x :=
  (LinearEquiv.ofBijective f ⟨h, LinearMap.surjective_of_injective h⟩).apply_symm_apply x

variable (N : Node I) {Z : Mat I} (hz : Strict Z)

def solveJ : Op I := inverse (N.J Z) (N.injective_J Z hz)

def solveT : Op I := inverse (run (flip N.T)) N.injective_conj

def squeeze : Mat I :=
  asMat ((run N.T).comp ((N.solveJ hz).comp ((run Z + run (flip N.C)).comp N.solveT)))

def transformed (W : Vec I) := run N.T (N.solveJ hz W)

def graph (x p : Vec I) : Prop := p - run (flip N.C) x = run Z (x - run N.C p)

theorem graph_iff (x p : Vec I) : N.graph (Z := Z) x p ↔
    N.J Z p = run Z x + run (flip N.C) x := by
  rw [graph, map_sub, J_apply]
  constructor
  · intro h
    have he := congrArg (fun z => z + run (flip N.C) x + run Z (run N.C p)) h
    rw [sub_add_cancel] at he
    exact he.trans (by abel)
  · intro h
    have he := congrArg (fun z => z - run Z (run N.C p) - run (flip N.C) x) h
    rw [add_sub_cancel_right] at he
    exact he.trans (by abel)

theorem squeeze_graph (x p : Vec I) (h : N.graph (Z := Z) x p) :
    run (N.squeeze hz) (run (flip N.T) x) = run N.T p := by
  rw [squeeze, run_mat]
  simp only [LinearMap.comp_apply, solveT, inv_apply, LinearMap.add_apply,
    ← (N.graph_iff _ _).mp h, solveJ, inv_apply]

theorem param (w : Vec I) :
    ∃ x p, w = run (flip N.T) x ∧ run (N.squeeze hz) w = run N.T p ∧ N.graph (Z := Z) x p := by
  let x := N.solveT w
  let p := N.solveJ hz (run Z x + run (flip N.C) x)
  have h : N.graph (Z := Z) x p := (N.graph_iff _ _).mpr (by simp [p, solveJ])
  have he : w = run (flip N.T) x := by simp [x, solveT]
  exact ⟨x,p,he, (congrArg _ he).trans (N.squeeze_graph hz x p h), h⟩

theorem squeeze_strict : Strict (N.squeeze hz) := by
  intro w hw
  suffices energy (run (N.squeeze hz) w) < energy w by
    simpa only [energy, dot_bar, run_act] using this
  obtain ⟨x,p,hx,hp,h⟩ := N.param hz w
  have he := N.norm_graph x p
  rw [← hx, ← hp, h] at he
  have hn : x - run N.C p ≠ 0 := by
    intro h₀
    have hxi : x ≠ 0 := by
      intro hzero
      exact hw (by rw [hx, hzero, map_zero])
    have hpi : p ≠ 0 := by
      intro hzero
      exact hxi (by rw [sub_eq_zero.mp h₀, hzero, map_zero])
    have hbi : bar x ≠ 0 := by
      intro hzero
      exact hxi (by simpa using congrArg bar hzero)
    have he₁ := contract N.strict _ hpi
    have he₂ := contract N.strict _ hbi
    rw [graph, h₀, map_zero] at h
    rw [← sub_eq_zero.mp h₀] at he₁
    rw [← energy_bar (run N.C _), ← run_flip, ← sub_eq_zero.mp h, energy_bar] at he₂
    exact he₁.not_ge he₂.le
  rw [← sub_pos, he]
  exact sub_pos.mpr (contract hz _ hn)

theorem squeeze_sym (hs : Sym Z) : Sym (N.squeeze hz) := by
  apply sym_of_dot
  intro u v
  obtain ⟨x,p,hx,hp,h⟩ := N.param hz u
  obtain ⟨y,q,hy,hq,k⟩ := N.param hz v
  have he := N.alt_graph x y p q
  rw [← hx, ← hy, ← hp, ← hq, h, k, ← run_sym hs, dot_symm (x - run N.C p)] at he
  exact (dot_symm _ _).trans (sub_eq_zero.mp (he.trans (sub_self _))).symm

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.squeeze_strict
#print axioms Erdos137.Relative.Hermite.Node.squeeze_sym
