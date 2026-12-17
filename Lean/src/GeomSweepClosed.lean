import GeomSweep
import UpPhasePrice
import UpExtendUpdate

/- Closed-function calculus for covariance, vector and phase.
   Conjugation is applied only to data fixed on the polydisk. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped Classical
variable {I X : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X]
    {A : (X → ℂ) → Prop} (h : ClosedFamily A)

omit [TopologicalSpace X] [CompactSpace X] in
theorem asMat_entry (f : Op I) (i j : I) : asMat f i j = f (Pi.single j 1) i := by
  have he := congrFun (congrArg DFunLike.coe (run_mat f)) (Pi.single j (1 : ℂ))
  exact (show asMat f i j = run (asMat f) (Pi.single j 1) i by
    simp [run_act,act,Pi.single_apply,mul_ite]).trans (congrFun he i)

structure InFamily (A : (X → ℂ) → Prop) (p : X → State I) : Prop where
  W : ∀ i, A (fun x => (p x).W i)
  Z : ∀ i j, A (fun x => (p x).Z i j)

namespace ClosedFamily
variable {p : X → State I}
include h

omit [CompactSpace X] in
theorem bilinear {y v : X → Vec I}
    (hy : ∀ i, A (fun x => y x i)) (hv : ∀ i, A (fun x => v x i)) :
    A (fun x => pairing (y x) (v x)) :=
  h.sum (f := fun i x => y x i * v x i) fun i => h.mul (hy i) (hv i)

omit [CompactSpace X] in
theorem spin (hp : InFamily A p) {d : X → Vec I}
    (hd : ∀ i, A (fun x => d x i)) (hb : ∀ x i, ‖d x i‖ ≤ 1) :
    InFamily A (fun x => (p x).spin (d x) (hb x)) :=
  ⟨fun i => h.mul (hd i) (hp.W i),
    fun i j => h.mul (h.mul (hd i) (hp.Z i j)) (hd j)⟩

omit [CompactSpace X] in
theorem shifted (hp : InFamily A p) (v : Vec I) (i : I) :
    A (fun x => Node.shifted (p x) v i) :=
  h.add (h.add (hp.W i) (h.const _))
    (h.apply_mat (Z := fun x => (p x).Z) (y := fun _ => bar v) hp.Z (fun _ => h.const _) i)

theorem jacobi (N : Node I) (hp : InFamily A p) (v : Vec I) (i : I) :
    A (fun x => N.solveJ (p x).hz (Node.shifted (p x) v) i) :=
  h.solve N (Z := fun x => (p x).Z) (y := fun x => Node.shifted (p x) v) hp.Z
    (h.shifted hp v) (fun x => (p x).hz) i

theorem squeeze (N : Node I) (hp : InFamily A p) (i j : I) :
    A (fun x => N.squeeze (p x).hz i j) := by
  let y := N.solveT (Pi.single j 1)
  let u x := run (p x).Z y + run (flip N.C) y
  have hu (k : I) : A (fun x => u x k) :=
    h.add (h.apply_mat (Z := fun x => (p x).Z) (y := fun _ => y) hp.Z
      (fun _ => h.const _) k) (h.const _)
  simp only [Node.squeeze,asMat_entry]
  exact h.apply_mat (Z := fun _ => N.T) (y := fun x => N.solveJ (p x).hz (u x))
    (fun _ _ => h.const _) (h.solve N (Z := fun x => (p x).Z) (y := u) hp.Z hu
      (fun x => (p x).hz)) i

theorem update (N : Node I) (hp : InFamily A p) (v : Vec I) :
    InFamily A (fun x => N.update (p x) v) :=
  ⟨h.apply_mat (Z := fun _ => N.T) (y := fun x => N.solveJ (p x).hz (Node.shifted (p x) v))
    (fun _ _ => h.const _) (h.jacobi N hp v),h.squeeze N hp⟩

theorem amplitude (N : Node I) (hp : InFamily A p) (v : Vec I) :
    A (fun x => N.amplitude (p x) v) := by
  let u x := (p x).W + (p x).W + v + run (p x).Z (bar v)
  let y x := N.solveJ (p x).hz (Node.shifted (p x) v)
  have hu (i : I) : A (fun x => u x i) :=
    h.add (h.add (h.add (hp.W i) (hp.W i)) (h.const _))
      (h.apply_mat (Z := fun x => (p x).Z) (y := fun _ => bar v) hp.Z (fun _ => h.const _) i)
  exact h.sub (h.bilinear (y := fun _ => bar v) (v := u) (fun _ => h.const _) hu)
    (h.bilinear (y := fun x => Node.shifted (p x) v) (v := fun x => run N.C (y x))
      (h.shifted hp v) (h.apply_mat (Z := fun _ => N.C) (y := y) (fun _ _ => h.const _)
        (h.jacobi N hp v)))

end ClosedFamily
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.ClosedFamily.update
#print axioms Erdos137.Relative.Hermite.ClosedFamily.amplitude
