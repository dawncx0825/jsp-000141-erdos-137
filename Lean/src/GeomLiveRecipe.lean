import GeomLiveBasis

/- The actual split, the current and preceding sheet, and the
   raw-letter map determine all data except the incoming covariance
   polynomial and the Neumann truncation. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField
open scoped Classical

def Hermite.identityNode (I : Type) [Fintype I] : Node I :=
  Layer.node (⟨fun t : Empty × Unit => t.1.elim,fun x => x.1.elim⟩ : Empty × Unit ↪ I)
    (fun x => x.elim)

theorem Hermite.run_same {I : Type} {a b : Fintype I} {M : Mat I} {x : Vec I} :
    @run I a M x = @run I b M x := by rw [Subsingleton.elim a b]

namespace Multiplex.Gather
open Clock
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

def liveNode (n : ℕ) : ∀ q, Node (Edge G (D := D) m n q)
  | 0 => identityNode _
  | q+1 => Layer.node (exitAt G (D := D) m n q) fun _ => (pieceSplit G m hk v).node

abbrev CovData (n : ℕ) :=
  Selected (pin G D m) n → Selected (pin G D m) n → Node.Pol (Act G m D n)

def preparedNodes (Z : ℕ → CovData G (D := D) m n) (d : ℕ → ℕ) :
    Recipe.Blank (pin G D m) (G.mux P) g n := fun q =>
  { U := rightMat G P g m hk v n q
    L := leftMat G P g m hk v n q
    order := liveOrder G P g m hk v n q
    N := liveNode G (D := D) m hk v n q
    Z := fun i k => Z q i.val.1 k.val.1
    row := fun i k => Z q i k.val.1
    deg := d q
    h := Device.primary (loader G P g m hk v n q)
    v := Device.secondary (loader G P g m hk v n q) }

theorem direct_input {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : E →+* F)
    (τ : F →+* ℂ) {l : ℝ} (x : ((G.mux P).grid g n).Assign l) (q : ℕ) :
    let a : Vec (Edge G (D := D) m n q) := Device.raw (G.mux P) g e τ x
    run (rightMat G P g m hk v n q) (loader G P g m hk v n q a) = a := by
  intro a
  exact run_same.trans (direct G P g m hk v a (Device.base_zero (G.mux P) g e τ x))

omit [Fintype X] in
theorem local_energy (x : Vec (Edge G (D := D) m n (q+1))) :
    (liveNode G (D := D) m hk v n (q+1)).localCost (loader G P g m hk v n (q+1) x) =
      ∑ s : part G D n q, (pieceSplit G m hk v).node.localCost (place G P g m hk v x s) := by
  rw [liveNode]
  have h : loader G P g m hk v n (q+1) x =
      Layer.scatter (exitAt G (D := D) m n q) (place G P g m hk v x) :=
    load_all G P g m hk v x
  rw [h,Layer.local_sum]

end Multiplex.Gather
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Gather.preparedNodes
#print axioms Erdos137.Relative.Multiplex.Gather.direct_input
#print axioms Erdos137.Relative.Multiplex.Gather.local_energy
