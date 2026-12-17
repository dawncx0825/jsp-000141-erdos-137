import GeomInk
import GeomNodeLetters

/- Produce all algebraic coefficients from the complex data of the
   Hermite nodes. The error estimates hold on the entire closed
   polydisk, along with the exact reset at deformation one. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField
open scoped Classical

variable {K X D I : Type} [Field K] [NumberField K]
    [Fintype D] [DecidableEq D] {A : Env X} {n : ℕ}
    {c : I ↪ D} {P : Mux K A Unit D 1} {g : Factor}
    {w r : Axes c n → ℝ} {M ε : ℝ} {σ : K →+* ℂ}

abbrev SheetOrder (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor)
    (w : Axes c n → ℝ) (M : ℝ) :=
  ∀ q : ℕ, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M

structure Recipe (hw : SheetOrder c P g w M) (q : ℕ) where
  U : Mat (Live c n q)
  L : Mat (Live c n q)
  order : Layer.Order (ν c P g) U L
  N : Node (Live c n q)
  Z : Live c n q → Live c n q → Node.Pol (Axes c n)
  row : Selected c n → Live c n q → Node.Pol (Axes c n)
  deg : ℕ
  h : Socket c n q × Bool → Vec (Live c n q)
  v : Socket c n q × Bool → Vec (Live c n q)

namespace Recipe
variable {hw : SheetOrder c P g w M} {q : ℕ} (R : Recipe hw q)

def t := R.order.tri (hw q)
def incoming := Node.incoming R.t.d R.Z
def side (i : Live c n q) (j : Socket c n q × Bool) :=
  R.N.side R.U R.incoming R.deg (R.h j) (R.v j) i
def send (i : Selected c n) (k : Live c n q) :=
  Node.dormant R.t.d (R.row i)
    (R.N.drive R.incoming R.deg (Node.source R.t.d R.L k))
def add (i : Selected c n) (j : Socket c n q × Bool) :=
  Node.dormant R.t.d (R.row i)
    (R.N.letter R.incoming R.deg (R.h j) (R.v j))

structure Painted (R : Recipe hw q) (σ : K →+* ℂ) (r : Axes c n → ℝ) (ε : ℝ) where
  main : ∀ i k, Paint σ r ε (R.t.remainder R.N R.Z R.deg i k)
  side : ∀ i j, Paint σ r ε (R.side i j)
  send : ∀ i k, Paint σ r ε (R.send i k)
  add : ∀ i j, Paint σ r ε (R.add i j)

def build (hd : DenseRange (σ.comp (algebraMap (𝓞 K) K))) (hr : ∀ i, 0 ≤ r i)
    (he : 0 < ε) : Painted R σ r ε where
  main _ _ := Classical.choice (paint hd hr he _)
  side _ _ := Classical.choice (paint hd hr he _)
  send _ _ := Classical.choice (paint hd hr he _)
  add _ _ := Classical.choice (paint hd hr he _)

variable {F : ∀ q, Recipe hw q} (B : ∀ q, Painted (F q) σ r ε) (f : K →+* K)
  (v : FinPlace K)

def device : Device K c n where
  conj := f
  wire q i k := (F q).t.deform i k ((B q).main i k).Q
  side q i j := warp ((B q).side i j).Q

def echo : Echo K c n where
  send q i k := warp ((B q).send i k).Q
  add q i j := warp ((B q).add i j).Q

omit [NumberField K] in
theorem device_safe : (device B f).Safe where
  main q i k := ((B q).main i k).main (F q).t i k
  aux q i j := warp_int ((B q).side i j).integral
  reset _ _ _ := warp_spec _

omit [NumberField K] in
theorem echo_safe : (echo B).Safe where
  main q i k := warp_int ((B q).send i k).integral
  aux q i j := warp_int ((B q).add i j).integral
  reset _ _ _ := warp_spec _
  resetAux _ _ _ := warp_spec _

theorem device_valid : (device B f).Valid P g v w M hw where
  main q _ := by
    refine ⟨fun i k d _ => finite_coeff ((device_safe B f).main q i k) v d,
      (F q).U,(F q).L,(F q).order,(F q).N,(F q).Z,(F q).deg,
      fun i k => ((B q).main i k).Q,fun i k => ((B q).main i k).support,fun _ _ => rfl⟩
  side q _ i j := by
    have h := Node.Tri.side_bound (F q).N (F q).t (F q).Z (F q).deg ((F q).h j) ((F q).v j) i
    exact ⟨fun d _ => finite_coeff ((device_safe B f).aux q i j) v d,
      (h.preserve ((B q).side i j).support).warp (hw q).loss⟩

theorem echo_valid : (echo B).Valid v w M where
  send q i _ k := by
    have h := Node.Tri.sent_bound (F q).N (F q).t (F q).incoming (F q).deg ((F q).row i) k
    exact ⟨fun d _ => finite_coeff ((echo_safe B).main q i k) v d,
      (h.preserve ((B q).send i k).support).warp (hw q).loss⟩
  add q i _ j := by
    obtain ⟨k,_,hk⟩ := exists_min_image univ (F q).t.D ⟨j.1.val.1,mem_univ _⟩
    have h := (F q).t.add_bound ((F q).row i)
      ((F q).N.letter (F q).incoming (F q).deg ((F q).h j) ((F q).v j))
      k (fun a => hk a (mem_univ _))
    exact ⟨fun d _ => finite_coeff ((echo_safe B).aux q i j) v d,k,
      (h.preserve ((B q).add i j).support).warp (hw q).loss⟩

omit [NumberField K] in
theorem wire_close (q : ℕ) (i k : Live c n q) :
    Close σ r ε ((F q).N.transmitted (F q).U (F q).L (F q).Z (F q).t.d (F q).deg i k)
      ((device B f).wire q i k) :=
  ((B q).main i k).wire (F q).t (F q).N (F q).Z (F q).deg i k

end Recipe
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.build
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.device_valid
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.echo_valid
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.wire_close
