import GeomSweepSource

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (a : disk G P g m hk v n)
variable (R : Tape (pin G D m) n)

abbrev FrameZ (n : ℕ) := ℕ → Mat (Selected (pin G D m) n)

def feedIn (q : ℕ) (x : Vec (Edge G (D := D) m n q)) :=
  Hermite.phase (blade G P g m hk v a.val q) (run (leftMat G P g m hk v n q) x)

def incomingZ (Z : FrameZ G (D := D) m n) (q : ℕ) :=
  rotate (blade G P g m hk v a.val q) (restrictMat (liveRow (pin G D m) n q) (Z q))

def activeOut (Z : FrameZ G (D := D) m n) (d q : ℕ) :=
  run (rightMat G P g m hk v n q)
    ((liveNode G (D := D) m hk v n q).transferAt (incomingZ G P g m hk v a Z q)
      (feedIn G P g m hk v a q (R.next q)) (loader G P g m hk v n q (R.src q)) d)

def idleOut (Z : FrameZ G (D := D) m n) (d q : ℕ) (p : Selected (pin G D m) n) :=
  ∑ k, Z q p (liveRow (pin G D m) n q k) * blade G P g m hk v a.val q k *
    (liveNode G (D := D) m hk v n q).reply (incomingZ G P g m hk v a Z q)
      (feedIn G P g m hk v a q (R.next q)) (loader G P g m hk v n q (R.src q)) d k

structure Fits (Z : FrameZ G (D := D) m n) (d : ℕ) (ε : ℝ) : Prop where
  active : ∀ q (i : Edge G (D := D) m n q),
    ‖R.slot i.val.1 i.val.2.val - activeOut G P g m hk v a R Z d q i‖ ≤ ε * R.total q
  idle : ∀ q (p : Selected (pin G D m) n), q < beginAt (pin G D m) p →
    ‖R.extra q p - idleOut G P g m hk v a R Z d q p‖ ≤ ε * R.total q

variable (Z : ℕ → CovData G (D := D) m n) (d : ℕ)

def projectZ : FrameZ G (D := D) m n := fun q => Node.evalMat a.val (Z q)

def cfg := preparedNodes G P g m hk v Z (fun _ => d)

open MvPolynomial
theorem step_spin (q : ℕ) :
    Node.evalVec a.val (cfg G P g m hk v Z d q).t.d = blade G P g m hk v a.val q := by
  funext i
  simp only [Node.evalVec,Node.Tri.d,map_mul,eval_C,eval_X]
  rfl

theorem step_act (q : ℕ) (i : Edge G (D := D) m n q) :
    let f := cfg G P g m hk v Z d q
    R.src q i + (∑ j, eval a.val (f.side i j) * R.digits q j) +
        ∑ k, eval a.val (f.N.transmitted f.U f.L f.Z f.t.d f.deg i k) * R.next q k =
      activeOut G P g m hk v a R (projectZ G P g m hk v a Z) d q i := by
  let f := cfg G P g m hk v Z d q
  have he : run f.U (loader G P g m hk v n q (R.src q)) = R.src q :=
    run_same.trans (direct G P g m hk v _ (R.zero q))
  have hh := f.N.eval_active a.val f.U f.L f.Z f.t.d f.deg
    (Device.primary (loader G P g m hk v n q)) (Device.secondary (loader G P g m hk v n q))
    (R.next q) (loader G P g m hk v n q (R.src q)) (R.digits q) (R.primary _) (R.secondary _) i
  have h : Node.evalVec a.val f.t.d = blade G P g m hk v a.val q := step_spin G P g m hk v a Z d q
  rw [he,h] at hh
  exact hh

theorem step_idle (q : ℕ) (p : Selected (pin G D m) n) :
    let f := cfg G P g m hk v Z d q
    (∑ j, eval a.val (f.add p j) * R.digits q j) +
        ∑ k, eval a.val (f.send p k) * R.next q k =
      idleOut G P g m hk v a R (projectZ G P g m hk v a Z) d q p := by
  let f := cfg G P g m hk v Z d q
  have hh := f.N.eval_idle a.val f.L f.Z f.t.d f.deg
    (Device.primary (loader G P g m hk v n q)) (Device.secondary (loader G P g m hk v n q))
    (R.next q) (loader G P g m hk v n q (R.src q)) (R.digits q) (R.primary _) (R.secondary _) (f.row p)
  have h : Node.evalVec a.val f.t.d = blade G P g m hk v a.val q := step_spin G P g m hk v a Z d q
  rw [h] at hh
  exact hh

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.step_act
#print axioms Erdos137.Relative.Multiplex.Gather.step_idle
