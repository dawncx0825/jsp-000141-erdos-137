import GeomSweepFit

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (a : disk G P g m hk v n)
open Filter Topology

def fixedZ : FrameZ G (D := D) m n := fun q => (fixed G P g m hk v a (q+1)).Z

theorem incoming_strict (q : ℕ) :
    Strict (incomingZ G P g m hk v a (fixedZ G P g m hk v a) q) :=
  rotate_strict _ (blade_le G P g m hk v a q) (strict_restrict _
    (fixed G P g m hk v a (q+1)).hz)

variable (q : ℕ) (u x : Vec (Edge G (D := D) m n q))

def idealSol :=
  let h := loader G P g m hk v n q u
  (liveNode G (D := D) m hk v n q).solveJ (incoming_strict G P g m hk v a q)
    (feedIn G P g m hk v a q x + h +
      run (incomingZ G P g m hk v a (fixedZ G P g m hk v a) q) (bar h))

def idealMove := run (rightMat G P g m hk v n q) (idealSol G P g m hk v a q u x)

def idealAdd (p : Selected (pin G D m) n) :=
  ∑ k, fixedZ G P g m hk v a q p (liveRow (pin G D m) n q k) *
      blade G P g m hk v a.val q k *
      (bar (loader G P g m hk v n q u) -
       run (liveNode G (D := D) m hk v n q).C (idealSol G P g m hk v a q u x)) k

variable (u' x' : Vec (Edge G (D := D) m n q))

theorem idealSol_sub :
    idealSol G P g m hk v a q (u-u') (x-x') =
    idealSol G P g m hk v a q u x - idealSol G P g m hk v a q u' x' := by
  have hs : feedIn G P g m hk v a q (x-x') =
      feedIn G P g m hk v a q x - feedIn G P g m hk v a q x' := by
    funext i
    simp only [feedIn,Hermite.phase,map_sub,Pi.sub_apply,mul_sub]
  simp only [idealSol,hs,map_sub,bar_sub,map_add]
  abel

theorem idealMove_sub :
    idealMove G P g m hk v a q (u-u') (x-x') =
    idealMove G P g m hk v a q u x - idealMove G P g m hk v a q u' x' := by
  rw [idealMove,idealSol_sub,map_sub]
  rfl

theorem idealAdd_sub (p : Selected (pin G D m) n) :
    idealAdd G P g m hk v a q (u-u') (x-x') p =
    idealAdd G P g m hk v a q u x p - idealAdd G P g m hk v a q u' x' p := by
  simp only [idealAdd,idealSol_sub,map_sub,bar_sub,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (y : ((G.mux P).grid g n).Assign b)

def idealTape : Tape (pin G D m) n where
  src _ := obs G P g m v τ y
  zero _ i hi := by
    rw [obs,Pi.sub_apply,Device.base_zero _ _ _ _ _ i hi,origin,ite_eq_left hi,map_zero,sub_zero]
  slot := slotVal G P g m hk v τ b y a
  extra q i := debit G P g m hk v τ b y a i q

theorem ideal_solution :
    sol G P g m hk v τ b y a q =
    idealSol G P g m hk v a q (obs G P g m v τ y) (carrier G P g m hk v τ b y a q) := by
  unfold sol Node.localSolution Node.localInput idealSol
  simp only [spun_feed,spun_matrix]
  rfl

theorem ideal_step (i : Edge G (D := D) m n q) :
    let R := idealTape G P g m hk v a τ b y
    R.slot i.val.1 i.val.2.val = idealMove G P g m hk v a q (R.src q) (R.next q) i := by
  dsimp only
  rw [show (idealTape G P g m hk v a τ b y).slot i.val.1 i.val.2.val =
    run (rightMat G P g m hk v n q) (sol G P g m hk v τ b y a q) i from slot_view _ _ _ _ _ _ _ _ _ _ i,
    ideal_solution]
  rfl

theorem ideal_extra (p : Selected (pin G D m) n) :
    let R := idealTape G P g m hk v a τ b y
    R.extra q p = idealAdd G P g m hk v a q (R.src q) (R.next q) p := by
  dsimp only [idealTape,debit]
  rw [ideal_solution]
  rfl


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.idealMove_sub
#print axioms Erdos137.Relative.Multiplex.Gather.idealAdd_sub
#print axioms Erdos137.Relative.Multiplex.Gather.ideal_step
#print axioms Erdos137.Relative.Multiplex.Gather.ideal_extra
