import GeomPaintTorus
import GeomLiveOrder

/- The two diagonal factors are the actual radii of the marked
   columns. At the last slot the lower factor includes the terminal
   noise scale. At the prelude the upper factor is one. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open scoped Classical

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

def amplitude (κ : ℝ) (s : WindowProtocol (D ⊕ G.Col) n) :=
  let B := G.group m.1
  (B.Y+1) / √(B.gain κ ((G.mux P).factor g s))

omit [Fintype X] in
theorem mass_positive : 0 < (G.group m.1).ω := by
  rw [← (G.group m.1).mass m.2]
  exact ((G.group m.1).I m.2).mass_pos

omit [Fintype X] [DecidableEq D] in
include hk in
theorem amp_pos (s : WindowProtocol (D ⊕ G.Col) n) : 0 < amplitude G P g m κ s := by
  exact div_pos (by linarith [(G.group m.1).nonneg])
    (sqrt_pos.mpr ((G.group m.1).gain_pos hk (mass_positive G m) _))

abbrev Edge (n q : ℕ) := Live (pin G D m) n q

def leftScale (p : Edge G (D := D) m n q) :=
  Clock.low (G.mux P) g ((Calibrated.ledger G P hk g n).low v) p.val.1.val p.val.2

def rightScale (p : Edge G (D := D) m n q) :=
  Clock.high ((Calibrated.ledger G P hk g n).high v) 0 p.val.1.val p.val.2

def leftMat (n q : ℕ) : Mat (Edge G (D := D) m n q) :=
  fun i j => if i = j then exp (leftScale G P g m hk v i) else
    Clock.input (G.group m.1).J (pin G D m) v.embedding hk
      ((G.group m.1).spacing_pos hk) (amplitude G P g m κ) q i j

def rightMat (n q : ℕ) : Mat (Edge G (D := D) m n q) :=
  fun i j => if i = j then exp (rightScale G P g m hk v i) else
    Clock.output (G.group m.1).J (pin G D m) v.embedding hk
      ((G.group m.1).spacing_pos hk) (amplitude G P g m κ) q i j

theorem liveOrder (n q : ℕ) : Layer.Order (ν (pin G D m) (G.mux P) g)
    (rightMat G P g m hk v n q) (leftMat G P g m hk v n q) := by
  have h := Clock.order (G.mux P) g (G.group m.1).J (pin G D m) v.embedding hk
    ((G.group m.1).spacing_pos hk) (amplitude G P g m κ (n := n)) (fun _ => rfl)
    (amp_pos G P g m hk) q
  refine ⟨?_,?_,?_,?_⟩
  · intro k r hp he
    rw [rightMat,ite_eq_right he] at hp
    exact h.up k r hp he
  · intro r i hp he
    rw [leftMat,ite_eq_right he.symm] at hp
    exact h.down r i hp he
  · intro k; simp [rightMat]
  intro i; simp [leftMat]

def turn (n q : ℕ) :=
  (liveOrder G P g m hk v n q).tri (blank (pin G D m) (G.mux P) g n q)

theorem spin_unit (z : Act G m D n → ℂ) (hz : ∀ a, ‖z a‖ = panel G P g m hk v n a)
    (i : Edge G (D := D) m n q) :
    ‖(turn G P g m hk v n q).factor i * z i.val‖ = 1 := by
  rw [norm_mul,hz]
  unfold turn Layer.Order.tri
  simp only [rightMat,leftMat,ite_true,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),← exp_add]
  rw [add_comm]
  exact inv_mul_cancel₀ (exp_pos _).ne'


theorem left_diag (s : ↥(Clock.slice (D ⊕ G.Col) n q)) (i : Fin (G.group m.1).J.N) :
    exp (leftScale G P g m hk v (Clock.first (pin G D m) n q (s,i))) =
      ((G.group m.1).J.split v.embedding hk ((G.group m.1).spacing_pos hk)).L i i /
        amplitude G P g m κ s.val := by
  change exp (Clock.low (G.mux P) g ((Calibrated.ledger G P hk g n).low v)
    (Clock.path (pin G D m i) s.val) (s.val (pin G D m i)).castSucc) = _
  rw [Clock.low,Fin.lastCases_castSucc,Clock.page_path]
  let a := (G.mux P).factor g s.val
  let B := G.group m.1
  change exp (log (√(B.gain κ a)*B.lower hk v.embedding i)) = _
  rw [exp_log (mul_pos (sqrt_pos.mpr (B.gain_pos hk (mass_positive G m) a))
    (B.lower_pos hk v.embedding i)),B.J.L_eq v.embedding hk (B.spacing_pos hk) i]
  change √(B.gain κ a) * (B.J.ldiag v.embedding hk (B.spacing κ) i / (B.Y+1)) =
    _ / ((B.Y+1)/√(B.gain κ a))
  rw [div_div_eq_mul_div]
  ring

theorem right_diag (s : ↥(Clock.slice (D ⊕ G.Col) n q)) (i : Fin (G.group m.1).J.N) :
    exp (rightScale G P g m hk v (second (pin G D m) n q (s,i))) =
      amplitude G P g m κ s.val *
        ((G.group m.1).J.split v.embedding hk ((G.group m.1).spacing_pos hk)).U i i := by
  change exp (Clock.high ((Calibrated.ledger G P hk g n).high v) 0
    (Clock.path (pin G D m i) s.val) (s.val (pin G D m i)).succ) = _
  rw [Clock.high,Fin.cases_succ,Clock.page_path]
  let a := (G.mux P).factor g s.val
  let B := G.group m.1
  change exp (log (B.upper hk v.embedding i / √(B.gain κ a))) = _
  rw [exp_log (div_pos (B.upper_pos hk v.embedding i)
    (sqrt_pos.mpr (B.gain_pos hk (mass_positive G m) a))),
    B.J.U_eq v.embedding hk (B.spacing_pos hk) i]
  change (B.Y+1) * B.J.udiag v.embedding hk (B.spacing κ) i / √(B.gain κ a) =
    ((B.Y+1)/√(B.gain κ a)) * _
  ring

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.liveOrder
#print axioms Erdos137.Relative.Multiplex.Gather.spin_unit
#print axioms Erdos137.Relative.Multiplex.Gather.left_diag
#print axioms Erdos137.Relative.Multiplex.Gather.right_diag
