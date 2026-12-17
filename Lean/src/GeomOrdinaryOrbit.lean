import GeomMounted
import GeomColumnVariance

/- The radius of each ordinary monomial is calculated at an arbitrary
   point of the same polytorus as the marked rows, including the
   reserve variable. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (s : Strand G D n) [Finite X] {κ M : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E)

def rad (n : ℕ) := (Calibrated.ledger G P hk g n).radii (G.mux P) g C v

def low (j : Fin (n+2)) :=
  Clock.low (G.mux P) g ((Calibrated.ledger G P hk g n).low v) (path G s) j

theorem tel (j : Fin (n+2)) :
    ∑ k ∈ Iic j, rad G P g hk C v n (path G s) k =
      C + low G P g s hk v j := by
  let l := low G P g s hk v
  have he : rad G P g hk C v n (path G s) = increment (fun i => C + l i) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change l 0 + Clock.high ((Calibrated.ledger G P hk g n).high v) C (path G s) 0 = _
      rw [Clock.high,Fin.cases_zero,increment,Fin.cases_zero,add_comm]
    | succ i =>
      let a := (G.mux P).factor g (Clock.page (path G s) i)
      have hl : l i.castSucc = Ordinary.low P a v s.1 := by
        unfold l low Clock.low
        rw [Fin.lastCases_castSucc]
        rfl
      have hu : Clock.high ((Calibrated.ledger G P hk g n).high v) C
          (path G s) i.succ = -Ordinary.low P a v s.1 := by
        rw [Clock.high,Fin.cases_succ]; rfl
      change l i.succ + Clock.high ((Calibrated.ledger G P hk g n).high v) C (path G s) i.succ = _
      rw [hu,increment,Fin.cases_succ,hl]
      ring
  rw [he,sum_increment]

variable {b : ℕ} (z : (routing G P g n).Vars b → ℂ)

def letter (t : ((G.mux P).grid g n).Term (path G s)) :=
  let R := routing G P g n
  (exp (-C) : ℂ) * (∏ j ∈ R.path (path G s) (R.slot (path G s) t),
    z (R.coord b (path G s) j)) * v.embedding (P.win s.1).d

def OnTorus (κ M : ℝ) (ρ : Routing.Radii ((G.mux P).grid g n)) :=
  ∀ i, ‖z i‖ = exp ((routing G P g n).torus (adjust G P g C ρ) κ M C b i)

theorem letter_norm (hz : OnTorus G P g C z κ M (rad G P g hk C v n))
    (t : ((G.mux P).grid g n).Term (path G s)) :
    ‖letter G P g s C v z t‖ =
      exp (low G P g s hk v t.1 + if t.2.isSome then 0 else (P.win s.1).tau) *
      v ((P.win s.1).d : E) := by
  unfold OnTorus at hz
  unfold letter
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    InfinitePlace.norm_embedding_eq,norm_prod,hz,← Real.exp_sum,← exp_add]
  let R := routing G P g n
  change exp (-C + ∑ j ∈ R.path (path G s) (R.slot (path G s) t),
    adjust G P g C (rad G P g hk C v n) (path G s) j) * _ = _
  unfold R
  rw [adjust_path,tel,← add_assoc,neg_add_cancel_left]
  rfl

theorem terminal (hz : OnTorus G P g C z κ M (rad G P g hk C v n))
    (a : ((G.mux P).grid g n).Piece (path G s)) :
    ‖letter G P g s C v z (Fin.last _,some a)‖^2 =
      Clock.tip (G.mux P) g n (path G s) * Clock.q P s.1 * (v ((P.win s.1).d : E))^2 := by
  have hp : 0 < Clock.p (G.mux P) g (path G s) (Fin.last (n+1)) :=
    div_pos (P.win s.1).cut.I.mass_pos (bandAt _ _).pos
  rw [letter_norm G P g s hk C v z hz]
  simp only [low,Clock.low,Fin.lastCases_last,Option.isSome_some,ite_true,add_zero,
    mul_pow,← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (two_ne_zero' ℝ),exp_log hp]
  rw [Clock.p_last]
  rfl

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.tel
#print axioms Erdos137.Relative.Multiplex.Gather.letter_norm
#print axioms Erdos137.Relative.Multiplex.Gather.terminal
