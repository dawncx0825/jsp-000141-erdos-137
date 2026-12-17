import GeomOrdinaryOrbit

/- The cost of one ordinary path on the actual grid. Noise at its
   terminal is charged at a fixed rate independent of grid length,
   dilation, torus, and seed alphabet. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (s : Strand G D n) {κ M : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E)
  {b : ℕ} (z : (routing G P g n).Vars b → ℂ)

def sheetIndex : Fin (n+1) ↪ WindowProtocol (D ⊕ G.Col) n where
  toFun := Clock.page (path G s)
  inj' i j e := by
    simpa only [Clock.page_coord] using congrArg (fun q => q (path G s).1) e

def seedIndex : Fin (n+2) × P.Piece s.1 ↪ ((G.mux P).grid g n).Noise where
  toFun a := ⟨path G s,a⟩
  inj' := by intro i j h; exact eq_of_heq (Sigma.mk.inj h).2

def extra (i : D) :=
  Clock.q P i * Fintype.card (P.Piece i) * (∑ v : InfinitePlace E, (v ((P.win i).d : E))^2)/2

def tail : D ⊕ G.Col → ℝ := Sum.elim (extra P) (fun _ => 0)

theorem end_bound [Finite X] (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) :
    (∑ a : P.Piece s.1, ‖letter G P g s C v z (Fin.last _,some a)‖^2)/2 ≤
      Clock.tip (G.mux P) g n (path G s) * extra P s.1 := by
  have ht' (a : P.Piece s.1) : ‖letter G P g s C v z (Fin.last _,some a)‖^2 =
      Clock.tip (G.mux P) g n (path G s) * Clock.q P s.1 * (v ((P.win s.1).d : E))^2 :=
    terminal G P g s hk C v z hz a
  simp_rw [ht']
  rw [sum_const,card_univ,nsmul_eq_mul,extra]
  have ht : 0 < Clock.tip (G.mux P) g n (path G s) := ((G.mux P).factor g (Clock.page (path G s) (Fin.last n))).property
  have hq : 0 < Clock.q P s.1 := div_pos (P.win s.1).cut.I.mass_pos (P.base s.1).hi_pos
  have he := single_le_sum (f := fun w : InfinitePlace E => (w ((P.win s.1).d : E))^2)
    (fun _ _ => sq_nonneg _) (mem_univ v)
  exact le_trans (le_of_eq (by ring : _ =
    Clock.tip (G.mux P) g n (path G s) *
      (Clock.q P s.1 * Fintype.card (P.Piece s.1) * (v ((P.win s.1).d : E))^2/2)))
    (by gcongr)

variable [Fintype X] [Nonempty X] (σ : AlgebraicClosure E →+* ℂ)
local instance seedFinite (b : ℝ) : Fintype (Seed b) := Fintype.ofFinite _

def centered :=
  Ordinary.column (sheetIndex G s) (seedIndex G P g s)
    (fun x => v.embedding (((P.win s.1).x x : E)/(P.win s.1).d))
    (fun x : Seed b => σ (Seed.value (AlgebraicClosure E) x))
    (fun i => letter G P g s C v z (i.castSucc,none))
    (fun i => letter G P g s C v z (i.1,some i.2))

local instance signalFinite (n : ℕ) : Fintype (WindowProtocol (D ⊕ G.Col) n → X) := Fintype.ofFinite _
local instance noiseFinite (n : ℕ) : Fintype (((G.mux P).grid g n).Noise → Seed b) := Fintype.ofFinite _
set_option maxHeartbeats 650000 in
theorem column_bound (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) :
    (𝔼 x, ‖centered G P g s C v z σ x‖^2)/2 ≤
      (∑ j, Ordinary.charge P ((G.mux P).factor g (Clock.page (path G s) j)) v s.1) +
      Clock.tip (G.mux P) g n (path G s) * extra P s.1 := by
  refine le_trans (le_of_eq ?_) (le_trans (Ordinary.column_bound P s.1 v
    (fun j => (G.mux P).factor g (Clock.page (path G s) j))
    (sheetIndex G s) (seedIndex G P g s) (fun x : Seed b => σ (Seed.value (AlgebraicClosure E) x))
    (Seed.norm_embedding_value _ σ)
    (fun i => letter G P g s C v z (i.castSucc,none))
    (fun i => letter G P g s C v z (i.1,some i.2)) ?_ ?_ ?_)
    (add_le_add le_rfl (end_bound G P g s hk C v z hz)))
  · refine congrArg (fun a : ℝ => a / 2) ?_
    refine expect_congr ?_ (fun _ _ => rfl)
    ext
    simp
  · intro j
    rw [letter_norm G P g s hk C v z hz]
    simp only [low,Clock.low,Fin.lastCases_castSucc,Option.isSome_none,Bool.false_eq_true,ite_false]
    rfl
  · intro j a
    rw [letter_norm G P g s hk C v z hz]
    change exp (low G P g s hk v j.castSucc + 0) * _ = _
    simp only [low,Clock.low,Fin.lastCases_castSucc,add_zero]
    rfl
  · unfold Mux.Piece
    rw [Fintype.card_coe]
    unfold Ordinary.noise
    split
    · simp [(P.win s.1).cut.parts_self ‹_›]
    · exact_mod_cast (P.win s.1).cut.card_parts_le_three

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.column_bound
