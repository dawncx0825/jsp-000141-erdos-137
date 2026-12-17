import GeomSweepState
import UpExtendIdle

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
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (x : ((G.mux P).grid g n).Assign b)
  (a : disk G P g m hk v n)

def spun (q : ℕ) := (sheet G P g m hk v τ b a q).incoming (state G P g m hk v τ b x a (q+1))

def sol (q : ℕ) := (liveNode G (D := D) m hk v n q).localSolution (liveRow (pin G D m) n q)
  (spun G P g m hk v τ b x a q) (loader G P g m hk v n q (obs G P g m v τ x))

variable {q : ℕ}
theorem state_live (hq : q < last (D ⊕ G.Col) n + 2) (i : Edge G (D := D) m n q) :
    (state G P g m hk v τ b x a q).W i.val.1 =
      run (liveNode G (D := D) m hk v n q).T (sol G P g m hk v τ b x a q) i := by
  rw [state_step G P g m hk v τ b x a hq]
  exact (liveNode G (D := D) m hk v n q).extend_active (liveRow (pin G D m) n q)
    (spun G P g m hk v τ b x a q) (loader G P g m hk v n q (obs G P g m v τ x)) i

theorem state_idle (hq : q < last (D ⊕ G.Col) n + 2) (i : Selected (pin G D m) n)
    (hi : i ∉ Set.range (liveRow (pin G D m) n q)) :
    (state G P g m hk v τ b x a q).W i = (state G P g m hk v τ b x a (q+1)).W i +
      ∑ k, (spun G P g m hk v τ b x a q).Z i (liveRow (pin G D m) n q k) *
        (bar (loader G P g m hk v n q (obs G P g m v τ x)) -
          run (liveNode G (D := D) m hk v n q).C (sol G P g m hk v τ b x a q)) k := by
  rw [state_step G P g m hk v τ b x a hq]
  refine ((liveNode G (D := D) m hk v n q).extend_inactive (liveRow (pin G D m) n q)
    (spun G P g m hk v τ b x a q) (loader G P g m hk v n q (obs G P g m v τ x)) hi).trans ?_
  refine congrArg (· + _) ?_
  change spread (pin G D m) (blade G P g m hk v a.val q) i * _ = _
  rw [spread_off _ _ _ hi,one_mul]

theorem state_tail {q : ℕ} (i : Selected (pin G D m) n)
    (hi : beginAt (pin G D m) i + (n+2) ≤ q) :
    (state G P g m hk v τ b x a q).W i = startVector G P g m τ b x i ∧
    ∀ j, (state G P g m hk v τ b x a q).Z i j = 0 := by
  by_cases hq : q < last (D ⊕ G.Col) n + 2
  · have off : i ∉ Set.range (liveRow (pin G D m) n q) :=
      fun h => (not_lt_of_ge hi) ((liveRow_iff _ _).mp h).2
    obtain ⟨hw,hz⟩ := state_tail i (q := q+1) (by omega)
    have he (j) : (spun G P g m hk v τ b x a q).Z i j = 0 := by
      simp only [spun,Step.incoming,State.spin,rotate,hz,mul_zero,zero_mul]
    constructor
    · rw [state_idle G P g m hk v τ b x a hq i off,hw]
      simp only [he,zero_mul,sum_const_zero,add_zero]
    intro j
    rw [state_step G P g m hk v τ b x a hq]
    exact (liveNode G (D := D) m hk v n q).squeeze_idle (liveRow (pin G D m) n q)
      (spun G P g m hk v τ b x a q) off he j
  rw [state_end G P g m hk v τ b x a (not_lt.mp hq)]
  exact ⟨rfl,fun _ => rfl⟩
termination_by last (D ⊕ G.Col) n + 2 - q


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.state_live
#print axioms Erdos137.Relative.Multiplex.Gather.state_idle
#print axioms Erdos137.Relative.Multiplex.Gather.state_tail
