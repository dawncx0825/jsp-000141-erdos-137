import GeomSweepScalar

/- State of a partial sweep, just before applying the next rotation.
   The covariance is independent of the signals and all seed choices.
   It is strictly contractive throughout the closed polydisk. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField
open scoped Classical BigOperators

theorem Hermite.Node.same_cov {I : Type} [Fintype I] (N : Node I) {p r : State I}
    (h : p.Z = r.Z) (d : Vec I) (hd : ∀ i, ‖d i‖ ≤ 1) (x y : Vec I) :
    (N.update (p.spin d hd) x).Z = (N.update (r.spin d hd) y).Z := by
  rcases p with ⟨wp,z,hz,hs⟩
  rcases r with ⟨wr,u,hu,ht⟩
  change z = u at h
  subst u
  rfl

namespace Multiplex.Gather
open Clock
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (x : ((G.mux P).grid g n).Assign b)
  (a : disk G P g m hk v n)

def remaining (G : Joint.Plan E A) (D : Type) [Fintype D] (n q : ℕ) :=
  List.range' q (last (D ⊕ G.Col) n + 2 - q)

def state (q : ℕ) :=
  Chain.result (startVector G P g m τ b) x
    ((remaining G D n q).map (sheet G P g m hk v τ b a))

theorem state_zero :
    state G P g m hk v τ b x a 0 = Chain.result (startVector G P g m τ b) x
      (tour G P g m hk v τ b a) := by
  simp only [state,tour,remaining,Nat.sub_zero,List.range_eq_range']

theorem state_step {q : ℕ} (hq : q < last (D ⊕ G.Col) n + 2) :
    state G P g m hk v τ b x a q = (sheet G P g m hk v τ b a q).value
      (state G P g m hk v τ b x a (q+1)) x := by
  have he : last (D ⊕ G.Col) n + 2 - q = last (D ⊕ G.Col) n + 2 - (q+1) + 1 := by omega
  unfold state remaining
  rw [he,List.range'_succ,List.map_cons,Chain.result]

theorem state_end {q : ℕ} (hq : last (D ⊕ G.Col) n + 2 ≤ q) :
    state G P g m hk v τ b x a q = State.start (startVector G P g m τ b x) := by
  simp [state,remaining,Nat.sub_eq_zero_of_le hq,Chain.result]

theorem state_same (σ : AlgebraicClosure E →+* ℂ) (c : ℕ)
    (y : ((G.mux P).grid g n).Assign c) (q : ℕ) :
    (state G P g m hk v τ b x a q).Z = (state G P g m hk v σ c y a q).Z := by
  unfold state
  generalize remaining G D n q = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,Chain.result,Chain.result]
    exact ((sheet G P g m hk v τ b a j).N).same_cov ih _ _ _ _

variable [Nonempty X]
def reference (n : ℕ) : ((G.mux P).grid g n).Assign (0 : ℕ) := Classical.ofNonempty

def fixed (q : ℕ) :=
  state G P g m hk v (extend_embedding v).choose 0 (reference G P g n) a q

theorem fixed_eq (q : ℕ) :
    (state G P g m hk v τ b x a q).Z = (fixed G P g m hk v a q).Z :=
  state_same G P g m hk v τ b x a _ _ _ q

theorem fixed_series (q : ℕ) (i j : Selected (pin G D m) n) :
    PolyLimit (coordinates G P g m hk v (n := n)) (fun a => (fixed G P g m hk v a q).Z i j) :=
  (closed_chain G P g m hk v (extend_embedding v).choose 0 (reference G P g n)
    (remaining G D n q)).1.Z i j

end Multiplex.Gather
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Gather.fixed_eq
#print axioms Erdos137.Relative.Multiplex.Gather.fixed_series
