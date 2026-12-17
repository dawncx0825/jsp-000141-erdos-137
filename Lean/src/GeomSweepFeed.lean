import GeomSweepCarrier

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
theorem spun_feed (q : ℕ) :
    (spun G P g m hk v τ b x a q).W ∘ liveRow (pin G D m) n q =
      phase (blade G P g m hk v a.val q) (run (leftMat G P g m hk v n q)
        (carrier G P g m hk v τ b x a q)) := by
  rw [← pull_carrier G P g m hk v τ b x a]
  funext i
  simp only [spun,Step.incoming,State.spin,sheet,Hermite.phase,Function.comp_apply,spread_at]

variable [Nonempty X]

theorem spun_matrix (q : ℕ) :
    restrictMat (liveRow (pin G D m) n q) (spun G P g m hk v τ b x a q).Z =
      rotate (blade G P g m hk v a.val q)
        (restrictMat (liveRow (pin G D m) n q) (fixed G P g m hk v a (q+1)).Z) := by
  funext i j
  simp only [spun,Step.incoming,State.spin,sheet,rotate,restrictMat,spread_at,fixed_eq]

def debit (i : Selected (pin G D m) n) (q : ℕ) :=
  ∑ k, (fixed G P g m hk v a (q+1)).Z i (liveRow (pin G D m) n q k) *
      blade G P g m hk v a.val q k *
      (bar (loader G P g m hk v n q (obs G P g m v τ x)) -
       run (liveNode G (D := D) m hk v n q).C (sol G P g m hk v τ b x a q)) k

theorem idle_debit (i : Selected (pin G D m) n) {q : ℕ} (hq : q < beginAt (pin G D m) i) :
    (state G P g m hk v τ b x a q).W i =
      (state G P g m hk v τ b x a (q+1)).W i + debit G P g m hk v τ b x a i q := by
  have ho : i ∉ Set.range (liveRow (pin G D m) n q) :=
    fun h => (not_le_of_gt hq) ((liveRow_iff _ _).mp h).1
  have ht : q < last (D ⊕ G.Col) n + 2 := by have := final_time (pin G D m) i; omega
  rw [state_idle G P g m hk v τ b x a ht i ho,debit]
  refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
  refine congrArg (· * _) ?_
  simp only [spun,Step.incoming,State.spin,sheet,rotate,spread_off _ _ _ ho,spread_at,
    one_mul,fixed_eq]

private theorem telescope (x d : ℕ → ℂ) (r : ℕ) (h : ∀ q < r, x q = x (q+1) + d q) :
    x 0 = x r + ∑ q ∈ range r, d q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih (fun q hq => h q (by omega)),h r (by omega),sum_range_succ]
    abel

theorem state_echo (i : Selected (pin G D m) n) :
    (state G P g m hk v τ b x a 0).W i =
    slotVal G P g m hk v τ b x a i 0 +
      ∑ q ∈ range (beginAt (pin G D m) i), debit G P g m hk v τ b x a i q := by
  rw [slot_start G P g m hk v τ b x a i]
  exact telescope (fun q => (state G P g m hk v τ b x a q).W i) _ _
    (fun _ => idle_debit G P g m hk v τ b x a i)


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.spun_feed
#print axioms Erdos137.Relative.Multiplex.Gather.spun_matrix
#print axioms Erdos137.Relative.Multiplex.Gather.state_echo
