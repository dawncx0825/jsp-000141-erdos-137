import GeomSweepSeries

/- At the center of the phase disk, only the active rows are
   rotated to zero. Restriction makes the phase correction vanish
   even though completed rows need not vanish. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField
open scoped Classical BigOperators

namespace Hermite
variable {I J : Type} [Fintype I] [Fintype J] (N : Node I) (e : I ↪ J)

def State.part (p : State J) : State I where
  W := p.W ∘ e
  Z := restrictMat e p.Z
  hz := strict_restrict e p.hz
  hs _ _ := p.hs _ _

theorem Node.part_amplitude (p : State J) (h : Vec I) :
    (N.extend e).amplitude p (injectVec e h) = N.amplitude (p.part e) h := by
  rw [N.extend_amplitude]
  rfl

theorem Node.partial_zero (p : State J) (h : Vec I) (d : Vec J)
    (hd : ∀ i, ‖d i‖ ≤ 1) (he : ∀ i, d (e i) = 0) :
    (N.extend e).amplitude (p.spin d hd) (injectVec e h) =
      (N.extend e).amplitude (.start 0) (injectVec e h) := by
  have hz : (p.spin d hd).part e = (State.start (0 : Vec J)).part e := by
    have hw : phase d p.W ∘ e = (0 : Vec J) ∘ e := by ext; simp [phase,he]
    have hc : restrictMat e (rotate d p.Z) = restrictMat e 0 := by
      ext; simp [restrictMat,rotate,he]
    simp [State.part,State.spin,State.start,hw,hc]
  rw [N.part_amplitude,N.part_amplitude,hz]

end Hermite

namespace Multiplex.Gather
open Clock
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ)

theorem zero_phase (x : ((G.mux P).grid g n).Assign b) (l : List ℕ) :
    Chain.remainder (startVector G P g m τ b) x
      (l.map (sheet G P g m hk v τ b (zero_disk G P g m hk v n))) = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons,Chain.remainder,ih,zero_add,Step.correction,sub_eq_zero]
    apply (liveNode G (D := D) m hk v n q).partial_zero (liveRow (pin G D m) n q)
    intro i
    simp [sheet,zero_disk,spread_at,blade]

def scalar (a : disk G P g m hk v n) :=
  (-1/2 : ℂ) * Chain.compensation (startVector G P g m τ b) (tour G P g m hk v τ b a)

theorem scalar_zero (n : ℕ) :
    scalar G P g m hk v τ b (zero_disk G P g m hk v n) = 0 := by
  simp [scalar,Chain.compensation,tour,zero_phase]

theorem scalar_limit (n : ℕ) :
    PolyLimit (coordinates G P g m hk v (n := n)) (scalar G P g m hk v τ b) := by
  let H := closed_panel G P g m hk v n
  let F (x : ((G.mux P).grid g n).Assign b) (a : disk G P g m hk v n) :=
    Chain.remainder (startVector G P g m τ b) x (tour G P g m hk v τ b a)
  have h := H.sum (f := F) (fun x => (closed_chain G P g m hk v τ b x _).2)
  change PolyLimit (coordinates G P g m hk v (n := n)) (fun a => scalar G P g m hk v τ b a)
  simp only [scalar,Chain.compensation,expect_eq_sum_div_card,div_eq_mul_inv]
  exact H.mul (H.const _) (H.mul h (H.const _))

end Multiplex.Gather
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Gather.scalar_zero
#print axioms Erdos137.Relative.Multiplex.Gather.scalar_limit
