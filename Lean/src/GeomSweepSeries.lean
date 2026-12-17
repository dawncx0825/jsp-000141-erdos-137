import GeomSweepClosed
import UpExtendIdle

/- Holomorphic approximation of each entry of the physical sweep,
   including the phase compensation, on the whole compact polydisk. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField MvPolynomial
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ)

instance diskTopology : TopologicalSpace (disk G P g m hk v n) := by
  unfold disk; infer_instance

instance diskCompact : CompactSpace (disk G P g m hk v n) := by
  have he := isCompact_pi_infinite (s := fun i => Metric.closedBall (0:ℂ) (panel G P g m hk v n i))
    (fun _ => isCompact_closedBall ..)
  simp only [Metric.mem_closedBall,dist_zero_right] at he
  exact isCompact_iff_compactSpace.mp he

def coordinates (a : disk G P g m hk v n) := a.val

theorem closed_panel (n : ℕ) :
    ClosedFamily (PolyLimit (coordinates G P g m hk v (n := n))) := by
  apply poly_closed
  exact continuous_subtype_val

def zero_disk (n : ℕ) : disk G P g m hk v n :=
  ⟨0,fun i => by rw [Pi.zero_apply,norm_zero]; exact (exp_pos _).le⟩

theorem sheet_phase (q : ℕ) (i : Selected (pin G D m) n) :
    PolyLimit (coordinates G P g m hk v)
      (fun a => (sheet G P g m hk v τ b a q).d i) := by
  let e := liveRow (pin G D m) n q
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    have hv := PolyLimit.poly (coordinates G P g m hk v (n := n))
      (MvPolynomial.C ((turn G P g m hk v n q).factor k) * MvPolynomial.X k.val)
    simpa only [sheet,e,spread_at,blade,map_mul,eval_C,eval_X,coordinates] using hv
  simp only [sheet,spread_off _ _ _ h]
  exact (closed_panel G P g m hk v n).const 1

set_option maxHeartbeats 820000 in
theorem closed_chain (x : ((G.mux P).grid g n).Assign b) (l : List ℕ) :
    let f a := l.map (sheet G P g m hk v τ b (n := n) a)
    let W := startVector G P g m τ b
    let A := PolyLimit (coordinates G P g m hk v (n := n))
    InFamily A (fun a => Chain.result W x (f a)) ∧ A (fun a => Chain.remainder W x (f a)) := by
  have H := closed_panel G P g m hk v n
  induction l with
  | nil => exact ⟨⟨fun _ => H.const _,fun _ _ => H.const _⟩,H.const _⟩
  | cons q l ih =>
    let W := startVector G P g m τ b (n := n)
    let f a := l.map (sheet G P g m hk v τ b (n := n) a)
    let p a := Chain.result W x (f a)
    let r a := sheet G P g m hk v τ b (n := n) a q
    let s := r (zero_disk G P g m hk v n)
    have hp := H.spin (p := p) ih.1 (d := fun a => (r a).d)
      (sheet_phase G P g m hk v τ b q) (fun a => (r a).hd)
    exact ⟨H.update s.N hp (s.h x),H.add ih.2 (H.sub (H.amplitude s.N hp (s.h x))
      (H.const (s.N.amplitude (.start 0) (s.h x))))⟩

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.closed_chain
