import ScalarCoreTrace
import ScalarAccount

namespace Erdos137.Scalar
open Erdos137.Relative Erdos137.Mixed Real Finset Filter Topology
noncomputable section

namespace Arch
variable {S E : Type} [Fintype S] [Fintype E] (G : Arch S E)

def entry (r w : ℕ) (same : Bool) (s z : S) :=
  let n : ℝ := 2*(r:ℝ)*w
  (n+1)*(n*G.t s)*(n*G.t z) +
    auxNet same (n*G.t s) (G.a s) (n*G.t z) (G.a z) r w

def evaluate (d : S → S → ℝ) := Sink.Envelope.bill G.l G.z G.diag G.κ d

theorem eval_eq (r w : ℕ) (d : S → S → ℝ)
    (hd : ∀ s, d s s = G.entry r w true s s)
    (he : ∀ i, d (G.l i) (G.z i) = G.entry r w (G.same i) (G.l i) (G.z i)) :
    let n := 2*(r*w)
    G.evaluate d = ((n:ℝ)+1)*n^2*G.traceForm + G.exchange r w := by
  simp only [evaluate,Sink.Envelope.bill,hd,he,entry,Arch.traceForm,Arch.exchange,
    Nat.cast_mul,Nat.cast_ofNat,mul_add,sum_add_distrib,mul_sub,mul_sum]
  rw [add_sub_add_comm]
  congr 1
  congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)
end Arch

namespace Core
variable {G : Type} [Fintype G] {X : ℕ} (σ : G → G)

def mesh (r : ℕ) := pairCharge/(16*(r:ℝ)^2)

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have h₀ : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h : Tendsto (fun r : ℕ => (16:ℝ)*r^2) atTop atTop :=
    (h₀.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 16)
  exact tendsto_const_nhds.div_atTop h

theorem budget (hx : 9 ≤ X) (r w : ℕ) (hr : 0 < r)
    (d : BandSlot G X → BandSlot G X → ℝ)
    (hd : ∀ s, d s s = (graph σ X).entry r w true s s)
    (he : ∀ i, d ((graph σ X).l i) ((graph σ X).z i) =
      (graph σ X).entry r w i.1 ((graph σ X).l i) ((graph σ X).z i)) :
    let n := 2*(r*w)
    let g := (Fintype.card G:ℝ)
    (graph σ X).evaluate d ≤
      2*g*(n+1)*n^2*(Trace.profile X).A + index n/2*(g*archCost) +
        mesh r*(2*g)*index n := by
  intro n g
  have h := (graph σ X).off_budget r w hr
  rw [(graph σ X).eval_eq r w d hd he]
  refine h.trans_eq ?_
  rw [Arch.target,off_eq σ hx,signed_eq σ hx,trace_eq,trace_profile (by omega)]
  unfold mesh g n
  ring
end Core

end
end Erdos137.Scalar
