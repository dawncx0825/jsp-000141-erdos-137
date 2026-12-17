import GeomSweepIdeal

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

variable {α : Type} {l : Filter α} {A' : α → disk G P g m hk v n}
    {Z : α → FrameZ G (D := D) m n}

theorem fixed_cont (q : ℕ) :
    Continuous (fun a : disk G P g m hk v n => (fixed G P g m hk v a q).Z) :=
  continuous_pi fun i => continuous_pi fun j =>
    (fixed_series G P g m hk v q i j).continuous (show Continuous
      (coordinates G P g m hk v (n := n)) from continuous_subtype_val)

variable (ha : Tendsto A' l (𝓝 a)) (q : ℕ)

include ha in
theorem limit_fixed :
    Tendsto (fun t => fixedZ G P g m hk v (A' t) q) l (𝓝 (fixedZ G P g m hk v a q)) :=
  ((fixed_cont G P g m hk v (q+1)).tendsto a).comp ha

include ha in
omit [Nonempty X] in
theorem limit_blade (i : Edge G (D := D) m n q) :
    Tendsto (fun t => blade G P g m hk v (A' t).val q i) l
      (𝓝 (blade G P g m hk v a.val q i)) := by
  have he : Continuous (coordinates G P g m hk v (n := n)) := continuous_subtype_val
  exact (tendsto_pi_nhds.mp ((he.tendsto a).comp ha) i.val).const_mul _

variable (hz : Tendsto (fun t => Z t q) l (𝓝 (fixedZ G P g m hk v a q)))
include ha hz in
theorem limit_incoming :
    Tendsto (fun t => incomingZ G P g m hk v (A' t) (Z t) q) l
      (𝓝 (incomingZ G P g m hk v a (fixedZ G P g m hk v a) q)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact ((limit_blade G P g m hk v a ha q i).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz i.val.1) j.val.1)).mul
      (limit_blade G P g m hk v a ha q j)

variable {R : α → Tape (pin G D m) n} {u x : Vec (Edge G (D := D) m n q)}
    (hu : Tendsto (fun t => (R t).src q) l (𝓝 u))
    (hx : Tendsto (fun t => (R t).next q) l (𝓝 x))

include ha hx in
omit [Nonempty X] in
theorem limit_feed :
    Tendsto (fun t => feedIn G P g m hk v (A' t) q ((R t).next q)) l
      (𝓝 (feedIn G P g m hk v a q x)) := by
  refine tendsto_pi_nhds.mpr fun i => (limit_blade G P g m hk v a ha q i).mul ?_
  exact tendsto_pi_nhds.mp (limit_run (tendsto_const_nhds (x := leftMat G P g m hk v n q)) hx) i

include hu in
omit [Nonempty X] [Fintype X] in
theorem limit_load :
    Tendsto (fun t => loader G P g m hk v n q ((R t).src q)) l
      (𝓝 (loader G P g m hk v n q u)) :=
  ((loader G P g m hk v n q).continuous_of_finiteDimensional.tendsto u).comp hu

omit [Nonempty X] [Fintype X] in
theorem limit_mass {D I : Type} [Fintype D] [DecidableEq D] {c : I ↪ D}
    {n q : ℕ} {R : α → Tape c n} {u x : Vec (Live c n q)}
    (hu : Tendsto (fun t => (R t).src q) l (𝓝 u))
    (hx : Tendsto (fun t => (R t).next q) l (𝓝 x)) :
    ∃ c : ℝ, Tendsto (fun t => (R t).total q) l (𝓝 c) := by
  let F (p : Vec (Live c n q) × Vec (Live c n q)) :=
    (∑ j, ‖Tape.socket p.1 j‖) + ∑ k, ‖p.2 k‖
  have hc : Continuous F := by
    refine Continuous.add (continuous_finsetSum _ fun j _ => ?_)
      (continuous_finsetSum _ fun k _ => by fun_prop)
    unfold Tape.socket
    split <;> fun_prop
  refine ⟨F (u,x),?_⟩
  have h := (hc.tendsto (u,x)).comp (hu.prodMk_nhds hx)
  change Tendsto (fun t => F ((R t).src q,(R t).next q)) l (𝓝 (F (u,x)))
  exact h

variable {d : α → ℕ} (hd : Tendsto d l atTop)

include ha hz hu hx hd in
theorem limit_active :
    Tendsto (fun t => activeOut G P g m hk v (A' t) (R t) (Z t) (d t) q) l
      (𝓝 (idealMove G P g m hk v a q u x)) :=
  limit_run (tendsto_const_nhds (x := rightMat G P g m hk v n q))
    ((liveNode G (D := D) m hk v n q).transfer_converges (incoming_strict G P g m hk v a q)
      (limit_incoming G P g m hk v a ha q hz)
      (limit_feed G P g m hk v a ha q hx)
      (limit_load G P g m hk v q hu) hd)

include ha hz hu hx hd in
theorem limit_idle (p : Selected (pin G D m) n) :
    Tendsto (fun t => idleOut G P g m hk v (A' t) (R t) (Z t) (d t) q p) l
      (𝓝 (idealAdd G P g m hk v a q u x p)) := by
  have ht := (liveNode G (D := D) m hk v n q).reply_converges
    (incoming_strict G P g m hk v a q) (limit_incoming G P g m hk v a ha q hz)
    (limit_feed G P g m hk v a ha q hx) (limit_load G P g m hk v q hu) hd
  exact tendsto_finsetSum _ fun k _ =>
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz p) k.val.1)).mul
      (limit_blade G P g m hk v a ha q k)).mul (tendsto_pi_nhds.mp ht k)


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.limit_active
#print axioms Erdos137.Relative.Multiplex.Gather.limit_idle
#print axioms Erdos137.Relative.Multiplex.Gather.limit_mass
