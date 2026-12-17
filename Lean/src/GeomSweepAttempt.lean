import GeomSweepTriple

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
open Filter Topology

structure Attempt (n : ℕ) where
  tests : Trial G P g v n
  a : disk G P g m hk v n
  d : ℕ
  e : ℝ
  z : ℂ
  small : ‖z‖ ≤ e
  Z : FrameZ G (D := D) m n
  close : ∀ q i j, ‖Z q i j - fixedZ G P g m hk v a q i j‖ ≤ e
  outZ : Mat (Selected (pin G D m) n)
  endClose : ∀ i j, ‖outZ i j - (fixed G P g m hk v a 0).Z i j‖ ≤ e
  raw : Tape (pin G D m) n
  center : Tape (pin G D m) n
  hraw : Fits G P g m hk v a raw Z d e
  hcenter : Fits G P g m hk v a center Z d e
  raw_src : ∀ q, raw.src q = Device.raw (G.mux P) g (algebraMap E (AlgebraicClosure E))
    tests.2.1.val tests.2.2
  center_src : ∀ q i, center.src q i = v.embedding (origin G m tests.1 i)
  raw_end : ∀ p, raw.slot p (n+2) = tests.2.1.val (Device.lastValue (G.mux P) g tests.2.2 p)
  center_end : ∀ p, center.slot p (n+2) = 0

namespace Attempt
variable {G P g m hk v} (Y : Attempt G P g m hk v n)
def ideal := idealTape G P g m hk v Y.a Y.tests.2.1.val Y.tests.1 Y.tests.2.2
def result := Y.raw.output - (1-Y.z) • Y.center.output
def resultZ := (1-Y.z) • Y.outZ

def closeQ (ε : ℝ) : Prop := ∃ h : Strict Y.resultZ, Q Y.resultZ h Y.result ≤
  Q (fixed G P g m hk v Y.a 0).Z (fixed G P g m hk v Y.a 0).hz Y.ideal.output + ε

theorem ideal_eq : Y.ideal.output =
    (state G P g m hk v Y.tests.2.1.val Y.tests.1 Y.tests.2.2 Y.a 0).W :=
  funext fun i => (state_echo G P g m hk v Y.tests.2.1.val Y.tests.1 Y.tests.2.2 Y.a i).symm

theorem ideal_src (q : ℕ) : Y.ideal.src q = Y.raw.src q - Y.center.src q := by
  rw [Y.raw_src]
  funext i
  rw [Pi.sub_apply,Y.center_src]
  rfl

theorem ideal_end (p : Selected (pin G D m) n) :
    Y.ideal.slot p (n+2) = Y.raw.slot p (n+2) := by
  simp only [Y.raw_end,ideal,idealTape,slotVal,lt_self_iff_false,dite_false]

theorem center_bounded {q : ℕ} (i : Edge G (D := D) m n q) :
    ∃ B : ℝ, ∀ r : Attempt G P g m hk v n, ‖r.center.src q i‖ ≤ B := by
  refine ⟨‖v.embedding ((G.group m.1).signalMean m.2 i.val.1.property.choose)‖+1,fun r => ?_⟩
  rw [r.center_src,origin]
  split
  · rw [map_zero,norm_zero]; positivity
  rw [Joint.Batch.center,map_add,map_inv₀,map_natCast]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.card_pos (α := Seed (r.tests.1:ℝ))))

end Attempt

omit [Nonempty X] [Fintype X] in
theorem ultra_limit {α β : Type} [TopologicalSpace β] [CompactSpace β]
    (l : Ultrafilter α) (x : α → β) :
    ∃ u, Tendsto x l (𝓝 u) := ⟨(l.map x).lim, (l.map x).le_nhds_lim⟩

omit [Nonempty X] [Fintype X] in
theorem bounded_limit {α : Type} (l : Ultrafilter α) (x : α → ℂ)
    (B : ℝ) (hb : ∀ i, ‖x i‖ ≤ B) : ∃ u, Tendsto x l (𝓝 u) := by
  let : CompactSpace (Metric.closedBall (0:ℂ) B) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let y (i : α) : Metric.closedBall (0:ℂ) B := ⟨x i,by simpa using hb i⟩
  obtain ⟨u,h⟩ := ultra_limit l y
  exact ⟨u.val,(continuous_subtype_val.tendsto u).comp h⟩


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Attempt.ideal_eq
#print axioms Erdos137.Relative.Multiplex.Gather.bounded_limit
