import UpJetMarkRun
import UpJetGridOrder
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Up Erdos137.Scalar.Frame Erdos137.Price Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {top : ℝ}


theorem map_pairs {α : Type*} {r s : α → α → Prop} (l : List α)
    (h : l.Pairwise r) (hs : ∀ a ∈ l, ∀ b ∈ l, r a b → s a b) :
    l.Pairwise s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun b hb => hs a (.head _) b (.tail _ hb) (ha b hb),
      ih hl (fun u hu v hv => hs u (.tail _ hu) v (.tail _ hv))⟩

namespace Plan
open Erdos137.Up.Calendar
variable {M F : ℕ} (L : Plan K (Fin M) G n b top)

set_option maxHeartbeats 900000 in
/-- Scheduling a row on a descending list of groups. A group may occupy
several cells, including any of the filler cells. -/
theorem grid_windows (hzero : IsEmpty L.init.U)
    (x : Fin (G*(M+F)) → ℝ) (hG : (log G)^2 ≤ (G:ℝ)/2)
    (hgap : ∀ i j, i < j → x i + 4*(G:ℝ) ≤ x j)
    (low high : Fin G → Fin M → JointPass K L.p L.t → Fin M ⊕ Fin F)
    (ho : ∀ r z, (L.ds r z).Pairwise fun u v =>
      rowIndex G M F (r,high r z v) < rowIndex G M F (r,low r z u))
    (hlo : ∀ r z, ∀ u ∈ L.ds r z, ∀ j i k,
      x (rowIndex G M F (r,low r z u)) - (G:ℝ)/2 ≤ log (u.tiles.B j i k).lo)
    (hhi : ∀ r z, ∀ u ∈ L.ds r z,
      log u.κ ≤ x (rowIndex G M F (r,high r z u)) + G)
    (hper : ∀ r z, ∀ u ∈ L.ds r z, FitsPeriod u.s u.tiles (eps G))
    (a : History G (Fin M)) : Windows L.init (L.instructions a) G := by
  have step (r s : Fin G) (z w : Fin M) (u) (hu : u ∈ L.ds r z)
      (v) (hv : v ∈ L.ds s w)
      (hlt : rowIndex G M F (s,high s w v) < rowIndex G M F (r,low r z u)) :
      ∀ j i k, v.κ ≤ eps G * (u.tiles.B j i k).lo := by
    intro j i k
    have hpos := (u.tiles.B j i k).pos
    rw [← Real.log_le_log_iff v.pos (mul_pos (eps_pos G) hpos),
      Real.log_mul (eps_pos G).ne' hpos.ne',eps,Real.log_exp]
    linarith only [hG,hgap _ _ hlt,hlo r z u hu j i k,hhi s w v hv,
      Nat.cast_nonneg (α:=ℝ) G]
  refine ⟨fun _ _ i => (hzero.false i).elim,?_,?_⟩
  · unfold Output.ordered instructions
    apply run_pairwise L.ds a
    · intro r z
      exact map_pairs _ (ho r z) (step r r z z)
    intro r s hrs z w u hu v hv
    exact step r s z w u hu v hv (earlier_row hrs _ _)
  intro u hu
  obtain ⟨r,z,_,_,h⟩ := run_member L.ds a G u hu
  exact hper r z u h

end Plan
end
end Erdos137.Calibration.Edge.Joint
#print axioms Erdos137.Calibration.Edge.Joint.Plan.grid_windows
