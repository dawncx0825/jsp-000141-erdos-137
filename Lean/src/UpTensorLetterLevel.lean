import UpTensorLetterIso
import ScalarFrameOutputGroup
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ}
    [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    (W : WindowPrice.System K) {B H D ρ : ℝ} {p : Fin G}

abbrev Others (p : Fin G) (t : Fin n) := OtherWords (m:=fun _ : Fin G => n) p t

instance othersNe (p : Fin G) (t : Fin n) : Nonempty (Others p t) :=
  ⟨⟨fun _ => t,rfl⟩⟩

omit [IsGalois ℚ K] [Profiles] [NeZero n] in
theorem Valid.depth_le {x : State K σ G n} (hx : Valid B H p.val x)
    (D : ℝ) (w : Fin G → Fin n) :
    depth D x.step w ≤ D + (G:ℝ)*H := by
  unfold depth
  apply add_le_add_right
  simpa using sum_le_sum (s:=univ) (fun i _ => ((hx.test i).box.2 (w i)).2)

/-- The two cuts of a history are regrouped before the tensor, its heights,
or the prefix index are selected. Each group has its own sequence of passes. -/
structure GrowthStep (p : Fin G) (A B : Packets K Λ G n b) (D H ρ : ℝ) where
  t : Fin n
  J : Sector
  c : Fin b → Cut
  hc : ∀ u, J ≤ (c u).J
  ω : ℝ
  pos : 0 < ω
  credit : Λ → ℝ
  h : ℝ
  top : D + (G:ℝ)*H ≤ h
  g : Fin n → GroupData K (Others p t) b J h
  R : Type
  [fin : Fintype R]
  r : Λ → Fin n → R → Query K (Others p t → Vec K b) J
  allowed : ∀ l i j, Output.legal (g i).ds (r l i j).m
  high : ∀ l i j, (r l i j).t ≤ h
  cost : ∀ i, (g i).error ≤ ρ * pageScale (m:=fun _ : Fin G => n) p t b ω
  old : Grouping A (grouped p t c hc r (fun i => (g i).start) ω credit)
  new : Grouping B (grouped p t c hc r (fun i => (g i).finish) ω credit)

attribute [instance] GrowthStep.fin

set_option maxHeartbeats 2000000 in
theorem compare_at {A A' : Packets K Λ G n b}
    (u : GrowthStep p A A' D H ρ)
    {x : State K σ G n} (hx : Valid B H p.val x) (l : Λ) :
    measured (m:=fun _ : Fin G => n) x.mat A.c A.Φ A.typed (A.T l) W A.ω (A.base l)
        (depth D x.step) - ρ ≤
    measured (m:=fun _ : Fin G => n) x.mat A'.c A'.Φ A'.typed (A'.T l) W A'.ω (A'.base l)
        (depth D x.step) := by
  rw [grouped_pay _ _ _ _ _ _ _ _ _ _ _ _ u.old, grouped_pay _ _ _ _ _ _ _ _ _ _ _ _ u.new]
  refine pagePay_level (m:=fun _ : Fin G => n) p u.t x.mat u.c u.hc (u.r l)
    (fun i => (u.g i).start) W (hx.fresh p le_rfl).1 (fun i => (u.g i).finish)
    _ _ _ _ ?_ ?_
  · have hw := u.pos
    unfold pageScale
    have hb : 0 < b := NeZero.pos _
    have hcard : 0 < Fintype.card (Others p u.t) := Fintype.card_pos
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hcard)) hw
  · intro i
    exact (u.g i).with_rows W (u.r l i)
      (rowQuery (m:=fun _ : Fin G => n) p u.t x.mat u.c u.hc (depth D x.step) i)
      (u.allowed l i) (u.high l i) (fun _ => rfl)
      (fun j => (hx.depth_le D _).trans u.top) (u.cost i)

theorem comparison_of_growth (P : History G σ → Packets K Λ G n b)
    (make : ∀ (p : Fin G) (a : History G σ), (∀ q, a q = none ↔ p.val ≤ q.val) →
      ∀ s : σ, GrowthStep p (P a) (P (Function.update a p (some s))) D H ρ) :
    Comparison P W B H D ρ := by
  intro p x hx s l
  exact compare_at W (make p x.history hx.used s) hx l
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.compare_at
#print axioms Erdos137.Calibration.Edge.comparison_of_growth
