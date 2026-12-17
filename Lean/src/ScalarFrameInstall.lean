import ScalarPanel
import ScalarBuiltBoard
import ScalarRowMerge

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open Erdos137.Shift.Band Erdos137.Relative Sink.Cyclotomic
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E S C X : Type} [Field E] [NumberField E] {N d m w k : ℕ}
  {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
  {A : Chain E (Space E N) (S × ℕ)} {T D : ℕ → Request S C X}

structure Cabinet (A : Chain E (Space E N) (S × ℕ)) (T D : ℕ → Request S C X)
    (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) (m d w k : ℕ) where
  middle : Stage A T D B hb m d
  sources : Stacked middle.ts T
  sinks : Stacked (middle.xs++middle.ys) D
  lanes : ∀ i : Fin m, Lane E (T i) (D i) w k

namespace Cabinet
variable (P : Cabinet A T D B hb m d w k)

def action (l : ℕ) := panelMap P.lanes (P.middle.act l)

theorem bounded : ∀ᶠ l in atTop, ∀ v x,
    cost v (B v) (P.action l x).1 + fieldSq v (P.action l x).2 ≤
      4^(6*k+d+4)*fieldSq v x := by
  filter_upwards [P.middle.act_bound] with l hl
  exact fun v x => panel_bound P.lanes (P.middle.act l) v (B v) (hl v) x

end Cabinet
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open Erdos137.Shift.Band Erdos137.Relative Sink.Cyclotomic
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z q : ℕ}
  (F : Family G E I X) (r k : ℕ)

def ceiling := (4:ℝ)^(6*k+(∑ i, r*(2*Fintype.card (F.J i)))+4)

def budget := allowance F r k (ceiling F r k) 0

omit [NumberField E] in
theorem budget_slow : Erdos137.Up.Slow (budget F r k) :=
  allowance_slow F r k _ _

variable {F r k} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z}
  {w : ℕ} {t : ℝ}

abbrev Layout (F : Family G E I X) (Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z)
    (r q w k : ℕ) (t : ℝ) (B : Meter E (2*(r*q))) (hb : ∀ v, (B v).det ≠ 0) :=
  ∀ i, Cabinet (F.unit r q i) (reset (Q i) t).T (reset (Q i) t).D B hb
    (spanLines r (2*(r*q)) (Fintype.card (F.J i))) (r*(2*Fintype.card (F.J i))) w k

variable {B : Meter E (2*(r*q))} {hb : ∀ v, (B v).det ≠ 0}
  (P : Layout F Q r q w k t B hb)

def actions (l : ℕ) := fun i => (P i).action l

def rows (l : ℕ) (a : Inputs F r (2*(r*q)) k) : Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k) → E :=
  basisRow (actions P l) a

set_option maxHeartbeats 850000 in
theorem row_cost : ∀ᶠ l in atTop, ∀ v a,
    cost v (blocks (Inputs F r (2*(r*q)) k) (B v)) (rows P l a) ≤ ceiling F r k := by
  filter_upwards [eventually_all.mpr (fun i => (P i).bounded)] with l hl
  rintro v ⟨i,a⟩
  refine (atom_cost (actions P l) v (B v) i a).le.trans ?_
  have h := hl i v (Pi.single a 1)
  rw [fieldSq_atom (A:=fun i => Panel (spanLines r (2*(r*q)) (Fintype.card (F.J i))) k) v i a,
    mul_one] at h
  refine h.trans ?_
  unfold ceiling
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
  have hsum : r*(2*Fintype.card (F.J i)) ≤ ∑ b, r*(2*Fintype.card (F.J b)) :=
    single_le_sum (f:=fun b => r*(2*Fintype.card (F.J b))) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Nat.add_le_add_right (Nat.add_le_add_left hsum _) _

variable {u : E} (hu : u^2 = 3)

def mainMeter (n : ℕ) (u : E) : Meter E n := fun v => mainBlock n (split u v)

include hu in
omit [NumberField E] in
theorem mainMeter_det (n : ℕ) (v : InfinitePlace E) :
    (mainMeter n u v).det ≠ 0 := main_ne n _ (split_one hu v)

theorem rows_frame (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u)
    (mainMeter_det hu (2*(r*q)))) :
    ∀ᶠ l in atTop, ∀ v,
      let n := 2*(r*q)
      let R := targetRows v (budget F r k n) (rows P l)
      (blockForm n (Inputs F r n k) (split u) v - Rᴴ*R).PosSemidef := by
  filter_upwards [row_cost P] with l hl
  exact schedule_frame F r k _ _ 0 (by unfold ceiling; positivity) (split u) (split_one hu)
    (rows P l) (fun v i => by rw [pow_zero,mul_one]; exact hl v i)

end
end Erdos137.Scalar.Frame
namespace Erdos137.Scalar.Sink.Cyclotomic
open Module NumberField Erdos137.Shift.Band Erdos137.Relative Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hx : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {b : Prop} {p : (family hζ hm hx hF Y A hd).Table} {Q : Boards hζ hm hx hF Y Z}

set_option maxHeartbeats 1400000 in
theorem BuiltDisplay.install (hQ : BuiltDisplay hζ hm hx hF Y A hd r q b p Q)
    (w k : ℕ) (t : ℝ) (hw : 2*Z ≤ k*w)
    (B : Meter E (2*(r*q))) (hb : ∀ v, (B v).det ≠ 0) :
    Nonempty (Layout (Z:=Z) (Y:=Y) (h:=fun i : Clusters hζ => i.val) (hm:=hm) (hf:=hx)
      (family hζ hm hx hF Y A hd) Q r q w k t B hb) := by
  refine ⟨fun i => ?_⟩
  apply Classical.choice
  obtain ⟨us,fs,gs,ts,xs,ys,hbld,_,_,hl,hl',hn,h⟩ := hQ i
  let R := reset (Q i) t
  have ht := (h t).1.1
  have hs := (h t).1.2.1
  have wires (l : ℕ) : Nonempty (Lane E (R.T l) (R.D l) w k) :=
    Lane.exists_lane _ _ w k (by rw [R.ht]; exact hw) (by rw [R.hd]; exact hw)
  refine ⟨⟨⟨us,fs,gs,ts,xs,ys,hbld,?_,?_,
    Classical.choice (rack ht B hb),Classical.choice (rack hs B hb),hn⟩,
    ht,hs,fun j => Classical.choice (wires j)⟩⟩
  · rw [hl]; rfl
  · rw [List.length_append,hl']
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end
end Erdos137.Scalar.Sink.Cyclotomic
