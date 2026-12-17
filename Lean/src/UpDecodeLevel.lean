import UpLevel
import ScalarFlowView

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X M Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j)) (hy : (X:ℝ) ≤ Y)
  (w k l : ℕ) (hw : 2*Z ≤ k*w)
  (ht : (Q.T l).tag = fun s => (side s.1,s.2))
  (hd : (Q.D l).tag = fun s => (side s.1,s.2))

def observe (Y : ℝ) (V : Actual E) (σ : Gal(E/ℚ)) (u : ℝ) :=
  if u < Y then (V σ).eval u else 0

def cutVal (Y : ℝ) (σ : Gal(E/ℚ)) (u : ℝ) (V : Actual E) :=
  ⌊observe Y V σ u⌋₊

include hi ho hy in
theorem read_tag (p : Label J X) (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (z : ℕ) :
    observe Y (galRow hζ hm a act z p) σ u =
      (decode (fun s => (side s.1,s.2)) ((orbit hm hf a).extend Y) z p
        (slot act X (hζ.autToPow ℚ) σ u) : ℝ) := by
  simp only [observe,galRow_eval]
  exact AtCut.value_eq hζ hm a act Y side hi ho hy z p σ hu

include hi ho hy hw ht hd in
theorem start_end_level (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (m : ℕ) :
    let s := slot act X (hζ.autToPow ℚ) σ u
    (∑ j, (level m (cutVal Y σ u (startRow hζ hm a act (Q.T l) (Q.D l) w k j)) -
           level m (cutVal Y σ u (endRow hζ hm a act (Q.T l) (Q.D l) w k j)))) =
      level m ((Q.T l).sink.inlet s) - level m ((Q.D l).sink.inlet s) := by
  intro s
  let f := fun p : (J × Cell X) ⊕ ((ZMod M)ˣ × ℝ) → ℕ => level m (p s)
  let V := fun z => decode (fun s : J × Cell X => (side s.1,s.2)) ((orbit hm hf a).extend Y) z
  have read (ts : List (Label J X)) (e : ts.length = 6*k+3) (z : ℕ) :
      ∑ j, level m (cutVal Y σ u (galRow hζ hm a act z (grab ts e j))) =
        ((ts.map (V z)).map f).sum := by
    rw [List.map_map,sum_map,← grab_sum ts e]
    refine sum_congr rfl fun i _ => ?_
    rw [cutVal,read_tag hζ hm act side hi ho hy _ σ hu,Nat.floor_natCast]
    rfl
  have h₁ := (Q.T l).inputs_eq w k
  have h₂ := (Q.T l).outputs_eq w k
  have h₃ := (Q.D l).sink.in_eq w k Z
  have h₄ := (Q.D l).sink.out_eq w k
  rw [Q.ht,ht,Q.source] at h₁
  rw [ht,Q.source] at h₂
  have hs : (Q.D l).sink.tag = (Q.D l).tag := rfl
  have hD : (Q.D l).sink.D = (Q.D l).D := rfl
  rw [hs,hd,hD,Q.sink] at h₃ h₄
  simp only [sum_sub_distrib,startRow,endRow,startTag,endTag,Q.ht,read]
  unfold V incoming outgoing
  rw [List.map_append,h₁,h₃,List.map_append (l₁ := (Q.T l).outList w k),h₂,h₄]
  exact sub_eq_of_eq_add' (net_level (Q.T l) (Q.D l) w k (by rw [Q.ht]; exact hw)
    (by rw [Q.hd]; exact hw) s m)

end
end Erdos137.Up
#print axioms Erdos137.Up.start_end_level
