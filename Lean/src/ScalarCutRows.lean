import UpSlots
import ScalarRowBalance

/- The shifted tests become concrete rows after restriction at Y.
Their scalar products include all source and sink packets. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Up Erdos137.Relative Erdos137.Shift.Band NumberField
open scoped Classical
noncomputable section

namespace AtCut
variable {X M Z : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  (a : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  (Y : ℝ)

abbrev Packet (J : Type) (X : ℕ) := Tag (Bool × Cell X) (J × Cell X)

def value (Z : ℕ) (p : Packet J X) (σ : Gal(E/ℚ)) (u : ℝ) :=
  if u < Y then rowValue hζ hm a act Z p σ u else 0

def total (Z : ℕ) (ts : List (Packet J X)) (σ τ : Gal(E/ℚ)) (u v : ℝ) :=
  (ts.map (fun p => value hζ hm a act Y Z p σ u * value hζ hm a act Y Z p τ v)).sum

omit [Fintype J] in
theorem beyond (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (hx : (X:ℝ) ≤ u) :
    slot act X (hζ.autToPow ℚ) σ u = .inr (hζ.autToPow ℚ σ,u) := by
  have hs : ¬∃ s : J × Cell X, matchesSlot act σ u s := by
    rintro ⟨s,hs⟩
    exact (not_lt.mpr hx) (hs.bounds act hu).2
  rw [Erdos137.Up.slot,dite_eq_right hs]

variable (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j)) (hy : (X:ℝ) ≤ Y)

include hi ho hy in
theorem value_eq (Z : ℕ) (p : Packet J X) (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    value hζ hm a act Y Z p σ u =
      (decode (fun s => (side s.1,s.2)) ((orbit hm hf a).extend Y) Z p
        (slot act X (hζ.autToPow ℚ) σ u) : ℝ) := by
  unfold value
  split
  · exact row_decode hζ hm hf a act side hi ho hy Z p σ hu ‹u < Y›
  · rename_i h
    rw [beyond hζ act σ hu (hy.trans (le_of_not_gt h))]
    simp [decode,Rule.extend,h]

include hi ho hy in
theorem total_eq (Z : ℕ) (ts : List (Packet J X)) (σ τ : Gal(E/ℚ)) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    total hζ hm a act Y Z ts σ τ u v =
      (dots (slot act X (hζ.autToPow ℚ) σ u) (slot act X (hζ.autToPow ℚ) τ v)
        (ts.map (decode (fun s => (side s.1,s.2)) ((orbit hm hf a).extend Y) Z)) : ℝ) := by
  induction ts with
  | nil => simp [total,dots]
  | cons p ts ih =>
    rw [List.map_cons,dots_cons,Nat.cast_add,← ih]
    simp only [total,List.map_cons,List.sum_cons,value_eq hζ hm a act Y side hi ho hy Z p σ hu,
      value_eq hζ hm a act Y side hi ho hy Z p τ hv,dot,Nat.cast_mul]

variable {a Y} (Q : Lines J (orbit hm hf a) Y Z)

def signed (w k l : ℕ) (σ τ : Gal(E/ℚ)) (u v : ℝ) : ℝ :=
  let B := fun z ts => total (X:=X) hζ hm a act Y z ts σ τ u v
  B Z ((Q.T l).inList w k) + B Z ((Q.D l).sink.inList w k) -
    B 1 ((Q.T l).outList w k) - B 1 ((Q.D l).sink.outList w k)

include hi ho hy in
theorem signed_eq (w k l : ℕ) (σ τ : Gal(E/ℚ)) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : (Q.T l).tag = fun s => (side s.1,s.2))
    (hd : (Q.D l).tag = fun s => (side s.1,s.2)) :
    signed hζ hm act Q w k l σ τ u v =
      (Q.T l).netDot (Q.D l) w k (slot act X (hζ.autToPow ℚ) σ u)
        (slot act X (hζ.autToPow ℚ) τ v) := by
  have he := fun z ts => total_eq hζ hm a act Y side hi ho hy z ts σ τ hu hv
  have h₁ := (Q.T l).inputs_eq w k
  have h₂ := (Q.T l).outputs_eq w k
  have h₃ := (Q.D l).sink.in_eq w k Z
  have h₄ := (Q.D l).sink.out_eq w k
  rw [Q.ht,ht,Q.source] at h₁
  rw [ht,Q.source] at h₂
  have hs : (Q.D l).sink.tag = (Q.D l).tag := rfl
  have hD : (Q.D l).sink.D = (Q.D l).D := rfl
  rw [hs,hd,hD,Q.sink] at h₃ h₄
  simp only [signed,he,h₁,h₂,h₃,h₄,Request.netDot]

end AtCut
end
end Erdos137.Scalar.Sink
