import UpDecodeLevel
import UpTransform
import UpRoster

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

def inletDiff {J U : Type} (T R : Orders J X U) (m : ℕ) (s : (J × Cell X) ⊕ U) :=
  level m (T.sink.inlet s) - level m (R.sink.inlet s)

lemma inlet_ext {J U : Type} (T R : Orders J X U) (m : ℕ) (x : U) :
    inletDiff T R m (.inr x) = 0 := by
  simp [inletDiff,Request.sink,Flow.inlet,T.zero,R.zero]

variable (hζ hm hf hF Y A hd Q r q) in
def clusterLevel (σ : Gal(E/ℚ)) (u : ℝ) (m : ℕ) (i : Clusters hζ) :=
  let C := family hζ hm hf hF Y A hd
  let B := reset (Q i) t
  let s := slot (action hζ hF i) X (hζ.autToPow ℚ) σ u
  ∑ l ∈ range (spanLines r (2*(r*q)) (Fintype.card (C.J i))), inletDiff (B.T l) (B.D l) m s

include d in
theorem cluster_core (i : Clusters hζ) (s : Fiber hζ hF i × Cell X)
    {u : ℝ} (hu : 0 < u) (hs : inside s.2 u) (m : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let B := (C.slice i).setting (C.A i) (C.det i)
    clusterLevel r q hζ hm hf hF Y A hd Q t (action hζ hF i s.1) u m i =
      ∑ j, level m (clipped (r*q) (B.t s) (B.a s) (r*q) (r*q) j) := by
  intro C B
  obtain ⟨us,vs,ts,xs,ys,hi,ho,h1,h2,_,hh⟩ := d i
  rw [clusterLevel]
  rw [slot_here _ (injective_action hζ hF i) _ (s:=s) hu ⟨rfl,hs⟩]
  refine main_level B hi.path ho.path (hh t).1.1 (hh t).1.2.1 _ ?_ ?_ s m
  · rw [h1]; exact le_rfl
  · rw [List.length_append,h2]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

include d hw ht in
theorem roster_level (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (m : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, (level m (cutVal t σ u (V a)) - level m (cutVal t σ u (U a)))) =
      ∑ i, clusterLevel r q hζ hm hf hF Y A hd Q t σ u m i := by
  intro C act n V U
  unfold clusterLevel
  refine roster_sum C r n k _ _ ?_
  intro i l
  exact start_end_level hζ hm (act i) (reset (Q i) t) (C.slice i).side
    (injective_action hζ hF i) (orient_action hζ hm hf hF Y A hd i) ht w k l hw
    (d.tags i t l).1 (d.tags i t l).2 σ hu m

end
end Erdos137.Up
#print axioms Erdos137.Up.cluster_core
#print axioms Erdos137.Up.roster_level
