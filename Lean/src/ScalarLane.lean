import ScalarPorts

/- One fixed line in the actual 6k+3 numbering: split the input,
send its first part through the source, and feed the output wire
of the middle operator into the matched sink. -/
namespace Erdos137.Scalar.Sink
open Module LinearMap NumberField Finset Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E S J X : Type} [Field E] {T D : Request S J X} {w k : ℕ}

structure Lane (E : Type) [Field E] (T D : Request S J X) (w k : ℕ) where
  source : Wired E (S ⊕ X) (T.inputs w k) (T.residues w k ++ [T.sink.inlet]) (4*k+2)
  sink : Wired E (S ⊕ X) (D.sink.inlet :: D.sink.inputs w k) (D.sink.residues w k) (2*k)

namespace Lane

theorem exists_lane (T D : Request S J X) (w k : ℕ)
    (ht : 2*T.Z ≤ k*w) (hd : 2*D.Z ≤ k*w) : Nonempty (Lane E T D w k) := by
  obtain ⟨s⟩ := T.source_wire (K:=E) w k ht
  obtain ⟨t⟩ := D.sink_wire (K:=E) w k hd
  exact ⟨s,t⟩

variable (L : Lane E T D w k)
abbrev Deck (E : Type) (k : ℕ) := Fin (6*k+3) → E
abbrev Parts (E : Type) (k : ℕ) := (Fin (4*k+2) → E) × E
abbrev Free (E : Type) (k : ℕ) := Fin (2*k) → E

def split (k : ℕ) : Deck E k ≃ₗ[E] (Fin (4*k+3) → E) × Free E k :=
  depart (joinFin (by omega : 4*k+3+2*k=6*k+3))

def merge (k : ℕ) : ((Fin (4*k+2) → E) × (Fin (2*k+1) → E)) ≃ₗ[E] Deck E k :=
  (depart (joinFin (by omega : 4*k+2+(2*k+1)=6*k+3))).symm

def forward : (Fin (4*k+3) → E) ≃ₗ[E] (Fin (4*k+3) → E) :=
  L.source.toCircuit.run (T.counts w k).1 (by simp [(T.counts w k).2.1])

def backward : (Fin (2*k+1) → E) ≃ₗ[E] (Fin (2*k+1) → E) :=
  L.sink.toCircuit.run (by simp [(D.counts w k).2.2.1]) (D.counts w k).2.2.2

def send : Deck E k ≃ₗ[E] Parts E k × Free E k :=
  (split k).trans ((L.forward.trans (emit k)).prodCongr (LinearEquiv.refl _ _))

def receive : ((Fin (4*k+2) → E) × E × Free E k) ≃ₗ[E] Deck E k :=
  ((LinearEquiv.refl _ _).prodCongr ((accept k).symm.trans L.backward)).trans (merge k)

theorem send_le (v : InfinitePlace E) (x : Deck E k) :
    let z := L.send x
    (fieldSq v z.1.1 + ‖v.embedding z.1.2‖^2) + fieldSq v z.2 ≤
      4^(4*k+2)*fieldSq v x := by
  let p := split (E:=E) k x
  have hh : fieldSq v p.1 + fieldSq v p.2 = fieldSq v x :=
    depart_sq (joinFin (by omega : 4*k+3+2*k=6*k+3)) x v
  have he : fieldSq v (L.forward p.1) ≤ 4^(4*k+2) * fieldSq v p.1 :=
    L.source.toCircuit.run_le _ _ _ _
  have hp : 0 ≤ fieldSq v p.2 := sum_nonneg fun _ _ => _root_.sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=4*k+2)) hp
  change fieldSq v (emit k (L.forward p.1)).1 + ‖v.embedding (emit k (L.forward p.1)).2‖^2 +
    fieldSq v p.2 ≤ _
  rw [emit_sq,← hh,mul_add]
  exact add_le_add he (by simpa using h)

set_option maxHeartbeats 500000 in
theorem receive_le (v : InfinitePlace E) (a : Fin (4*k+2) → E) (b : E) (c : Free E k) :
    fieldSq v (L.receive (a,b,c)) ≤
      4^(2*k)*(fieldSq v a + (‖v.embedding b‖^2 + fieldSq v c)) := by
  let x := (accept (E:=E) k).symm (b,c)
  let z := L.receive (a,b,c)
  have hh : fieldSq v a + fieldSq v (L.backward x) = fieldSq v z := by
    have h := depart_sq (joinFin (by omega : 4*k+2+(2*k+1)=6*k+3)) z v
    change fieldSq v ((merge k).symm z).1 + fieldSq v ((merge k).symm z).2 = _ at h
    rw [show (merge k).symm z = (a,L.backward x) from (merge k).symm_apply_apply _] at h
    exact h
  have he : fieldSq v (L.backward x) ≤ 4^(2*k) * fieldSq v x :=
    L.sink.toCircuit.run_le _ _ _ _
  have hp : 0 ≤ fieldSq v a := sum_nonneg fun _ _ => _root_.sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=2*k)) hp
  have ha := accept_sq k x v
  dsimp only at ha
  rw [show accept k x = (b,c) from (accept k).apply_symm_apply _] at ha
  rw [← hh,mul_add,ha]
  exact add_le_add (by simpa using h) he

end Lane
end
end Erdos137.Scalar.Sink
