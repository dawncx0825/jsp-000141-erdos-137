import ScalarClass
import ScalarNorm

/- Interface between the scalar sources in §9.5 and the actual
monomial exchange schedule in §9.6. All coordinates of an auxiliary
copy use the same matrix, simultaneously at all slots. -/
namespace Erdos137.Scalar.Sink
open Module Submodule Setting
noncomputable section
variable {K S C J X : Type} [Field K]

def Supply (P : Chart S C J X) (N Z : ℕ)
    (L : S × ℕ → Submodule K (Space K N)) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 ∧
    ∃ R : Fin (2*N+1) → Request S C X,
      (∀ i, (R i).Z = Z ∧ (R i).D = P.D ∧ ∀ s z, P.touch s z → (R i).sink.Match s z) ∧
      ∀ s, let q := fun i => (R i).sink.inlet (.inl s)
           Monotone q ∧ ∀ m, L (s,m) = rowLevel A q m

structure Align (P : Chart S C J X) (B : Setting K S J) where
  a : C → ℕ
  t : C → ℕ
  tag : ∀ s, B.tag s = P.tag s
  ha : ∀ s, B.a s = a (P.cell s)
  ht : ∀ s, B.t s = t (P.cell s)
  cap : ∀ c, a c ≤ 2*t c

namespace Align
variable {P : Chart S C J X} {B : Setting K S J} (H : Align P B)
  (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z)

include hz in
theorem initial : Supply P N Z (B.levels N 0 0) := by
  let R : Request S C X := {
    tag := P.cell
    high := fun _ => false
    H := fun c => 2*N*H.t c
    L := fun c => 2*N*H.t c
    le := le_rfl
    cap := fun c => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))).trans (hz c)
    Z := Z
    D := P.D
    mono := P.mono
    zero := P.zero }
  refine ⟨1,by simp,fun _ => R,fun i => ⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
  intro s
  refine ⟨fun _ _ _ => le_rfl,?_⟩
  intro m
  rw [B.level_zero]
  change (if m ≤ 2*N*B.t s then ⊤ else ⊥) =
    rowLevel 1 (fun _ => 2*N*H.t (P.cell s)) m
  rw [H.ht]
  split
  · rename_i h
    exact (row_top _ (by simp) _ _ (fun _ => h)).symm
  · rename_i h
    exact (row_bot _ _ _ (fun _ => not_le.mp h)).symm

variable [DecidableEq J]

include hz in
theorem aux (up : Bool) (j : J) (h k : ℕ) (hk : k ≤ N) :
    Supply P N Z (fun x => if B.tag x.1 = j then B.levels N h k x else
      if up then B.floorLevel N h x else B.ceilLevel N k x) := by
  let F := fun c => if up then 2*N*H.t c-H.a c*h else 2*N*H.t c+H.a c*k
  let Q := fun i c => clipped N (H.t c) (H.a c) h k i
  have hl (i : Fin (2*N+1)) (c : C) : if up then F c ≤ Q i c else Q i c ≤ F c := by
    cases up
    · exact clipped_upper .. 
    · exact clipped_lower ..
  have he (c : C) : 2*N*H.t c + H.a c*k ≤ Z :=
    (Nat.add_le_add_left (Nat.mul_le_mul (H.cap c) hk) _).trans
      ((show 2*N*H.t c+2*H.t c*N = 4*N*H.t c by ring).le.trans (hz c))
  have hf (c : C) : F c ≤ Z := by
    unfold F
    split
    · exact (Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (he c))
    · exact he c
  have hq (i : Fin (2*N+1)) (c : C) : Q i c ≤ Z :=
    (clipped_upper N (H.t c) (H.a c) h k i).trans (he c)
  let R := fun i => P.make up j F (Q i) Z (hl i) hf (hq i)
  refine ⟨B.A j,B.det j,R,fun i =>
    ⟨rfl,rfl,fun s z hs => P.make_match up j F (Q i) Z (hl i) hf (hq i) s z hs⟩,?_⟩
  intro s q
  have ht : q = if P.tag s = j then
      clipped N (H.t (P.cell s)) (H.a (P.cell s)) h k else fun _ => F (P.cell s) := by
    funext i
    rw [show q i = _ from P.make_order up j F (Q i) Z (hl i) hf (hq i) s]
    split <;> rfl
  rw [ht]
  by_cases hs : P.tag s = j
  · rw [ite_eq_left hs]
    refine ⟨clipped_monotone ..,?_⟩
    intro m
    simp [levels,H.tag,H.ht,H.ha,hs]
  · rw [ite_eq_right hs]
    refine ⟨fun _ _ _ => le_rfl,?_⟩
    intro m
    have hm : (if up then B.floorLevel N h (s,m) else B.ceilLevel N k (s,m)) =
        if m ≤ F (P.cell s) then ⊤ else ⊥ := by
      cases up <;> simp [F,floorLevel,ceilLevel,H.ht,H.ha]
    simp only [H.tag,hs,ite_false,hm]
    split
    · rename_i hl
      exact (row_top _ (B.det j) _ _ (fun _ => hl)).symm
    · rename_i hl
      exact (row_bot _ _ _ (fun _ => not_le.mp hl)).symm
end Align
end
end Erdos137.Scalar.Sink
