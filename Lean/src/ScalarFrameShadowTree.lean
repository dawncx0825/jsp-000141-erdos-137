import UpLeafShare
import OAI.NumberTheory.Beal.Angle
namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal Cone Finset Erdos137.Up Erdos137.Scalar.Sink
open scoped Classical BigOperators
noncomputable section
variable {P : Type} {D d s : ℕ} {w : P → ℝ} {T U : Finset P}


inductive Tree (w : P → ℝ) (D : ℕ) : ℕ → Finset P → Prop
  | leaf {d : ℕ} (l : P) (h : w l = 1/(2:ℝ)^d) (hd : d ≤ D) :
      Tree w D d {l}
  | gate {d : ℕ} {T U : Finset P} (hd : d < D) (ht : Disjoint T U)
      (left : Tree w D (d+1) T) (right : Tree w D (d+1) U) :
      Tree w D d (T ∪ U)

theorem halfTree (hT : T.card = 2^s) (hD : d+s ≤ D)
    (h : ∀ l ∈ T, w l = 1/(2:ℝ)^(d+s)) : Tree w D d T := by
  induction s generalizing T d with
  | zero =>
    obtain ⟨l,rfl⟩ := card_eq_one.mp (by simpa using hT)
    exact .leaf l (h l (by simp)) hD
  | succ s ih =>
    rw [pow_succ] at hT
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (s:=T) (n:=2^s) (by omega)
    rw [← union_sdiff_of_subset hA]
    refine .gate (by omega) disjoint_sdiff_self_right
      (ih (d:=d+1) hc (by omega) ?_) (ih (d:=d+1) (T:=T \ A) (by rw [card_sdiff_of_subset hA];omega) (by omega) ?_)
    · intro l hl
      rw [h l (hA hl),show d+(s+1) = d+1+s by omega]
    intro l hl
    rw [h l (mem_sdiff.mp hl).1,show d+(s+1) = d+1+s by omega]

theorem reserveTree (hT : T.card+1 = 2^s) (hD : d+s ≤ D)
    (h : ∀ l ∈ T, w l = 1/(2:ℝ)^(d+s)) (hu : Tree w D (d+s) U)
    (hi : Disjoint T U) : Tree w D d (T ∪ U) := by
  induction s generalizing T d with
  | zero =>
    have he : T = ∅ := card_eq_zero.mp (by simpa using hT)
    simpa [he] using hu
  | succ s ih =>
    rw [pow_succ] at hT
    have hp : 0 < (2:ℕ)^s := by positivity
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (s:=T) (n:=2^s) (by omega)
    have h₀ : d+(s+1) = d+1+s := by omega
    rw [← union_sdiff_of_subset hA,union_assoc]
    rw [h₀] at hu h
    refine .gate (by omega) (disjoint_union_right.mpr
      ⟨disjoint_sdiff_self_right,hi.mono_left hA⟩)
      (halfTree (d:=d+1) (D:=D) hc (by omega) (fun l hl => h l (hA hl)))
      (ih (d:=d+1) (T:=T \ A) (by rw [card_sdiff_of_subset hA];omega) (by omega)
        (fun l hl => h l (mem_sdiff.mp hl).1) hu (hi.mono_left sdiff_subset))

def maxDepth (J : Type) [Fintype J] (Z d : ℕ) := d + Nat.clog 2 (Fintype.card J*(2*Z))

theorem dyadicTree (J : Type) [Fintype J] {Z : ℕ} (hz : Z+1=2^d) :
    Tree (portion (J:=J) (Z:=Z)) (maxDepth J Z d) 0 univ := by
  let : DecidableEq (Leaves J Z) := fun a b => Classical.propDecidable (a = b)
  let T : Finset (Leaves J Z) := univ.map Function.Embedding.inl
  let U : Finset (Leaves J Z) := univ.map Function.Embedding.inr
  have he : (Z:ℝ)+1=2^d := by exact_mod_cast hz
  rw [show (univ : Finset (Leaves J Z)) = T ∪ U by ext l;cases l <;> simp [T,U]]
  refine reserveTree (T:=T) (U:=U) (s:=d) (d:=0) (D:=maxDepth J Z d) (by simpa [T] using hz) (by unfold maxDepth;omega) ?_
    (halfTree (T:=U) (d:=0+d) (D:=maxDepth J Z d) (s:=Nat.clog 2 (Fintype.card J*(2*Z))) (by unfold U; rw [card_map,card_univ,Fintype.card_fin];rfl)
      (by simp [maxDepth]) ?_) ?_
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    simp [portion,he]
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    simp [portion,he,smallLeaves,pow_add]
    rfl
  refine Finset.disjoint_left.mpr fun l ht hu => ?_
  obtain ⟨i,_,rfl⟩ := mem_map.mp ht
  simp [U] at hu

end
end Erdos137.Scalar.Frame.Cold.Shadow
