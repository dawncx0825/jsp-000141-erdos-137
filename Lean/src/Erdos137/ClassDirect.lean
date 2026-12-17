import Erdos137.ClassPlan
import Erdos137.ClassWitness

namespace Erdos137.Direct

def next (A mask x z : ℕ) : ℕ :=
  if mask.testBit (x%6) then coreStep (A*x^2) z else z

def run (c mask l u s t z : ℕ) : ℕ :=
  walk (fun i => walk (next (c*(unit6 i)^3) mask) s (t-s)) l (u-l) z

def Rect (c mask l u s t : ℕ) : Prop :=
  ∀ i x : ℕ, l ≤ i → i < u → s ≤ x → x < t →
    mask.testBit (x%6) = true → RowResult (c*(unit6 i)^3*x^2)

theorem sound {c mask l u s t z : ℕ} (h : run c mask l u s t z ≠ 0) :
    Rect c mask l u s t := by
  intro i x hil hiu hxs hxt hm
  let f := fun i => next (c*(unit6 i)^3) mask
  have hz (j y : ℕ) : f j y 0 = 0 := by
    unfold f next
    split
    · exact coreStepZero _
    · rfl
  have hh (j : ℕ) : walk (f j) s (t-s) 0 = 0 := by
    by_contra hn
    exact (walkSound (f j) (hz j) s (t-s) 0 hn).1 rfl
  obtain ⟨w,hw⟩ := (walkSound _ hh l (u-l) z h).2 i hil (by omega)
  obtain ⟨v,hv⟩ := (walkSound (f i) (hz i) s (t-s) w hw).2 x hxs (by omega)
  simp only [f,next,hm,ite_true] at hv
  exact coreStepSound _ _ hv

theorem vert {c mask l m u s t : ℕ} (a : Rect c mask l m s t) (b : Rect c mask m u s t) :
    Rect c mask l u s t := by
  intro i x hi hu
  by_cases h : i < m
  · exact a i x hi h
  · exact b i x (by omega) hu

theorem horiz {c mask l u s m t : ℕ} (a : Rect c mask l u s m) (b : Rect c mask l u m t) :
    Rect c mask l u s t := by
  intro i x hi hu hl ht
  by_cases h : x < m
  · exact a i x hi hu hl h
  · exact b i x hi hu (by omega) ht

def Done (c mask : ℕ) (bs : List Tile) : Prop :=
  ∀ b ∈ bs, b.P = 0 → b.Done c mask

theorem join {c mask : ℕ} {bs ds : List Tile} (a : Done c mask bs) (b : Done c mask ds) :
    Done c mask (bs ++ ds) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact a t h
  · exact b t h

theorem one {c mask l u R : ℕ} (h : Rect c mask l u 1 (R+1)) :
    Done c mask [⟨l,u,R,0⟩] := by
  intro b hb _
  obtain rfl := List.mem_singleton.mp hb
  intro i x hi hu hx hr hm
  exact h i x hi hu hx (Nat.lt_succ_of_le hr) hm

theorem skip {c mask : ℕ} {b : Tile} (h : 0 < b.P) :
    Done c mask [b] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact fun h' => (Nat.ne_of_gt h h').elim

end Erdos137.Direct
#print axioms Erdos137.Direct.sound
