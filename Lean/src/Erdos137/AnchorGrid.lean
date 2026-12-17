import Erdos137.Anchor
import Erdos137.Clean13
import Erdos137.PowerParam
import Erdos137.Unit30

namespace Erdos137

def checkY (y z : ℕ) : ℕ :=
  if 262144 < y ∧ y ≤ 2^47+12 ∧ (y%169 ≤ 11 ∨ 158 ≤ y%169) then
    if pairHit y (z%65536) (z/65536%65536) then z/4294967296 else 0
  else z
def walk (f : ℕ → ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | n+1, z => f (start+n) (walk f start n z)
def grid (l r s t z : ℕ) :=
  walk (fun j => walk (fun i => checkY ((unit30 i)^2*(unit30 j)^3)) l (r-l)) s (t-s) z

/-- A valid nonzero final state certifies that no earlier step failed. -/
theorem walkSound (f : ℕ → ℕ → ℕ) (hf : ∀ i, f i 0 = 0)
    (a n z : ℕ) (h : walk f a n z ≠ 0) :
    z ≠ 0 ∧ ∀ i, a ≤ i → i < a+n → ∃ w, f i w ≠ 0 := by
  induction n with
  | zero => exact ⟨h,fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [walk] at h
    have h' : walk f a n z ≠ 0 := by
      intro hz
      rw [hz,hf] at h
      contradiction
    refine ⟨(ih h').1,?_⟩
    intro i hi hu
    by_cases he : i = a+n
    · exact ⟨walk f a n z, he.symm ▸ h⟩
    exact (ih h').2 i hi (by omega)

theorem checkZero (y : ℕ) : checkY y 0 = 0 := by
  unfold checkY
  split_ifs <;> rfl

def SafeY (y : ℕ) : Prop :=
  262144 < y → y ≤ 2^47+12 → (y%169 ≤ 11 ∨ 158 ≤ y%169) →
    ∃ L R, pairHit y L R = true

def GridBox (l r s t : ℕ) : Prop :=
  ∀ i j, l ≤ i → i < r → s ≤ j → j < t → SafeY ((unit30 i)^2*(unit30 j)^3)

theorem gridSound {l r s t z : ℕ} (h : grid l r s t z ≠ 0) : GridBox l r s t := by
  intro i j hil hir hjs hjt
  let f := fun j i => checkY ((unit30 i)^2*(unit30 j)^3)
  have hz (j : ℕ) : walk (f j) l (r-l) 0 = 0 := by
    by_contra hn
    exact (walkSound (f j) (fun _ => checkZero _) l (r-l) 0 hn).1 rfl
  obtain ⟨w,hw⟩ := (walkSound _ hz s (t-s) z h).2 j hjs (by omega)
  obtain ⟨v,hv⟩ := (walkSound (f j) (fun _ => checkZero _) l (r-l) w hw).2 i hil (by omega)
  intro h1 h2 h3
  unfold f checkY at hv
  rw [ite_eq_left ⟨h1,h2,h3⟩] at hv
  split at hv
  · exact ⟨v%65536,v/65536%65536,by assumption⟩
  · contradiction

theorem partsB {l m r s t : ℕ} (h : GridBox l m s t) (h' : GridBox m r s t) :
    GridBox l r s t := by
  intro i j hil hir hjs hjt
  by_cases hi : i < m
  · exact h i j hil hi hjs hjt
  · exact h' i j (by omega) hir hjs hjt

theorem partsC {l r s m t : ℕ} (h : GridBox l r s m) (h' : GridBox l r m t) :
    GridBox l r s t := by
  intro i j hil hir hjs hjt
  by_cases hj : j < m
  · exact h i j hil hir hjs hj
  · exact h' i j hil hir (by omega) hjt

theorem aboveGrid {l r s t : ℕ} (h : 2^47+12 < (unit30 l)^2*(unit30 s)^3) :
    GridBox l r s t := by
  intro i j hil _ hjs _ _ hu
  exact (not_le_of_gt h) ((Nat.mul_le_mul (Nat.pow_le_pow_left (unit30_mono hil) 2)
    (Nat.pow_le_pow_left (unit30_mono hjs) 3)).trans hu) |>.elim

theorem gridConclusion (g : GridBox 0 (2^22) 0 (2^14)) (a : ℕ)
    (ha : 2^18 < a) (hu : a ≤ 2^47) : HasSimple (block a 13) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨i,hi,hi',hc,hp⟩ := cleanPower a h
  obtain ⟨b,c,hb,hc',he⟩ := powerParam _ (by omega) hp
  obtain ⟨hbc,hcc⟩ := powerParamCoprime hc he
  obtain ⟨u,rfl⟩ := unit30_surj b hbc
  obtain ⟨v,rfl⟩ := unit30_surj c hcc
  have h1 : u < 2^22 := by
    by_contra! hn
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left (unit30_mono hn) 2)
      (Nat.pow_le_pow_left (show 1 ≤ unit30 v by omega) 3)
    have hh : 2^47+12 < (unit30 (2^22))^2 * 1^3 := by decide +kernel
    omega
  have h2 : v < 2^14 := by
    by_contra! hn
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left (show 1 ≤ unit30 u by omega) 2)
      (Nat.pow_le_pow_left (unit30_mono hn) 3)
    have hh : 2^47+12 < 1^2 * (unit30 (2^14))^3 := by decide +kernel
    omega
  have hy := g u v (Nat.zero_le _) h1 (Nat.zero_le _) h2
  rw [← he] at hy
  obtain ⟨L,R,hpair⟩ := hy (by omega) (by omega) (anchor13 a i hi hi' h)
  exact (simple_iff _).mp (pairHit_sound a i L R hi hi' hpair) h

end Erdos137
