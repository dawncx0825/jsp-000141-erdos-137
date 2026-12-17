import UpChebRealOrdering
import Mathlib.Data.Fintype.Option

namespace Erdos137.PrimeSplit
open Finset Real
open scoped Classical
noncomputable section

def slotCenter (W : ℝ) (j : ℕ) := ((j:ℝ)*2+1)*(W+2)

set_option maxHeartbeats 600000 in
theorem slot_unique {R W δ : ℝ} {N : ℕ} (hr : 0 < R) (hw : 0 ≤ W) (hd : δ ≤ 1)
    (hs : (N:ℝ)*2*(W+2) ≤ R)
    {t : ℕ → ℝ} (ht : ∀ j, Hits R δ (t j - slotCenter W j))
    {i j : ℕ} (hi : i < N) (hj : j < N)
    {x y : ℝ} (hx : |x-t i| ≤ W) (hy : |y-t j| ≤ W)
    {m : ℤ} (h : x-y=m*R) : i = j ∧ m = 0 := by
  have locate (k : ℕ) (hk : k < N) (z : ℝ) (hz : |z-t k| ≤ W) :
      ∃ a : ℤ, |(z-a*R)-slotCenter W k| ≤ W+1 ∧ 0 ≤ z-a*R ∧ z-a*R < R := by
    obtain ⟨a,ha⟩ := ht k
    have he : |(z-a*R)-slotCenter W k| ≤ W+1 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hz).1,(abs_le.mp hz).2]
    refine ⟨a,he,?_⟩
    have hsk : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
    have hlo := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ W+2 by linarith)
    have hhi := mul_le_mul_of_nonneg_right hsk (show 0 ≤ W+2 by linarith)
    unfold slotCenter at he
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  obtain ⟨a,hax,hxa,hxa'⟩ := locate i hi x hx
  obtain ⟨b,hby,hyb,hyb'⟩ := locate j hj y hy
  have hzero : m-a+b = 0 := by
    rcases lt_trichotomy (m-a+b) 0 with hneg|heq|hpos
    · have he : (m:ℝ)-a+b ≤ -1 := by
        exact_mod_cast (show m-a+b ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right he hr.le]
    · exact heq
    · have he : (1:ℝ) ≤ (m:ℝ)-a+b := by
        exact_mod_cast (show 1 ≤ m-a+b by omega)
      linarith [mul_le_mul_of_nonneg_right he hr.le]
  have he : (m:ℝ)-a+b = 0 := by exact_mod_cast hzero
  have he' : x-a*R = y-b*R := by linarith [congrArg (fun z : ℝ => z*R) he]
  have hdist : |slotCenter W i - slotCenter W j| ≤ 2*(W+1) := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hax).1,(abs_le.mp hax).2,
      (abs_le.mp hby).1,(abs_le.mp hby).2]
  have hij : i = j := by
    unfold slotCenter at hdist
    rcases lt_trichotomy i j with hij|hij|hij
    · have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      linarith [(abs_le.mp hdist).1,mul_le_mul_of_nonneg_right he (show 0 ≤ W+2 by linarith)]
    · exact hij
    · have he : (j:ℝ)+1 ≤ i := by exact_mod_cast hij
      linarith [(abs_le.mp hdist).2,mul_le_mul_of_nonneg_right he (show 0 ≤ W+2 by linarith)]
  subst j
  have hsize : 2*(W+2) ≤ R := by
    have hh : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ W+2 by linarith)]
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy m 0 with hneg|heq|hpos
  · have he : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right he hr.le,(abs_le.mp hx).1,(abs_le.mp hy).2]
  · exact heq
  · have he : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right he hr.le,(abs_le.mp hx).2,(abs_le.mp hy).1]

theorem assign_slots {k N : ℕ} {p : Option (Fin k) → Nat.Primes} {δ B W d : ℝ}
    (h : CanPlace univ p δ B) (hd : δ ≤ 1) (hw : 0 ≤ W)
    (hs : (N:ℝ)*2*(W+2) ≤ log (p none).val)
    (x : ℕ → Fin k → ℝ) :
    ∃ t : ℕ → ℝ, (∀ j : ℕ, (j+1:ℝ)*d ≤ t j ∧ t j ≤ (j+1:ℝ)*(d+B)) ∧
      (∀ j k, j < k → t j + ((k:ℝ)-j)*d ≤ t k) ∧
      (∀ j i, Hits (log (p (some i)).val) δ (t j-x j i)) ∧
      ∀ i < N, ∀ j < N, ∀ z y : ℝ, |z-t i| ≤ W → |y-t j| ≤ W →
        ∀ m : ℤ, z-y=m*log (p none).val → i = j ∧ m = 0 := by
  let f : ℕ → Option (Fin k) → ℝ := fun j i => Option.elim i (slotCenter W j) (x j)
  obtain ⟨t,hb,hg,ht⟩ := h.place f d
  have hr : 0 < log (p none).val := log_pos (by exact_mod_cast (p none).property.one_lt)
  exact ⟨t,hb,hg,fun j i => ht j (some i) (mem_univ _),
    fun _ hi _ hj _ _ hz hy _ he =>
      slot_unique (t:=t) hr hw hd hs (fun j => ht j none (mem_univ _)) hi hj hz hy he⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.assign_slots
