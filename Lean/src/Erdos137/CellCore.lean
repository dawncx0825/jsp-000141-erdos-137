import Erdos137.ThreeRows

namespace Erdos137

def CellDone (i j : ℕ) : Prop := ∀ p ∈ corePlans, p.i = i → p.j = j → p.Done

/-- All estimates on one centre needed by the finite verifier. -/
def BudgetAt (n : ℕ) : Prop :=
  n ≤ 2^68 ∧ ∀ t : ℕ, t ≠ 0 → t.Coprime 6 → t^3 ∣ n →
    t < 32768 ∧ rowBudget (min 2 (n.factorization 2)) (min 2 (n.factorization 3)) t n

theorem budgetLow (n : ℕ) (hn : 0 < n) (hu : n ≤ 2^44) : BudgetAt n := by
  refine ⟨by omega, fun t _ _ hd => ⟨?_,Or.inl hu⟩⟩
  by_contra! ht
  exact (by decide : ¬(32768:ℕ)^3 ≤ 2^44)
    ((Nat.pow_le_pow_left ht 3).trans ((Nat.le_of_dvd hn hd).trans hu))

theorem budgetHeight (hh : HeightInput) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) :
    BudgetAt (a+1) := by
  refine ⟨boundedCenter hh a ha h, fun t ht hc hd => ?_⟩
  obtain ⟨hu,hb⟩ := coreBound hh a t ha h ht hc hd
  unfold rowBudget
  rw [capClip]
  exact ⟨hu,hb.imp_left Nat.le_of_lt⟩

theorem classifyCell (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (hu : BudgetAt (a+1)) (good : CellDone (min 2 ((a+1).factorization 2))
      (min 2 ((a+1).factorization 3))) : a = 1 ∨ a = 2 ∨ a = 48 := by
  obtain ⟨e,t,x,he,ht,hc,hx,hf⟩ := weakCore (a+1) (by omega) (h 1 (by decide))
  have ht3 : t^3 ∣ a+1 := by
    rw [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 3) _) _
  obtain ⟨htu,hb⟩ := hu.2 t ht.ne' hc ht3
  let i := min 2 ((a+1).factorization 2)
  let j := min 2 ((a+1).factorization 3)
  have hm : rowMask i j e x := coreMask (a+1) e t x (by omega) hc hf
  have h₁ := Nat.le_of_dvd (by decide : 0 < 6) he
  have hs := corePlansMask ⟨i,by unfold i; omega⟩ ⟨j,by unfold j; omega⟩
    ⟨e,by omega⟩ ⟨x%6,by omega⟩ he
  simp only at hs
  unfold rowMask at hm
  obtain ⟨p,hp,hv⟩ := List.any_eq_true.mp (hs (by omega))
  simp only [Plan.hit, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨hi,hj⟩,he'⟩,hmx⟩ := hv
  have hn : a+1 = p.c*t^3*x^2 := by
    unfold Plan.c rowFactor
    rw [hi,hj,he']
    unfold i j
    simp only [show ∀ v : ℕ, min 2 v = 1 ↔ v = 1 by intro v; omega, mul_one]
    rw [mul_assoc _ (e^3) (t^3), ← mul_pow]
    exact hf
  by_cases hne : p.c*t^3 = 1
  · rw [hne,one_mul] at hn
    exact .inr (.inr (squareDone a x ha h hn hu.1))
  have hb' : rowBudget p.i p.j t (p.c*t^3*x^2) := by
    rw [← hn,hi,hj]
    exact hb
  have hh := planRow (good p hp hi hj) (List.all_eq_true.mp corePlansOK p hp)
    t x htu hc hne hx hmx hb'
  rw [← hn] at hh
  have hw : Weak (a+1-1) := by rw [Nat.add_sub_cancel]; exact h 0 (by decide)
  have := hh (by omega) hw (h 2 (by decide))
  omega

theorem classifyLow (plans : PlanResults) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (hu : a+1 ≤ 2^44) : a = 1 ∨ a = 2 ∨ a = 48 :=
  classifyCell a ha h (budgetLow _ (by omega) hu) (fun p hp _ _ => plans p hp)

end Erdos137
#print axioms Erdos137.classifyCell
#print axioms Erdos137.classifyLow
