import Erdos137.PlanJoin

namespace Erdos137

def Threes : Prop := ∀ p ∈ corePlans, 3 ∣ p.e → p.Done
def OtherPlans : Prop := ∀ p ∈ corePlans, ¬ 3 ∣ p.e → p.Done

theorem allOfTwo (a : Threes) (b : OtherPlans) : PlanResults := by
  intro p hp
  by_cases h : 3 ∣ p.e
  · exact a p hp h
  · exact b p hp h

private theorem coeffThree (n e t x : ℕ) (ht : t.Coprime 6)
    (hn : 0 < n) (hf : n = linearPart n * (e*t)^3 * x^2)
    (h3 : 3 ≤ n.factorization 3) (ho : n.factorization 3 % 2 = 1) : 3 ∣ e := by
  by_contra he
  have hl : ¬ 3 ∣ linearPart n := by
    unfold linearPart
    rw [ite_eq_right (by omega : n.factorization 3 ≠ 1)]
    split <;> decide
  have ht' : ¬ 3 ∣ t := fun h => Nat.prime_three.not_dvd_one
    (ht.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
  have hd : ¬ 3 ∣ linearPart n * (e*t)^3 := by
    intro h
    exact ht' ((Nat.prime_three.dvd_mul.mp (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp h).resolve_left hl))).resolve_left he)
  have hp : linearPart n * (e*t)^3 * x^2 ≠ 0 := hf ▸ hn.ne'
  obtain ⟨hc,hx⟩ := mul_ne_zero_iff.mp hp
  have hv := congrArg (fun z : ℕ => z.factorization 3) hf
  simp only [Nat.factorization_mul hc hx,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd,Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul] at hv
  omega

theorem lowThree (good : Threes) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (hu : a+1 ≤ 2^44) (h3 : 3 ≤ (a+1).factorization 3)
    (ho : (a+1).factorization 3 % 2 = 1) : False := by
  obtain ⟨e,t,x,he,ht,hc,hx,hf⟩ := weakCore (a+1) (by omega) (h 1 (by decide))
  have hte := coeffThree (a+1) e t x hc (by omega) hf h3 ho
  have ht3 : t^3 ∣ a+1 := by
    rw [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 3) _) _
  have htu : t < 32768 := by
    by_contra! ht'
    exact (by decide : ¬(32768:ℕ)^3 ≤ 2^44)
      ((Nat.pow_le_pow_left ht' 3).trans ((Nat.le_of_dvd (by omega) ht3).trans hu))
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
  have hc3 : 3 ∣ p.c*t^3 := by
    unfold Plan.c rowFactor
    rw [he',mul_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (hte.trans (dvd_pow_self e (by decide : 3 ≠ 0))) _) _
  have hne : p.c*t^3 ≠ 1 := fun heq => Nat.prime_three.not_dvd_one (heq ▸ hc3)
  have hh := planRow (good p hp (he' ▸ hte)) (List.all_eq_true.mp corePlansOK p hp)
    t x htu hc hne hx hmx (Or.inl (hn ▸ hu))
  rw [← hn] at hh
  have hw : Weak (a+1-1) := by rw [Nat.add_sub_cancel]; exact h 0 (by decide)
  have := hh (by omega) hw (h 2 (by decide))
  have hd := Nat.le_of_dvd (by omega : 0 < a+1)
    ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega : a+1 ≠ 0)).mpr h3)
  omega

end Erdos137
#print axioms Erdos137.lowThree
