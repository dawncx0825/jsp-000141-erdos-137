import PricePriorBound
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Up Real
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : ℝ} (v : FinPlace E)
  (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}
  (hm : ∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ m.s)
  (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))

theorem lift_point (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r)
    {u : ℝ} (hu : 1 ≤ u) (hx : u < X) :
    ∃ (j : Fin (r+1)) (l : ↥m.s) (y : ℝ), y ∈ m.band l ∧ (v.resPrime.val:ℝ)^j.val * y = u := by
  let p := v.resPrime.val
  let k := Nat.log p ⌊u⌋₊
  have hp : 0 < (p:ℝ) := by exact_mod_cast v.resPrime.prop.pos
  have h₁ : (p:ℝ)^k ≤ u := by
    have h : p^k ≤ ⌊u⌋₊ := Nat.pow_log_le_self p (Nat.floor_pos.mpr hu).ne'
    exact (show (p:ℝ)^k ≤ (⌊u⌋₊:ℝ) by exact_mod_cast h).trans (Nat.floor_le (zero_le_one.trans hu))
  have h₂ : u < (p:ℝ)^k*p := by rw [← pow_succ];exact Shift.ramDepth_lt v.resPrime.prop u
  have h₃ : k ≤ r := (Nat.log_mono_right (Nat.floor_mono hx.le)).trans hd
  obtain ⟨l,hl⟩ := m.covered ((one_le_div (pow_pos hp _)).mpr h₁)
    ((div_lt_iff₀' (pow_pos hp _)).mpr h₂)
  exact ⟨⟨k,Nat.lt_succ_of_le h₃⟩,l,_,hl,mul_div_cancel₀ _ (pow_pos hp _).ne'⟩

include hm hk ht in
theorem leaf_point (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r)
    (σ : Gal(E/ℚ)) {u : ℝ} (hu : 1 ≤ u) (hx : u < X) (he : (V σ).eval u = 1) :
    ∃ (j : Fin (r+1)) (l : ↥m.s) (y : ℝ), y ∈ m.band l ∧ (v.resPrime.val:ℝ)^j.val * y = u ∧
      marks v r X (τ l) V (j,σ) = 1 := by
  obtain ⟨j,l,y,hy,rfl⟩ := lift_point v m hd hu hx
  have hp : (1:ℝ) ≤ v.resPrime.val := (prime_gt v.resPrime).le
  have hq := one_pos.trans_le (one_le_pow₀ hp (n:=j.val))
  obtain ⟨b,hb⟩ := a.covered hu hx
  have he' : (m.band l).hi ≤ (a.band b).hi / (v.resPrime.val:ℝ)^j.val := by
    by_contra! h
    have ha : (a.band b).hi / (v.resPrime.val:ℝ)^j.val ∈ anchors a r v.resPrime.val :=
      mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,mem_insert_of_mem
        (mem_singleton_self _)⟩⟩
    have hh := hy.1.trans_lt ((lt_div_iff₀' hq).mpr hb.2)
    exact h.not_ge (m.apart _ l.property _ (hm _ ha ((m.ge _ l.property).trans hh.le)
      (h.trans_le (m.top _ l.property))) hh)
  have hw := (one_div_pos.mpr (m.band l).hi_pos).trans (ht l).1
  have hl : 1/τ l < (m.band l).hi :=
    (div_lt_iff₀' hw).mpr ((div_lt_iff₀ (m.band l).hi_pos).mp (ht l).1)
  have hox : (v.resPrime.val:ℝ)^j.val/τ l < X := by
    rw [← mul_one_div]
    exact ((lt_div_iff₀' hq).mp (hl.trans_le he')).trans_le (a.top _ b.property)
  obtain ⟨b',hb',hh'⟩ := subordinate a r m hp hm l j (ht l) hox
  have hy' := hh' _ hy
  refine ⟨j,l,y,hy,rfl,?_⟩
  rw [a.stable _ (hk σ) b'.property hy'.1 hy'.2] at he
  change ⌊observe X V σ ((v.resPrime.val:ℝ)^j.val/τ l)⌋₊ = 1
  rw [observe,ite_eq_left hox,a.stable _ (hk σ) b'.property hb'.1 hb'.2,he,Nat.floor_one]
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_point
