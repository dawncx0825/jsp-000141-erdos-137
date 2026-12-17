import PriceLogTower
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X p : ℝ}
  (a : Mesh X) (m : Mesh p) {r : ℕ} (hp : 1 ≤ p)
  (hm : ∀ x ∈ anchors a r p, 1 ≤ x → x < p → x ∈ m.s)
  (V : Actual E) (σ : Gal(E/ℚ)) (hk : knots 1 X (V σ) ⊆ a.s)

include hp hm hk in
theorem obs_const (l : ↥m.s) (j : Fin (r+1)) {t y : ℝ}
    (ht : t ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))
    (hy : y ∈ Set.Ioo (m.band l).lo (m.band l).hi) :
    observe X V σ (p^j.val*y) = observe X V σ (p^j.val/t) := by
  by_cases he : p^j.val/t < X
  · obtain ⟨u,hu,h⟩ := subordinate a r m hp hm l j ht he
    have hy' := h y ⟨hy.1.le,hy.2⟩
    have hh := hy'.2.trans_le (a.top _ u.property)
    rw [observe,ite_eq_left hh,observe,ite_eq_left he,
      a.stable _ hk u.property hy'.1 hy'.2,a.stable _ hk u.property hu.1 hu.2]
  have ht₀ := (one_div_pos.mpr (m.band l).hi_pos).trans ht.1
  have h₁ : (m.band l).lo < 1/t := (lt_div_iff₀' ht₀).mpr ((lt_div_iff₀ (m.band l).pos).mp ht.2)
  have h₂ : 1/t < (m.band l).hi := (div_lt_iff₀' ht₀).mpr ((div_lt_iff₀ (m.band l).hi_pos).mp ht.1)
  have hg : ¬ p^j.val*y < X := by
    intro hg
    have ht' : 1/y ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo) :=
      ⟨one_div_lt_one_div_of_lt ((m.band l).pos.trans hy.1) hy.2,
        one_div_lt_one_div_of_lt (m.band l).pos hy.1⟩
    obtain ⟨u,_,h⟩ := subordinate a r m hp hm l j ht' (by simpa using hg)
    apply he
    rw [show p^j.val/t=p^j.val*(1/t) by ring]
    exact (h (1/t) ⟨h₁.le,h₂⟩).2.trans_le (a.top _ u.property)
  simp only [observe,ite_eq_right he,ite_eq_right hg]

include hp hm hk in
theorem mesh_obs (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))
    (j : Fin (r+1)) :
    (∫ y in (1:ℝ)..p, observe X V σ (p^j.val*y) / y) =
      ∑ l : ↥m.s, (m.band l).len * observe X V σ (p^j.val/τ l) := by
  have hq : 0 < p^j.val := one_pos.trans_le (one_le_pow₀ hp)
  rw [m.split _ (fun z hz _ => (obs_scaled V σ hq hz).1),
    Finset.sum_subtype (p:=(· ∈ m.s)) m.s (fun _ => Iff.rfl)]
  refine sum_congr rfl fun l _ => ?_
  trans ∫ y in l.val..m.right l, observe X V σ (p^j.val/τ l) * (1/y)
  · apply intervalIntegral.integral_congr_Ioo_of_le (m.lt _ l.property).le
    intro y hy
    simp only [obs_const a m hp hm V σ hk l j (ht l) hy,mul_one_div]
  rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos (show 0 < l.val from (m.band l).pos) (show 0 < m.right l from (m.band l).hi_pos),
    mul_comm]
  rfl
end
end Erdos137.Price
#print axioms Erdos137.Price.mesh_obs
