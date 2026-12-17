import PriceSynchronized
import UpPieces
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open scoped Classical
noncomputable section

variable {X p : ℝ} (a : Mesh X) (r : ℕ)
def anchors (p : ℝ) : Finset ℝ :=
  univ.biUnion fun i : Fin (r+1) => univ.biUnion fun u : ↥a.s =>
    {(a.band u).lo / p^i.val,(a.band u).hi / p^i.val}

theorem subordinate (m : Mesh p) (hp : 1 ≤ p)
    (hm : ∀ x ∈ anchors a r p, 1 ≤ x → x < p → x ∈ m.s)
    (l : ↥m.s) (j : Fin (r+1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo)) (hx : p^j.val/t < X) :
    ∃ u : ↥a.s, p^j.val/t ∈ a.band u ∧ ∀ y ∈ m.band l, p^j.val*y ∈ a.band u := by
  have h₀ := (one_div_pos.mpr (m.band l).hi_pos).trans ht.1
  have h₁ : (m.band l).lo < 1/t := (lt_div_iff₀' h₀).mpr ((lt_div_iff₀ (m.band l).pos).mp ht.2)
  have h₂ : 1/t < (m.band l).hi := (div_lt_iff₀' h₀).mpr ((div_lt_iff₀ (m.band l).hi_pos).mp ht.1)
  have hq : 0 < p^j.val := one_pos.trans_le (one_le_pow₀ hp)
  have hl := m.ge _ l.property
  have hh := m.top _ l.property
  have he : p^j.val/t = p^j.val*(1/t) := by ring
  have hw : 1 ≤ p^j.val/t := by rw [he];exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (hl.trans h₁.le)
  obtain ⟨u,hu⟩ := a.covered hw hx
  refine ⟨u,hu,?_⟩
  have he' : ∀ y ∈ anchors a r p, (m.band l).lo < y → y < (m.band l).hi → False :=
    fun y hy h h' => h'.not_ge (m.apart _ l.property _ (hm y hy (hl.trans h.le)
      (h'.trans_le hh)) h)
  rw [he] at hu
  have h₃ : (a.band u).lo / p^j.val ≤ (m.band l).lo := by
    by_contra! h
    apply he' _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_insert_self ..⟩⟩) h
    exact ((div_le_iff₀' hq).mpr hu.1).trans_lt h₂
  have h₄ : (m.band l).hi ≤ (a.band u).hi / p^j.val := by
    by_contra! h
    apply he' _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩⟩) _ h
    exact h₁.trans ((lt_div_iff₀' hq).mpr hu.2)
  exact fun y hy => ⟨(div_le_iff₀' hq).mp (h₃.trans hy.1),(lt_div_iff₀' hq).mp (hy.2.trans_le h₄)⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.subordinate
