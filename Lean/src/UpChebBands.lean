import UpChebInterval
import UpBands

namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section

def cut (I : Band) (ρ s : ℝ) := block (ρ / I.hi) (1 / I.lo) s

theorem cut_iff (I : Band) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (p : Nat.Primes) :
    p ∈ cut I ρ s ↔ I.lo ≤ s / p.val ∧ s*ρ / p.val < I.hi := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [cut,mem_block p hs.le (div_pos hρ I.hi_pos).le (one_div_pos.mpr I.pos).le,
    ← mul_div_assoc,← mul_div_assoc,mul_one,div_lt_iff₀ I.hi_pos,le_div_iff₀ I.pos,
    le_div_iff₀ hp,div_lt_iff₀ hp]
  rw [mul_comm I.lo,mul_comm I.hi,and_comm]

theorem cut_away (I : Band) {ρ : ℝ} (hρ : 0 < ρ) {P : Nat.Primes → Prop}
    (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ s : ℝ in atTop, ∀ p ∈ cut I ρ s, P p := by
  have hh : {p | ¬P p}.Finite := h
  let M := hh.toFinset.sup Subtype.val
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_id.atTop_mul_const (div_pos hρ I.hi_pos)).eventually (eventually_ge_atTop (M:ℝ))]
    with s hs hu
  intro p hp
  by_contra hn
  have hle : p.val ≤ M := le_sup (f:=Subtype.val) (hh.mem_toFinset.mpr hn)
  have hk := ((mem_block p hs.le (div_pos hρ I.hi_pos).le (one_div_pos.mpr I.pos).le).mp hp).1
  exact (not_lt_of_ge ((Nat.cast_le.mpr hle).trans hu)) hk

variable {E : Type} [Field E] [NumberField E] (a : Gal(E/ℚ))

def thick (I : Band) (ρ : ℝ) := 1 / I.lo - ρ / I.hi

theorem cut_limit (h : Distribution E) (I : Band) {ρ : ℝ} (hρ : 0 < ρ)
    (hw : 0 ≤ thick I ρ) :
    Tendsto (fun s : ℝ => (∑ p ∈ cut I ρ s, share a p * log p.val) / s)
      atTop (𝓝 (1/(Fintype.card Gal(E/ℚ):ℝ)*thick I ρ)) :=
  block_limit (div_pos hρ I.hi_pos) (sub_nonneg.mp hw) (h a)

variable {b : ℝ} (m : Mesh b)

theorem cut_disjoint {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 < s) :
    (↑(univ : Finset ↥m.s) : Set ↥m.s).PairwiseDisjoint
      (fun x => cut (m.band x) ρ s) := by
  intro x _ y _ h
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hx,hx'⟩ := (cut_iff _ (zero_lt_one.trans_le hρ) hs p).mp hp
  obtain ⟨hy,hy'⟩ := (cut_iff _ (zero_lt_one.trans_le hρ) hs p).mp hq
  have hs' := div_le_div_of_nonneg_right (le_mul_of_one_le_right hs.le hρ)
    (Nat.cast_nonneg (α:=ℝ) p.val)
  rcases m.separation h with hz|hz
  · exact hx'.not_ge ((hz.trans hy).trans hs')
  · exact hy'.not_ge ((hz.trans hx).trans hs')

theorem thick_limit (I : Band) :
    Tendsto (thick I) (𝓝 1) (𝓝 I.width) :=
  tendsto_const_nhds.sub (tendsto_id.div_const I.hi)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.cut_iff
#print axioms Erdos137.PrimeSplit.cut_away
#print axioms Erdos137.PrimeSplit.cut_disjoint
#print axioms Erdos137.PrimeSplit.cut_limit
