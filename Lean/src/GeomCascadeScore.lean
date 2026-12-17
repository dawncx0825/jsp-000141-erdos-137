import GeomCascadePath

/- S §A3 rank allowance and extra supply. Outside the central band,
   a single diagonal demand covers every row. On a row's own band,
   the previous supply suffices even with the off-diagonal loss. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {I : Type} {n : ℕ} {a u B : ℝ}

def D (z : Column n a u B) (j : ℕ) := z.d j + z.δ j

structure Order (z : I → Column n a u B) (j : ℕ) where
  R : ℝ
  T : ℝ
  rank : I → ℕ
  inj : Function.Injective rank
  loss : 0 ≤ R
  active : j+1 < n
  nonneg : 0 ≤ B
  common : ∀ i k, (z i).r₀ = (z k).r₀
  size : ∀ i, R + |(z i).δ (j+1)| ≤ B * (z i).r₀
  separated : ∀ k i, rank k < rank i →
    D (z k) (j+1) + R * ((rank i : ℝ) - rank k + 1) ≤ D (z i) (j+1)
  low : ∀ i r, 0 < r → r < (z i).r₀ → (z i).G j r = a
  levels : ∀ i r, (z i).r₀ ≤ r → (z i).P (j+1) r = T + R * (rank i : ℝ)/r
  extra : ∀ i r, (z i).r₀ ≤ r → (z i).P (j+1) r < (z i).G j r →
    r * (1+u) ≤ (z i).l (j+1) ∧
    ∀ k, (z i).G j r - (z k).G (j+1) r ≤ (z i).gap (j+1) + B

variable {z : I → Column n a u B} {j : ℕ}

theorem Order.score (o : Order z j) (i k : I) {s : ℝ} (hs : 0 ≤ s)
    (hd : k = i → D (z k) (j+1) ≤ s)
    (ho : k ≠ i → max (D (z i) (j+1)) (D (z k) (j+1)) - o.R ≤ s)
    (r : ℝ) (hr : 0 < r) :
    (z i).G j r - s / r ≤ max ((z k).F (j+1) r) ((z k).G (j+1) r) := by
  rcases lt_or_ge r (z i).r₀ with h|h
  · rw [o.low i r hr h]
    exact (sub_le_self _ (div_nonneg hs hr.le)).trans
      (((z k).available _ o.active).le hr |>.trans (le_max_right ..))
  by_cases he : (z i).G j r ≤ (z i).P (j+1) r
  · refine (sub_le_sub he le_rfl).trans ((le_max_of_le_left ?_))
    unfold Column.F
    apply le_max_of_le_right
    rw [o.levels i r h, o.levels k r (by rw [o.common k i]; exact h)]
    exact one_input o.rank k i o.T o.R hr (edge_score o.loss o.inj o.separated k i hd ho)
  obtain ⟨hl, he'⟩ := o.extra i r h (lt_of_not_ge he)
  have hh : D (z i) (j+1) - o.R ≤ s := by
    by_cases hki : k = i
    · subst k
      exact (sub_le_self _ o.loss).trans (hd rfl)
    exact (sub_le_sub (le_max_left ..) le_rfl).trans (ho hki)
  have hg := mul_le_mul_of_nonneg_left hl ((z i).sep _ o.active).le
  have hw := mul_le_mul_of_nonneg_right ((z i).wide _ o.active) hr.le
  have hb := mul_le_mul_of_nonneg_left h o.nonneg
  have he'' : (z i).gap (j+1) + B ≤ s/r := by
    apply (le_div_iff₀ hr).mpr
    unfold D Column.d at hh
    linarith only [hg,hw,hb,hh,o.size i, neg_le_abs ((z i).δ (j+1))]
  exact le_max_of_le_right (by linarith only [he' k,he''])

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Order.score
