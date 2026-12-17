import GeomCascadeDefect
import OAI.NumberTheory.Beal.Profile.Radial

/- A single column of the cascade with arbitrary increasing edge
   frequencies, an explicit baseline and a clipped requested profile. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal.Profile Finset

def baseline (H : ℝ) (h d : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun r => max (baseline H h d n r) (max 0
      (H - h n - (∑ j ∈ range (n+1), d j)/r))

theorem baseline_radial (H : ℝ) (h d : ℕ → ℝ) {n : ℕ}
    (hd : ∀ i < n, 0 < d i) : Radial 0 (baseline H h d n) := by
  induction n with
  | zero => exact Radial.const _
  | succ m ih =>
    have hp : 0 < ∑ j ∈ range (m+1), d j :=
      sum_pos (fun j hj => hd j (mem_range.mp hj)) (nonempty_range_iff.mpr (by omega))
    exact (ih fun i hi => hd i (by omega)).sup (Radial.hinge 0 (H - h m) hp)

theorem baseline_prefix (H : ℝ) (h d : ℕ → ℝ) {n i : ℕ} (hi : i < n) (r : ℝ) :
    H - h i - (∑ j ∈ range (i+1), d j)/r ≤ baseline H h d n r := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [baseline]
    by_cases he : i = m
    · subst i
      exact (le_max_right ..).trans (le_max_right ..)
    exact (ih (by omega)).trans (le_max_left ..)

structure Column (n : ℕ) (a u B : ℝ) where
  H : ℝ
  h : ℕ → ℝ
  l : ℕ → ℝ
  gap : ℕ → ℝ
  δ : ℕ → ℝ
  r₀ : ℝ
  P : ℕ → ℝ → ℝ
  G : ℕ → ℝ → ℝ
  pos : 0 < r₀
  lo : ∀ i < n, r₀ ≤ l i
  mono : ∀ i j, i ≤ j → j < n → l i ≤ l j
  sep : ∀ i < n, 0 < gap i
  wide : ∀ i < n, 2 * B ≤ gap i * u
  score : ∀ i < n, 0 ≤ gap i * l i + δ i
  radial : ∀ i ≤ n, Radial a (P i)
  available : ∀ i < n, Radial a (G i)
  low : ∀ i < n, ∀ r, 0 < r → r < r₀ → P i r = a
  top : ∀ r, r₀ ≤ r → P 0 r = H
  cover : ∀ i < n, ∀ r, 0 < r → P (i+1) r ≤ G i r
  offset : ∀ i < n, ∀ r, r₀ ≤ r → |P i r - G i r - gap i| ≤ B/2
  small : ∀ i < n, |δ i| ≤ B/2 * r₀
  slack : ∀ i < n, ∀ r, r₀ ≤ r → h i - P (i+1) r ≤ B
  extra : ∀ i < n, ∀ r, l i < r → (∀ j < n, i < j → r ≤ l j) →
    (∀ j < n, r ∉ near u (l j)) → h i ≤ G i r

namespace Column
variable {n : ℕ} {a u B : ℝ} (z : Column n a u B)

def d (i : ℕ) := z.gap i * z.l i
def F (i : ℕ) (r : ℝ) := max a (z.P i r - (z.d i + z.δ i) / r)
def base := baseline z.H z.h z.d n

theorem positive (i : ℕ) (hi : i < n) : 0 < z.l i := z.pos.trans_le (z.lo i hi)
theorem radial_F (i : ℕ) (hi : i < n) : Radial a (z.F i) :=
  (z.radial i hi.le).tilt (z.score i hi)

theorem radial_base : Radial 0 z.base :=
  baseline_radial _ _ _ (fun i hi => mul_pos (z.sep i hi) (z.positive i hi))

theorem bound (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B) (r : ℝ) (hr : 0 < r) :
    (∑ i ∈ range n, max 0 (z.F i r - z.G i r)) + (∑ i ∈ range n, change (z.l i) (z.δ i) r)
      ≤ z.base r + 2 * budget u B z.l n r := by
  rcases lt_or_ge r z.r₀ with h | h
  · have hz (i) (hi : i ∈ range n) : max 0 (z.F i r - z.G i r) = 0 := by
      rw [F, d, z.low i (mem_range.mp hi) r hr h,
        max_eq_left (sub_le_self _ (div_nonneg (z.score i (mem_range.mp hi)) hr.le)),
        max_eq_left (sub_nonpos.mpr ((z.available i (mem_range.mp hi)).le hr))]
    rw [sum_eq_zero hz]
    unfold change
    rw [sum_eq_zero (fun i hi => show (if z.l i < r then z.δ i / r else 0) = 0 from ite_eq_right
      (not_lt_of_ge (h.le.trans (z.lo i (mem_range.mp hi))))), add_zero]
    exact add_nonneg (z.radial_base.le hr) (mul_nonneg (by norm_num) (budget_nonneg hb _ _ _ _))
  let p := fun i => z.P i r
  let e := fun i => z.G i r - z.P (i+1) r
  have eq (i) (hi : i ∈ range n) :
      max 0 (z.F i r - z.G i r) = max 0 (raw p e z.d z.δ r i) := by
    rw [F, ← max_sub_sub_right, ← max_assoc,
      max_eq_left (sub_nonpos.mpr ((z.available i (mem_range.mp hi)).le hr))]
    congr 1
    unfold raw p e
    ring
  rw [sum_congr rfl eq]
  refine defect p e z.l z.gap z.d z.δ z.h hr hu hu' hb z.positive z.mono
    (fun i hi => (z.sep i hi).le) z.wide ?_ (fun i hi => sub_nonneg.mpr (z.cover i hi r hr))
    (fun i hi => z.slack i hi r h) ?_ (z.radial_base.le hr) ?_
  · intro i hi
    have hd : |z.δ i / r| ≤ B/2 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact (z.small i hi).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hh := abs_le.mp (z.offset i hi r h)
    have hx := abs_le.mp hd
    rw [show raw p e z.d z.δ r i - z.gap i * (1 - z.l i/r) =
      z.P i r - z.G i r - z.gap i - z.δ i / r by unfold raw p e d; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i hi h1 h2 h3
    exact sub_le_sub (z.extra i hi r h1 h2 h3) le_rfl
  · intro i hi
    unfold p base
    rw [z.top r h]
    exact baseline_prefix _ _ _ hi r

end Column
end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Column.bound
