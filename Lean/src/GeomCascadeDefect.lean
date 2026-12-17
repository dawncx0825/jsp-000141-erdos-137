import GeomCascade

/- Explicit one-column bound for the integrated defect in §A3.
   There are n edges indexed 0,...,n-1. P 0 = H, P (j+1) is the
   supplied depth at node j and E j its additional depth. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open Finset

def change (l δ r : ℝ) := if l < r then δ/r else 0

def raw (P E d δ : ℕ → ℝ) (r : ℝ) (j : ℕ) :=
  P j - P (j+1) - (d j + δ j)/r - E j

def budget (u B : ℝ) (l : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  ∑ j ∈ range n, error u (l j) B r

theorem budget_nonneg {B : ℝ} (hb : 0 ≤ B) (u : ℝ) (l : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ budget u B l n r := sum_nonneg fun _ _ => error_nonneg hb _ _ _

theorem telescope (P E d δ : ℕ → ℝ) (r : ℝ) (m : ℕ) :
    (∑ j ∈ range m, raw P E d δ r j) + (∑ j ∈ range m, δ j / r) =
      P 0 - P m - (∑ j ∈ range m, d j)/r - ∑ j ∈ range m, E j := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [sum_range_succ, raw] at *
    linear_combination ih

theorem defect {n : ℕ} {u B r base : ℝ} (P E l G d δ h : ℕ → ℝ)
    (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (hl : ∀ i < n, 0 < l i) (hmono : ∀ i j, i ≤ j → j < n → l i ≤ l j)
    (hg : ∀ i < n, 0 ≤ G i) (hgu : ∀ i < n, 2*B ≤ G i*u)
    (hx : ∀ i < n, |raw P E d δ r i - G i*(1-l i/r)| ≤ B)
    (hE : ∀ i < n, 0 ≤ E i)
    (hoff : ∀ i < n, h i - P (i+1) ≤ B)
    (hextra : ∀ i < n, l i < r → (∀ j < n, i < j → r ≤ l j) →
      (∀ j < n, r ∉ near u (l j)) → h i - P (i+1) ≤ E i)
    (hbase : 0 ≤ base)
    (hprefix : ∀ i < n, P 0 - h i - (∑ j ∈ range (i+1), d j)/r ≤ base) :
    (∑ i ∈ range n, max 0 (raw P E d δ r i)) +
      (∑ i ∈ range n, change (l i) (δ i) r) ≤ base + 2 * budget u B l n r := by
  obtain ⟨m, hm, hm'⟩ := prefix_exists l r hmono
  have he := sum_le_sum (s := range n) fun i hi =>
    clip hr (hl i (mem_range.mp hi)) hu hu' hb (hg i (mem_range.mp hi))
      (hgu i (mem_range.mp hi)) (hx i (mem_range.mp hi))
  rw [sum_add_distrib, sum_prefix hm hm'] at he
  unfold change
  rw [sum_prefix (f := fun i => δ i / r) hm hm']
  have hsum : (∑ i ∈ range m, raw P E d δ r i) + (∑ i ∈ range m, δ i / r)
      ≤ base + budget u B l n r := by
    rw [telescope]
    cases m with
    | zero => simpa using add_nonneg hbase (budget_nonneg hb u l n r)
    | succ i =>
      have hi : i < n := hm
      have e1 : E i ≤ ∑ j ∈ range (i+1), E j :=
        single_le_sum (fun j hj => hE j ((mem_range.mp hj).trans_le hm)) (mem_range.mpr (by omega))
      have e2 : h i - P (i+1) ≤ E i + budget u B l n r := by
        by_cases hgood : ∀ j < n, r ∉ near u (l j)
        · exact (hextra i hi ((hm' i hi).mpr (by omega))
            (fun j hj hij => le_of_not_gt fun hlt => by have := (hm' j hj).mp hlt; omega)
            hgood).trans (le_add_of_nonneg_right (budget_nonneg hb _ _ _ _))
        push Not at hgood
        obtain ⟨j,hj,hj'⟩ := hgood
        have hh : B ≤ budget u B l n r := by
          have t : error u (l j) B r ≤ budget u B l n r :=
            single_le_sum (fun _ _ => error_nonneg hb _ _ _) (mem_range.mpr hj)
          rwa [error, Set.indicator_of_mem hj'] at t
        linarith only [hh, hoff i hi, hE i hi]
      linarith only [e1,e2,hprefix i hi]
  unfold budget at *
  linarith only [hsum, he]

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.defect
