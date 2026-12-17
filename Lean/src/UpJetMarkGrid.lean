import UpJetMarkBounds

namespace Erdos137.PrimeSplit.Placement
open NumberField Filter Finset Real Erdos137.Up.Calendar Erdos137.Up
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k e G D : ℕ} {p₀ : Nat.Primes}
    {C : ℝ} {p : Option (Fin (k+1)) → Nat.Primes}
    {T : ℝ} (m : Mesh T)


variable (S : Fin (k+1) → Finset ↥m.s)
    (a : Allocation K C D G e p₀ (ordinary p) (volume (fun j => meshPattern m (S j))))
    (hr : 0 < ordinary p 0)
    (hT : log T ≤ ordinary p 0)
set_option quotPrecheck false
local notation "A₀" => fun j => meshPattern m (S j)

theorem mesh_portion {X Y : ℕ} (l : Parts X Y) : log (portion l) ≤ 0 := by
  have hh : (∑ j : Parts X Y, portion j) = 1 := Erdos137.Up.portions _ _
  exact log_nonpos (portion_pos l).le ((single_le_sum (f:=portion)
    (fun i _ => (portion_pos i).le) (mem_univ l)).trans_eq hh)

theorem mesh_empty (h : S 0 = ∅) : volume A₀ 0 = 0 := by
  unfold volume
  apply Finset.sum_eq_zero
  intro i _
  exact (Finset.nonempty_iff_ne_empty.mp ⟨i.val,i.property⟩ h).elim

set_option maxHeartbeats 1800000 in
/-- One extra-cell request vector, chosen before the grid. Each symbol
gets a genuine period, its own height estimates and all original marks,
uniformly in the leaf and the location of the completed group. -/
theorem mesh_grid (v : Fin (k+1) → FinPlace K) (hv : ∀ s, (v s).resPrime = p (some s))
    (he : 0 < e) (hz : S 0 = ∅)
    (hper : ∀ s, ordinary p s ≤ (G:ℝ)/4)
    (n : Fin (k+1) → ℕ) (z : ∀ s, Fin (n s) ≃ LocalSlots A₀ a s) :
    ∃ req : Extras A₀ a → Fin (k+1) → ℝ,
    ∀ (s : Fin (k+1)) (t₀ : ℝ) (t : Extras A₀ a → ℝ),
      Hits (ordinary p s) (eps G/10) t₀ →
      (∀ r, Hits (ordinary p s) (eps G/10) (t r - req r s)) →
      ∀ x y : ℝ, x ≤ t₀ ∧ t₀ ≤ y → (∀ r, x ≤ t r ∧ t r ≤ y) →
      ∀ {X Y : ℕ} (l : Parts X Y), -(G:ℝ)/2 + eps G ≤ log (portion l) →
      let W := fun i => placed A₀ a hr (mesh_start m S hT) s
        (log (portion l)) t₀ t (z s i)
      (∀ r : ℝ, 0 < r → ∃ (i : Fin (n s)) (b : ℤ),
        ((v s).resPrime.val:ℝ)^b*r ∈ padded G (W i)) ∧
      (∑ i, (padded G (W i)).len) ≤ log (v s).resPrime.val + n s * (3*eps G) ∧
      (∀ i, x-(G:ℝ)/2 + eps G ≤ log (W i).lo ∧ log (W i).hi ≤ y+(G:ℝ)/2) ∧
      (∀ u ∈ S s, ∃ i, W i =
        (m.band u).scale (portion l * exp t₀) (mul_pos (portion_pos l) (exp_pos _))) ∧
      n s ≤ (S s).card + Fintype.card (Extras A₀ a) := by
  have hh := mesh_empty m S hz
  choose req hreq using fun s =>
    placed_ready A₀ a hr (mesh_start m S hT) s (hv s) he hh (n s) (z s)
  refine ⟨fun r s => req s r,?_⟩
  intro s t₀ t h₀ ht x y hb hxy X Y l hl
  obtain ⟨hcov,hfee⟩ := hreq s t₀ t h₀ ht (log (portion l))
  refine ⟨hcov,hfee,?_,?_,?_⟩
  · exact fun i => placed_bounds A₀ a hr (mesh_start m S hT) s he hh
      (hper 0) (hper s) hl (mesh_portion l) hb hxy (z s i)
  · exact fun u hu => mesh_offer m S a hr hT s l t₀ t (z s) u hu
  have hn := (Fintype.card_congr (z s)).le.trans (local_count A₀ a s)
  simpa only [Fintype.card_fin,Fintype.card_coe] using hn

end
end Erdos137.PrimeSplit.Placement
open Erdos137.PrimeSplit.Placement
#print axioms mesh_grid
